import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 1035951066443415580) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1026940569861783642) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 990910675210141716) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 94566926385196) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 8486529189186280128556) (lf 97318323159184) (lf 97318323159184)) (node (lf 1769682) (lf 1022408384407977998) (lf 1769682) (lf 1769682)) (node (lf 9445872513900345131228) (lf 990910676015448096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46731190509587) (lf 1035941172919189582) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399583387) (lf 927843785873408058) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214430691536) (lf 120958628094008) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178785) (lf 17181409342) (lf 3178785) (lf 3178785))) (node (node (lf 6509830173) (lf 837764092583575580) (lf 6509830173) (lf 6509830173)) (node (lf 4899528773) (lf 1035940072535146572) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 990893082486964236) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 139646433361948) (lf 1400971) (lf 1400971)) (node (lf 1071971074416623758) (lf 9371972933313251541088) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 127555966140438) (lf 8389599349) (lf 8389599349))) (node (node (lf 112709673787531) (lf 1035926879268028468) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 837768494790950964) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002650) (lf 1044959918052671508) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114808558) (lf 1044956070835716132) (lf 17114808558) (lf 17114808558))) (node (node (lf 152833659912198) (lf 138547391594580) (lf 152833659912198) (lf 152833659912198)) (node (lf 4228325425) (lf 9371927876426256826426) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 1022435875822960708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 120959432949822) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 1008905279020367900) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 9371927887421373104206) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 972854491634925580) (lf 1958091) (lf 1958091)) (lf 3293529))) (node (node (node (lf 581639) (lf 102263641554972) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 837764096207568940) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 1144039658134306916) (lf 114912858317001) (lf 114912858317001)) (node (lf 1684415537923154022) (lf 1153022670011826202) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 1187857) (lf 1035930177937129530) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 981883682867068980) (lf 134702591025317) (lf 134702591025317)) (node (lf 123160135155916) (lf 1022407286104293408) (lf 123160135155916) (lf 123160135155916)) (node (lf 3547567) (lf 1044938479454978096) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 123154362990688) (lf 14563942553) (lf 14563942553)) (node (lf 14161633475) (lf 102262635364410) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 140752723837016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 1153049061109858372) (lf 3359035) (lf 3359035))) (node (node (lf 6641602578041397330052) (lf 1135009369000722460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893197963) (lf 1135020364117442638) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 846761402273316884) (lf 8389500973) (lf 8389500973)) (lf 3490145))) (node (node (node (lf 1384581) (lf 8926461980) (lf 1384581) (lf 1384581)) (node (lf 16040468647) (lf 1026915279752036396) (lf 16040468647) (lf 16040468647)) (node (lf 6107586579) (lf 1022401787203895308) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 990883188224344096) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 1008918475777507404) (lf 11879456909) (lf 11879456909)) (node (lf 8120639541) (lf 1144013269855240244) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 1044959919126413348) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 103366441812024) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 126452763656294) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 1135019264605585484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 720652908340887564) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359043) (lf 140753058463838) (lf 3359043) (lf 3359043))) (node (node (lf 1384489) (lf 1144027563506122780) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1135032458745249876) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911055) (lf 8560117993903508357140) (lf 16040911055) (lf 16040911055)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 1144037459110920220) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465414) (lf 1035947769116541018) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056437) (lf 140752253517844) (lf 2056437) (lf 2056437))) (node (node (lf 11476885643) (lf 94566053412871) (lf 11476885643) (lf 11476885643)) (node (lf 3557187603) (lf 9371972904725949218860) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 140748226543648) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801187861) (lf 1135020364855738446) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1008908577555513402) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214162190496) (lf 124807724630084) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359011) (lf 140750643232836) (lf 3359011) (lf 3359011))) (node (node (lf 15100813457) (lf 981879282806915100) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 1135019264605814860) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 120958896668684) (lf 811083) (lf 811083)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 6862999537914772619308) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 9371981940512506298464) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566565) (lf 127558113624086) (lf 8389566565) (lf 8389566565))) (node (node (lf 918813498284261508) (lf 1144013269854748677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 8412634130898297126964) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439131) (lf 15235252246) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304291885280) (lf 1153018272770555942) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 3825410071) (lf 1026940570868416602) (lf 3825410071) (lf 3825410071)) (node (lf 175926021652528) (lf 1008908579166224442) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705812644037) (lf 140752723673156) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506477) (lf 17181671486) (lf 3506477) (lf 3506477))) (node (node (lf 55528894308389) (lf 98964099989532) (lf 55528894308389) (lf 55528894308389)) (node (lf 8560262142083443769540) (lf 9298167932724164952142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056395) (lf 140746884366348) (lf 2056395) (lf 2056395)) (lf 3440987))) (node (node (node (lf 204817) (lf 113258623778844) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 918828887621337132) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 126451891175526) (lf 123709085556937) (lf 123709085556937)) (node (lf 66527500640313) (lf 140750106083354) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957263) (lf 102263641997370) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 1008905280094470196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690034767) (lf 1022424878290599968) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 1153029268558086192) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1144037459715145824) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 1144016568390189114) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 17181728988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 1153040265822011472) (lf 3506491) (lf 3506491))) (node (node (lf 8412526040113757855876) (lf 1008918473160097820) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 1008926169741606996) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 846764700808249364) (lf 15906676909) (lf 15906676909)) (lf 3391845))) (node (node (node (lf 1646737) (lf 139646432673797) (lf 1646737) (lf 1646737)) (node (lf 130853696258214) (lf 8265123224305089069100) (lf 130853696258214) (lf 130853696258214)) (node (lf 14698569923) (lf 124807187365900) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884980) (lf 1153018272367902752) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14027202705) (lf 112157702848517) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457250336) (lf 103365904982064) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211543) (lf 990899682509619256) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635340) (lf 1144040757645852679) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630151028807) (lf 981896877006602316) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807456308923179341512744) (lf 990876589812301836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205)) (node (node (lf 7046766631) (lf 126450682986524) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 1135033558256894036) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958095) (lf 1044938477575929876) (lf 1958095) (lf 1958095)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 1135032458745249820) (lf 3959775243) (lf 3959775243)) (node (lf 131405666967751) (lf 1135026961187209306) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056419) (lf 120956614033430) (lf 2056419) (lf 2056419))) (node (node (lf 24740957921293) (lf 1144008871808172039) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550840499) (lf 94566053969964) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1044959917650018318) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 1153018272636338212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810731505810817156) (lf 119852807913479) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 1135009369000935482) (lf 139100905971885) (lf 139100905971885)) (node (lf 811075) (lf 17181728956) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 140751448539216) (lf 3260709) (lf 3260709))) (node (node (lf 2885984291) (lf 94565516541980) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 981897974504915022) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 140746884104204) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 11068262641749675245580) (lf 9371756731943835041836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62127843434513) (lf 1135030259722158176) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 990879889286758426) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 102263507550266) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741415444) (lf 927840486801653812) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1126020867820175514) (lf 17181728790) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162371) (lf 990893084902883376) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 119855693889626) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1026922977138868282) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 124809335406672) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 990906280384790596) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 927843783054671900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 1026933972792016974) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 990893082621181966) (lf 7584194661) (lf 7584194661)) (lf 3162463))) (node (node (node (lf 598057) (lf 5637373959) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 918828890037256236) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 1144040757646000230) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496542763149099064) (lf 1153029267081691162) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 8486529193584326639668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357932669026382) (lf 124805307940896) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178765) (lf 1153040263674527792) (lf 3178765) (lf 3178765))) (node (node (lf 10404368996933625331722) (lf 125351842578439) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97926090784102505085681668) (lf 927853680941187148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 140753059471464) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1153049061915164752) (lf 3350935) (lf 3350935))) (node (node (lf 1324114368224616454) (lf 1144026463994478620) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12248998395249496195084) (lf 119854821228628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 846766899831537684) (lf 1957999) (lf 1957999)) (lf 3539301))) (node (node (node (lf 7379454317793767374980) (lf 810742499852582956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130853293572238) (lf 9298140892434703007788) (lf 130853293572238) (lf 130853293572238)) (node (lf 46734814781461) (lf 124809334849548) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719069) (lf 120958896832544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1812127763) (lf 112158239719431) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 918836586081779770) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 1022431476434206768) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 990910677626060856) (lf 3326231) (lf 3326231))) (node (node (lf 10738679950) (lf 9060679792) (lf 10738679950) (lf 10738679950)) (node (lf 12027736546106405347334) (lf 1008918474770874444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 7674566187574735667212) (lf 128108541542600) (lf 128108541542600)) (lf 3162439)) (node (node (lf 3825606697) (lf 139646433132572) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 138546787582036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 7969876226739257507860) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1135033558256893980) (lf 12550774955) (lf 12550774955)) (node (lf 131405532684431) (lf 9372081016405773746266) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 103365904564246) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 927840488210939956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 837768492375031860) (lf 1466531) (lf 1466531)) (node (lf 15101272217) (lf 1022424877485293588) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 103365099372580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98966248267908) (lf 126452763508820) (lf 98966248267908) (lf 98966248267908)) (node (lf 1135011022429913260) (lf 8486484160886587736122) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 17181728830) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 127558114312296) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 918833285130780700) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 113257751412814) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1153030365653811212) (lf 1941707) (lf 1941707)) (lf 3539285))) (node (node (node (lf 1613957) (lf 94560953008135) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786243596) (lf 8043618180232095678508) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 1035953266674679908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443547829) (lf 846773497304055834) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187983) (lf 1026922978548154426) (lf 1187983) (lf 1187983)) (node (lf 103916265447589) (lf 1026919677798547508) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 1022424877887946778) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 936852088397889584) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 1035951068523839584) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 1035930176393625658) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 140752723771472) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 120959433162820) (lf 3506485) (lf 3506485))) (node (node (lf 125906229436579) (lf 1026922976333217820) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 1035941172046774350) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 828743699054903316) (lf 8389501029) (lf 8389501029)) (lf 3342687))) (node (node (node (lf 1384583) (lf 126452763508764) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 927836088755142700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1144052852273938552) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 120956614590490) (lf 1007675) (lf 1007675))) (node (node (lf 10805715087) (lf 1144016568994218042) (lf 10805715087) (lf 10805715087)) (node (lf 12349489318) (lf 1035926877858742324) (lf 12349489318) (lf 12349489318)) (node (lf 1576329145255452750) (lf 1022418281489170468) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3211535) (lf 140749300285488) (lf 3211535) (lf 3211535))) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 125907840311491) (lf 981896874993287244) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 7969660049559096819724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 1153049062452035672) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 1026933971449659420) (lf 1368227) (lf 1368227)) (node (lf 12249124497688531337228) (lf 1144037459110920276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 846773496901402644) (lf 8523735143) (lf 8523735143)) (lf 3457383))) (node (node (node (lf 1812062219) (lf 1008900883457245228) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 1008900882047959084) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 1022398488803180558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224522429) (lf 140748226281504) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 927843783457488954) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345441489) (lf 124807187726392) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375389) (lf 140752253812792) (lf 3375389) (lf 3375389))) (node (node (lf 1310862) (lf 138547391594616) (lf 1310862) (lf 1310862)) (node (lf 15503777987) (lf 1026932873280389196) (lf 15503777987) (lf 15503777987)) (node (lf 128108541313192) (lf 7674638245168773726220) (lf 128108541313192) (lf 128108541313192)) (lf 3342663)) (node (node (lf 11879653543) (lf 119854284357660) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 1008926171352268890) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1153029266679037972) (lf 958547) (lf 958547)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 123152819290140) (lf 15637749925) (lf 15637749925)) (node (lf 61029271347279) (lf 9298185953719744233562) (lf 61029271347279) (lf 61029271347279)) (node (lf 811059) (lf 1153040261795479572) (lf 811059) (lf 811059))) (node (node (lf 13624254603) (lf 94565516541959) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1026915280557473836) (lf 1466419) (lf 1466419)) (node (lf 14497235142) (lf 1022413881966198798) (lf 14497235142) (lf 14497235142)) (node (lf 9445872513900345131196) (lf 1153040262600785952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46732801122323) (lf 113258624122958) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126003273486450858) (lf 9298086856935755857978) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1013430876934635680) (lf 1044959920468590648) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 972885284268736580) (lf 3211553) (lf 3211553))) (node (node (lf 6509830161) (lf 918828887084204060) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 9298194953222417596492) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8560117989505461846028) (lf 909411) (lf 909411)) (lf 3490125))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 138546787581980) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1035951067114553440) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 17181409302) (lf 8121131109) (lf 8121131109))) (node (node (lf 112711552835723) (lf 98964972896308) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 9371783757939645825076) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844702937114) (lf 140752723279892) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304359002337) (lf 140752253648932) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1253401) (lf 138547525812308) (lf 1253401) (lf 1253401)) (node (lf 4228325409) (lf 8412724206189379584058) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 124809335308356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 140751447654462) (lf 3391789) (lf 3391789))) (node (node (lf 55528357404707) (lf 1026919677798285340) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335817) (lf 8412724217184495861838) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 120955675066380) (lf 1958059) (lf 1958059)) (lf 3342681))) (node (node (node (lf 1171591) (lf 112155286536197) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 837764096744439852) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 1135032458745413732) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528440295513) (lf 103364428283930) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140973581) (lf 102262098051077) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 9371927873127721943092) (lf 134702591025301) (lf 134702591025301)) (node (lf 138553499295962) (lf 1022408385615937568) (lf 138553499295962) (lf 138553499295962)) (node (lf 3383707) (lf 140750106263600) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 1144037459110920197) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 1135009369001164858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 15235514462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 1153035867104346182) (lf 3391803) (lf 3391803))) (node (node (lf 8412490009117514285188) (lf 1144016568389681180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504387) (lf 1144027563506401358) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 990876590349172756) (lf 7315497005) (lf 7315497005)) (lf 3514795))) (node (node (node (lf 1646725) (lf 138546786828293) (lf 1646725) (lf 1646725)) (node (lf 16040468623) (lf 94565516869676) (lf 16040468623) (lf 16040468623)) (node (lf 1794259) (lf 1022405085738827788) (lf 1794259) (lf 1794259)) (node (lf 2072701) (lf 846773497706709024) (lf 2072701) (lf 2072701))) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 8120639529) (lf 1144013269855305780) (lf 8120639529) (lf 8120639529)) (node (lf 53332287299617) (lf 140752723410980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 1044938479991849016) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 126452897874022) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 1144026463994544204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 120955674476556) (lf 66527500738601) (lf 66527500738601)) (lf 3424579)) (node (node (lf 2751782949) (lf 119852807913500) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 1144039658134208596) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 1153022669609173012) (lf 1958119) (lf 1958119)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1035953265466703900) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298194960918998990938) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007267) (lf 140747421237268) (lf 2007267) (lf 2007267))) (node (node (lf 13624369291) (lf 1135001673023848492) (lf 13624369291) (lf 13624369291)) (node (lf 3959840803) (lf 1035922479812231212) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769429) (lf 1022431474152505358) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 1153049058693939232) (lf 2089087) (lf 2089087))) (node (node (lf 83417800140907063963435012) (lf 1144027563976278094) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399665325) (lf 1035930175722389562) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859683) (lf 124808529936464) (lf 1859683) (lf 1859683)) (node (lf 3424547) (lf 140750777450566) (lf 3424547) (lf 3424547))) (node (node (lf 123156108083344) (lf 1008900880973791260) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286981) (lf 1144026463994773580) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1044938477039058956) (lf 811051) (lf 811051)) (lf 3244369))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523155985) (lf 123153356292192) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 17181671446) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046280383705464964) (lf 1144013270325116980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716797751741530148) (lf 9371864822732938641460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733373595) (lf 124807723646998) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304291885280) (lf 103365233590310) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5972893719) (lf 1035947769988956250) (lf 5972893719) (lf 5972893719)) (node (lf 175926021652512) (lf 9298167921729048674362) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108474179749) (lf 124809335324742) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 17180639294) (lf 3522861) (lf 3522861))) (node (node (lf 55528894341157) (lf 1135006070465789980) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 9371954909019137376334) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1153049057351761932) (lf 1663147) (lf 1663147)) (lf 3473755))) (node (node (node (lf 335889) (lf 113254932381703) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 8043699245025388494892) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 1135033558256975974) (lf 123709085556881) (lf 123709085556881)) (node (lf 13872496543863466164312) (lf 120956614328346) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 102262634921989) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1008905280631341108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701915) (lf 1022431475360464928) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 1035953267547095140) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 927853679062138956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071984270166999238) (lf 17181925596) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3522875) (lf 1044956073788506192) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 112157702848540) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1026940568519524436) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 990879888884105236) (lf 16980484301) (lf 16980484301)) (lf 3424613))) (node (node (node (lf 1384601) (lf 139646903238684) (lf 1384601) (lf 1384601)) (node (lf 1071953479747289230) (lf 8412697176895033917484) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569875) (lf 1022424876948422668) (lf 14698569875) (lf 14698569875)) (node (lf 208915598884972) (lf 990893083829141536) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1204243) (lf 112159112429644) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 8265060181606887161914) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401054597152) (lf 124807187660848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227927) (lf 1153029269094957112) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 8053981189) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027628456416746422278) (lf 9371927886321861476428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108807751456828358694338600) (lf 1153006176397639692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973)) (node (node (lf 3288670245) (lf 7516880924) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 1144040757645852756) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 140750106034196) (lf 62129856913489) (lf 62129856913489)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 1144039658134208540) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912858267791) (lf 1144034160576168026) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 140747823333398) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 1144008872412823596) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170915) (lf 1144008871808729132) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 1022408384810631188) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 846777896021721124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 123154228576340) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916332548268) (lf 1144016568389894202) (lf 103916332548268) (lf 103916332548268)) (node (lf 811043) (lf 17181925564) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 120960776110168) (lf 3309861) (lf 3309861))) (node (node (lf 3422871587) (lf 94566053412892) (lf 3422871587) (lf 3422871587)) (node (lf 7047159881) (lf 1008919572671791182) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 990899679556829196) (lf 1958125) (lf 1958125)) (lf 3424597))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292772) (lf 7527109346167288709164) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843418185) (lf 1144037459111116896) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852433461) (lf 1153009475872096282) (lf 7852433461) (lf 7852433461))) (node (node (lf 1215980696489771014) (lf 1008908577555300357) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740197) (lf 9371873829932193398836) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224362949183415074970) (lf 17181925398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 1153022671488221232) (lf 3227907) (lf 3227907))) (node (node (lf 3825475609) (lf 119855828107354) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 1026922977675739194) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 124808529166416) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391797) (lf 1153035866970128452) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044227608580) (lf 102260219002908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107521035) (lf 9298185947122674466894) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 140750105985038) (lf 8389533805) (lf 8389533805)) (lf 3244383))) (node (node (node (lf 79791760605869320014184452) (lf 119855693643804) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 9371864818334892130348) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229322190992) (lf 138546787582064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1024123) (lf 990906277566218266) (lf 1024123) (lf 1024123))) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 1026919678603984948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1576312652513886286) (lf 140752723378208) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195149) (lf 120958090985520) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 125353252028516) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 927853681478058060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 1044956074325377112) (lf 3375425) (lf 3375425))) (node (node (lf 11342766243) (lf 113255335444508) (lf 11342766243) (lf 11342766243)) (node (lf 100344827885064449117683724) (lf 1135026961187029076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 990882087907393556) (lf 7584211047) (lf 7584211047)) (lf 3359079))) (node (node (node (lf 1006739467) (lf 837764097616855084) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1044959917515800588) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224719037) (lf 1044938478381236256) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 112159246712908) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 918836586618650682) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474257) (lf 124809335144496) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162395) (lf 1153040264211398712) (lf 3162395) (lf 3162395))) (node (node (lf 10738679950) (lf 138547391594608) (lf 10738679950) (lf 10738679950)) (node (lf 13893181639) (lf 9371954907919625748556) (lf 13893181639) (lf 13893181639)) (node (lf 128108541542568) (lf 990879888347234316) (lf 128108541542568) (lf 128108541542568)) (lf 3211591)) (node (node (lf 7046832169) (lf 1008926169741606940) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 139646433427540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 990899680093700116) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 1144040757645852700) (lf 11611234443) (lf 11611234443)) (node (lf 1071971074416656582) (lf 8486529217773582450784) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1728691) (lf 120958090608662) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 98964972666932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 8264979113515059462196) (lf 1466515) (lf 1466515)) (node (lf 123159866572952) (lf 1022425976996937748) (lf 123159866572952) (lf 123159866572952)) (node (lf 140754603163886) (lf 140750106165284) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1252013892092182534) (lf 8926396500) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150149804) (lf 981886980865081402) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859747) (lf 17181925438) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 17181671612) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 927840484519739420) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1135020364117213262) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 990906276626694156) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 122887) (lf 98964972404764) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 9298194966416557129828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 990888685379911706) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171595) (lf 1035930175722176517) (lf 1171595) (lf 1171595)) (node (lf 103916265447573) (lf 98964100251700) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053766861) (lf 124809334964250) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 972880885416919088) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 123154228707424) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 1035930176930496570) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127207) (lf 140751448006736) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522869) (lf 1044956072983199812) (lf 3522869) (lf 3522869))) (node (node (lf 99517413531813) (lf 1035930175722176540) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 9298194954321929224270) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 103364025303060) (lf 7315693645) (lf 7315693645)) (lf 3375457))) (node (node (node (lf 1646727) (lf 126450682527751) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 927836089292013612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1022395190134030348) (lf 6107603027) (lf 6107603027)) (node (lf 2072827) (lf 1044956070164627482) (lf 2072827) (lf 2072827))) (node (node (lf 11879456911) (lf 927853682350473292) (lf 11879456911) (lf 11879456911)) (node (lf 1507494) (lf 1035926878395613236) (lf 1507494) (lf 1507494)) (node (lf 1843297) (lf 124807187562532) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 1153049059767681072) (lf 3244303) (lf 3244303))) (node (node (lf 14698373275) (lf 126451354222597) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 1035940071327039564) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 990873291277369356) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 127558113624158) (lf 3506497) (lf 3506497))) (node (node (lf 15503515811) (lf 113257214492700) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301387) (lf 1035953265466703956) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 990888684977258516) (lf 7449927759) (lf 7449927759)) (lf 3211625))) (node (node (node (lf 5033385995) (lf 1026915281966759980) (lf 5033385995) (lf 5033385995)) (node (lf 11216124826914660876304) (lf 1008900882584829996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486509076) (lf 124804099391502) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 139104664527037) (lf 990899680899006496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161240211) (lf 1144026463994478599) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 8265069188806141919290) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 1022424879901212728) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 140749837156408) (lf 3391773) (lf 3391773))) (node (node (lf 1261710) (lf 139646903238776) (lf 1261710) (lf 1261710)) (node (lf 15503843527) (lf 9298185946023162839116) (lf 15503843527) (lf 15503843527)) (node (lf 128108407095464) (lf 990888684440387596) (lf 128108407095464) (lf 128108407095464)) (lf 3375437)) (node (node (lf 12416524455) (lf 119854821228572) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 9298167939321234718810) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 1153030366190682132) (lf 958515) (lf 958515)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3309943) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 123153356161052) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 9371972930014716657754) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 120956211937300) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 94566053412869) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1026915281094344748) (lf 3959857203) (lf 3959857203)) (node (lf 1769670) (lf 124807187382286) (lf 1769670) (lf 1769670)) (node (lf 9445872513900345000124) (lf 1044956070567280672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46731190542357) (lf 113258758340686) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 9371873833230728282170) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214430691488) (lf 140749837197368) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244321) (lf 120959433932868) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164750401552) (lf 927836086473162780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 9371981929517390020684) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1153022669072302092) (lf 909387) (lf 909387)) (lf 3359055))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 139646433427484) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1035951067651424352) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 14764458006) (lf 8121131093) (lf 8121131093))) (node (node (lf 112711552868493) (lf 98964972961844) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579221) (lf 918833285667848244) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388194831515674) (lf 140754333892628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304291885280) (lf 1153049058962374692) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1677910037) (lf 139646903238740) (lf 1677910037) (lf 1677910037)) (node (lf 4228259873) (lf 8486511182484352008250) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 124807723860036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 14764720190) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275619) (lf 1035926877187244060) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077641) (lf 1008919573745631310) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 1044956069225103372) (lf 1859787) (lf 1859787)) (lf 3359067))) (node (node (node (lf 1368199) (lf 112159112134684) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 9371783753541599313964) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858316945) (lf 1144039658134372452) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528440295481) (lf 120958896783386) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214731791) (lf 102263507779642) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 8412724202890844700724) (lf 103915996881045) (lf 103915996881045)) (node (lf 138553297944780) (lf 1022413883174158368) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 140749300023344) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1144037459580928096) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1144016568390123578) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 127558584336488) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 140752253927494) (lf 3440955) (lf 3440955))) (node (node (lf 8412526037914533249156) (lf 927853678659469340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 1135020364117508174) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1153006176934510612) (lf 16980484325) (lf 16980484325)) (lf 3539297))) (node (node (node (lf 1253521) (lf 138547391594524) (lf 1253521) (lf 1253521)) (node (lf 16040386703) (lf 94566053740588) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 1022408384273760268) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756268) (lf 7674638256163890004000) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879587985) (lf 1026932871938015239) (lf 11879587985) (lf 11879587985)) (node (lf 8120639513) (lf 7600977394952135344186) (lf 8120639513) (lf 8120639513)) (node (lf 1585320401457315920) (lf 1022413883576811558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 140750106329144) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 1135033558861054054) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649892996) (lf 8265123241897275113548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 140746883776524) (lf 66528037642313) (lf 66528037642313)) (lf 3490115)) (node (node (lf 3288670247) (lf 123151745450012) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 126451354222676) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718415) (lf 882808890990297108) (lf 17114718415) (lf 17114718415)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 125351842578460) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300615) (lf 9371981937213971415130) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 1153049057888632852) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1144008871808172037) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 1035922480349102124) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865737) (lf 1022435872199081998) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975096895) (lf 846773497975144484) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 83418980732527781374738436) (lf 1144027563506122759) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021045) (lf 102262098264122) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 124809066807384) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 972891881338503248) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 1026915279751708700) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1135019264605880396) (lf 7047028805) (lf 7047028805)) (node (lf 1007659) (lf 140750105968652) (lf 1007659) (lf 1007659)) (lf 3260753))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 24741897609229) (lf 8412526040109193527340) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1135030259722092640) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566517) (lf 140753058463766) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891447050372) (lf 1144013269854748679) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741530132) (lf 8265069185507607035956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020867820241098) (lf 124808529051670) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249059040) (lf 140750106181670) (lf 17249059040) (lf 17249059040))) (node (node (lf 2214797333) (lf 119855693824090) (lf 2214797333) (lf 2214797333)) (node (lf 175926021586976) (lf 9371954898024021098554) (lf 175926021586976) (lf 175926021586976)) (node (lf 134705543946405) (lf 140752723689542) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244337) (lf 140753058463806) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 1144013269854748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 8486529207877977800782) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 846773496498749454) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139))) (node (node (node (lf 598033) (lf 5637373957) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 1144040757645934694) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164280) (lf 140747823628314) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288473613) (lf 102263507845178) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 9298167918430513791028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701903) (lf 1022435873407041568) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 1153035865627951152) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707979) (lf 1035953267681312868) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042054213) (lf 8412643151291691417676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 17181728862) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3277119) (lf 140752254009424) (lf 3277119) (lf 3277119))) (node (node (lf 1324080283297005574) (lf 112158239719452) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388872717) (lf 1035947767908483156) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1153009475469443092) (lf 16980484269) (lf 16980484269)) (lf 3457381))) (node (node (node (lf 1646745) (lf 139646432673799) (lf 1646745) (lf 1646745)) (node (lf 130853696258190) (lf 981879284283686956) (lf 130853696258190) (lf 130853696258190)) (node (lf 48933972369477) (lf 1022425976460066828) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436586065756268) (lf 1153022670414479392) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 112157702848519) (lf 1543675923) (lf 1543675923)) (node (lf 101716906541208) (lf 8412634134196832010298) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890961617) (lf 138001327194160) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 990906279579484216) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 8926462064) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 8412724216084984234060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 6493974566855176880140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741)) (node (node (lf 3825541157) (lf 8053751836) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 8053981268) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 120956211675156) (lf 62129454063665) (lf 62129454063665)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1417387) (lf 126451354222620) (lf 1417387) (lf 1417387)) (node (lf 131405666967695) (lf 1135026961187274842) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 828750296124751894) (lf 2056371) (lf 2056371))) (node (node (lf 42334217707533) (lf 837768495663366196) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 1135001672419835948) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 1022413882368851988) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 990893084097576996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810731505810817156) (lf 123154362794068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150198964) (lf 8265123232001670463546) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 124807723647038) (lf 1876195) (lf 1876195)) (node (lf 3326245) (lf 1044953873423073368) (lf 3326245) (lf 3326245))) (node (node (lf 3422904355) (lf 1144008871808172060) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 1026933971449708622) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 882782499087351820) (lf 1941731) (lf 1941731)) (lf 3473749))) (node (node (node (lf 1220741) (lf 94560953008133) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292748) (lf 7600896322462261133356) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192781) (lf 9372081019704308629600) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549861) (lf 990882088310046746) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593089371192508422) (lf 1008908580038639674) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740181) (lf 981883680853753908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020317460381850) (lf 1022405086678351898) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3252619) (lf 882808892869345328) (lf 3252619) (lf 3252619))) (node (node (lf 5972959257) (lf 1135026961791287386) (lf 5972959257) (lf 5972959257)) (node (lf 5033746499) (lf 9298185936127558189114) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 1044959922079203408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 990910678431367236) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499043) (lf 981886979388424220) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893214411) (lf 9371972923417646891086) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 140752253468686) (lf 7584194637) (lf 7584194637)) (lf 3277151))) (node (node (node (lf 1187975) (lf 123154228576284) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 927836086876094508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 139646433427568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 1153035864151556122) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 1144016568860000314) (lf 5436219409) (lf 5436219409)) (node (lf 12349489318) (lf 1026919679140855860) (lf 12349489318) (lf 12349489318)) (node (lf 1576329145255452762) (lf 140754333990944) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3244301) (lf 1044956071641022512) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 125353386246244) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 9298086866831360507980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 6789068428839538032652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 140752254074968) (lf 3408193) (lf 3408193))) (node (node (lf 1384615) (lf 981897974504865820) (lf 1384615) (lf 1384615)) (node (lf 12249124497688531386380) (lf 1144034160575987796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 1153011674492731412) (lf 8523751535) (lf 8523751535)) (lf 3408231))) (node (node (node (lf 1812045835) (lf 918828891043889196) (lf 1812045835) (lf 1812045835)) (node (lf 7583703085) (lf 8412724198492798189612) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623812) (lf 140752723214348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224653533) (lf 140750106132512) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013707411) (lf 1135019265209892940) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 9298077849736501100602) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890896033) (lf 140752723509296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 120958627856440) (lf 3195163) (lf 3195163))) (node (node (lf 1310874) (lf 139646903238768) (lf 1310874) (lf 1310874)) (node (lf 15503794375) (lf 8486529206778466173004) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 1153009474932572172) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227975)) (node (node (lf 7046897705) (lf 1026940568519524380) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 8412724223781565628506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 882786897133862932) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 8053981212) (lf 1400995) (lf 1400995)) (node (lf 936862535504150670) (lf 1026943867859796064) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1126034062429536434) (lf 140749299908630) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 81000834017446539126980612) (lf 981883683739484212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8486340042399976734772) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1022431474555158548) (lf 1794139) (lf 1794139)) (node (lf 140754603163886) (lf 990899681167441956) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1252013892092182534) (lf 8926462036) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8523341883) (lf 981886981401952314) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1022425980218163268) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 17181409374) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 98961684070428) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 981897975981359182) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1153035863212032012) (lf 1958115) (lf 1958115)) (lf 3211609))) (node (node (node (lf 188423) (lf 98965106622492) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 8412553061706957799468) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461298454544) (lf 9371981942711529554020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 1153018271965249562) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 1035930177802911802) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 1144013269855010868) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103322218701) (lf 1044959918455324698) (lf 139103322218701) (lf 139103322218701)) (node (lf 3449251) (lf 120958896963632) (lf 3449251) (lf 3449251))) (node (node (lf 14563877013) (lf 123154362925152) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 9298194943326812946490) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 124809335472216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 140752253911108) (lf 3277113) (lf 3277113))) (node (node (lf 125906229469349) (lf 102262098051100) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893198019) (lf 9371981930616901648462) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 120956211347476) (lf 7315693613) (lf 7315693613)) (lf 3408225))) (node (node (node (lf 1187973) (lf 7516422149) (lf 1187973) (lf 1187973)) (node (lf 11879669903) (lf 9371873825534146887724) (lf 11879669903) (lf 11879669903)) (node (lf 5704933443) (lf 1022398488668962828) (lf 5704933443) (lf 5704933443)) (node (lf 2089211) (lf 140752253567002) (lf 2089211) (lf 2089211))) (node (node (lf 14026940559) (lf 981896877879017548) (lf 14026940559) (lf 14026940559)) (node (lf 1458342) (lf 9371981916323250487348) (lf 1458342) (lf 1458342)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 936852088934760504) (lf 3260687) (lf 3260687))) (node (node (lf 981886983751221386) (lf 126452763590758) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 112157702914124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 666609716973174796) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 17181671518) (lf 3522881) (lf 3522881))) (node (node (lf 15503515811) (lf 113257751363612) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 125351842578516) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 1153018271562596372) (lf 8523735119) (lf 8523735119)) (lf 3309929))) (node (node (node (lf 9597722763) (lf 1035922481221517356) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9298167914032467279916) (lf 11879686313) (lf 11879686313)) (node (lf 14564352199) (lf 1022405085873045518) (lf 14564352199) (lf 14564352199)) (node (lf 139104664395965) (lf 1153029267484344352) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 945853788618653843) (lf 113258623828046) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 94905178124557991190806554) (lf 8486430117691059191866) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345441441) (lf 120958627897400) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490077) (lf 14765490238) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 139647037456504) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 9371972922318135263308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1153018271025725452) (lf 909421) (lf 909421)) (lf 3391821)) (node (node (lf 15637749927) (lf 1135026961187029020) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139655) (lf 9371954915616207143002) (lf 44535523139655) (lf 44535523139655)) (node (lf 974947) (lf 990906277163565076) (lf 974947) (lf 974947)) (lf 3424627))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 1135030259721961500) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 1035947768579670106) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 1044956069761974292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 94566926450732) (lf 13624270987) (lf 13624270987)) (node (lf 3557187619) (lf 9298185928430976794668) (lf 3557187619) (lf 3557187619)) (node (lf 1720518) (lf 1022424877082640398) (lf 1720518) (lf 1720518)) (node (lf 9445872513899808129212) (lf 140752253616160) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46732801155093) (lf 1135020364721520718) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 981886979388637242) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214430625952) (lf 140752723574840) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3277089) (lf 1044942878306795588) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 94563637493788) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 112158240014412) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 103363488759820) (lf 909355) (lf 909355)) (lf 3457359))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1144052852273938460) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 9298194964217533874272) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 140751447654422) (lf 8121131061) (lf 8121131061))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 8265060178308352278580) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 124805307432982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059068) (lf 846773498109362214) (lf 17249059068) (lf 17249059068))) (node (node (lf 2214797335) (lf 1026940570734198874) (lf 2214797335) (lf 2214797335)) (node (lf 3825606689) (lf 1008908578629353530) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 127558113624126) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 98963563118620) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143177) (lf 1008919574282502222) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 140752253452300) (lf 1859755) (lf 1859755)) (lf 3391835))) (node (node (node (lf 1630343) (lf 112155286536199) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 7600977387255553949740) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573265) (lf 9372081021903331885156) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528440164409) (lf 1044938477978583066) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3288473615) (lf 102262098051079) (lf 3288473615) (lf 3288473615)) (node (lf 134702859460757) (lf 8486511179185817124916) (lf 134702859460757) (lf 134702859460757)) (node (lf 138553499295948) (lf 124807187529760) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 990899681972748336) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397643) (lf 1144037459110920199) (lf 32437539397643) (lf 32437539397643)) (node (lf 46734412128323) (lf 1135009369001230394) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 17181671523) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 990910679236673616) (lf 3473723) (lf 3473723))) (node (node (lf 8412526040113556504708) (lf 981896874993221660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 1144027563506466894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 6789122476433113088020) (lf 15906676941) (lf 15906676941)) (lf 3375461))) (node (node (node (lf 1384593) (lf 138546786828295) (lf 1384593) (lf 1384593)) (node (lf 96768433111182) (lf 1144008871808499756) (lf 96768433111182) (lf 96768433111182)) (node (lf 1728659) (lf 1022413881831981068) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756268) (lf 990888685782564896) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14027071633) (lf 1035940073407561804) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 918836584202731578) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457315872) (lf 1022418282294476848) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 140749836894264) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635348) (lf 1144040758115811430) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 981896876469731404) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 846761401736445964) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 3825541159) (lf 125351037141020) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 126451891093588) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 120958896734228) (lf 2089199) (lf 2089199)) (lf 3506539)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 125352379449372) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 119854821408858) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 720660604922314774) (lf 2007219) (lf 2007219))) (node (node (lf 42333143932939) (lf 1144008872278605868) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482931) (lf 9371981911925203976236) (lf 1482931) (lf 1482931)) (node (lf 66526426865689) (lf 124809334865934) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 990888686051000356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980840614172431630340) (lf 119855693643860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021037) (lf 102262635135034) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 127558584074344) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 1044949475376562256) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1035922479140667420) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1144026463994839116) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 120955674804236) (lf 614443) (lf 614443)) (lf 3342673))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 810742498443296812) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1144037459111051360) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564565) (lf 846764701210902554) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891648401540) (lf 918836587491065914) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716796102272647188) (lf 8412643138097551884340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020867820241050) (lf 15235514390) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249042656) (lf 846777896827027504) (lf 17249042656) (lf 17249042656))) (node (node (lf 3825410069) (lf 119854284357639) (lf 3825410069) (lf 3825410069)) (node (lf 175925618933792) (lf 8486529196882861523002) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229124) (lf 1022435876628267088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 1153030369411907652) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 918836583665713180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107537483) (lf 1026933972255146062) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1153018271159943182) (lf 1941613) (lf 1941613)) (lf 3539291))) (node (node (node (lf 335897) (lf 8926167068) (lf 335897) (lf 335897)) (node (lf 130304812884133) (lf 918828889500385324) (lf 130304812884133) (lf 130304812884133)) (node (lf 8265082710607389065360) (lf 1135033558257041510) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466033208) (lf 990899680496353306) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5435957261) (lf 102262634921991) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 9371954894725486215220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451407) (lf 124809335013408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 990910677089189936) (lf 3326217) (lf 3326217))) (node (node (lf 10404224881745549475850) (lf 125353251962980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55531042086981) (lf 8486430127586663841868) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 17181925470) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309887) (lf 140751447769168) (lf 3309887) (lf 3309887))) (node (node (lf 10847144904496058220550) (lf 1135019264605519900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 119854284357716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 6789140490831622602772) (lf 15906480301) (lf 15906480301)) (lf 3506533))) (node (node (node (lf 1646761) (lf 139647037456412) (lf 1646761) (lf 1646761)) (node (lf 130853696225422) (lf 981879284820557868) (lf 130853696225422) (lf 130853696225422)) (node (lf 48933972369429) (lf 1022431474018287628) (lf 48933972369429) (lf 48933972369429)) (node (lf 208915598835820) (lf 882808891795603488) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1812111379) (lf 112159112495180) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 8486421110491804434490) (lf 1531963) (lf 1531963)) (node (lf 141302345474265) (lf 1022424879364341808) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293463) (lf 1153035866164822072) (lf 3293463) (lf 3293463))) (node (node (lf 10805797007) (lf 8053981191) (lf 10805797007) (lf 10805797007)) (node (lf 12027736542807803314182) (lf 1008918474234003532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659625) (lf 846764700271378444) (lf 128108608659625) (lf 128108608659625)) (lf 3293509)) (node (node (lf 7046766629) (lf 138546787287068) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 139646433362004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 140747420975124) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 126451891093532) (lf 11611234467) (lf 11611234467)) (node (lf 113813078204559) (lf 1144034160576233562) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 140748226035734) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 918833288956182580) (lf 42334217805837) (lf 42334217805837)) (node (lf 1532083) (lf 1144008871808794668) (lf 1532083) (lf 1532083)) (node (lf 15101272265) (lf 124807187431444) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 1153022670682914852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 98966046916740) (lf 125353251864660) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551150198956) (lf 8412697184591615311930) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 17180680254) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 140751985410136) (lf 3162407) (lf 3162407))) (node (node (lf 87650737709102135901454371) (lf 837768490630152220) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 113257214541902) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 1153029266142167052) (lf 2056429) (lf 2056429)) (lf 3490133))) (node (node (node (lf 1351813) (lf 94566925828124) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 837764094328520748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843418129) (lf 1035953266137808996) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549813) (lf 990883187821690906) (lf 16980549813) (lf 16980549813))) (node (node (lf 1216014781417381894) (lf 1008908577555300359) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 103915996995733) (lf 1008905279020630068) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709890977997) (lf 124807187480602) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293443) (lf 891816092124102704) (lf 3293443) (lf 3293443))) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 97322144410151951708749891) (lf 9371972912422530613306) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 140751447810128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 1153040265016705092) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565667) (lf 1008908577555300380) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1035941171509903438) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 720657306387398676) (lf 7584194605) (lf 7584194605)) (lf 3318163))) (node (node (node (lf 1253511) (lf 125353251864604) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 8412643133699505373228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 1144052852273938544) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007707) (lf 990910675612794906) (lf 1007707) (lf 1007707))) (node (node (lf 9731956877) (lf 1144016568389681159) (lf 9731956877) (lf 9731956877)) (node (lf 1507506) (lf 9371972909123995729972) (lf 1507506) (lf 1507506)) (node (lf 12913288357932669026382) (lf 1022413883442593828) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162383) (lf 140752253747248) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 1135032459349426276) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943860034904068) (lf 9371873843126332932172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642343) (lf 846758103201513484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 140751984640088) (lf 3440961) (lf 3440961))) (node (node (lf 15503532199) (lf 1008919572671741980) (lf 15503532199) (lf 15503532199)) (node (lf 12249124496039062568972) (lf 123153356161108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 6789194534027151147028) (lf 7584211023) (lf 7584211023)) (lf 3424615))) (node (node (node (lf 2885787659) (lf 94566926155820) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 8486511174787770613804) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 140754333827084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304224653501) (lf 87967238963232) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 1144026463994478597) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 9371864826031473524794) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474209) (lf 140754334122032) (lf 141302345474209) (lf 141302345474209)) (node (lf 3244315) (lf 1044956072177893432) (lf 3244315) (lf 3244315))) (node (node (lf 10738679950) (lf 139647037456496) (lf 10738679950) (lf 10738679950)) (node (lf 13893165251) (lf 1026932872743518284) (lf 13893165251) (lf 13893165251)) (node (lf 1049465172316979368) (lf 846773496364531724) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260743)) (node (node (lf 11342766245) (lf 1035947767908483100) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 1008926170815397978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 8560172037099036901396) (lf 974965) (lf 974965)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 138546787516444) (lf 1532075) (lf 1532075)) (node (lf 1071971074416656526) (lf 1026943868396666976) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 140749836845078) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098436) (lf 1026919680013271092) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 837768494254080052) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002698) (lf 124809334915092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140754603163886) (lf 1153035864822644772) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 152833727062022) (lf 9060679764) (lf 152833727062022) (lf 152833727062022)) (node (lf 174830805049402) (lf 9298140900131284402234) (lf 174830805049402) (lf 174830805049402)) (node (lf 59930430971941) (lf 1022431477776384068) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309867) (lf 140753059151976) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 981883680853491740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 9298140911126400680014) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 990910674673270796) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 319495) (lf 102263507337244) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 8486340038001930223660) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461164236816) (lf 125352379547748) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800679) (lf 990893083426488346) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695887) (lf 1035930175722176519) (lf 1695887) (lf 1695887)) (node (lf 101716973625493) (lf 8265123228703135580212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520908) (lf 140752723329050) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3514795) (lf 103365904941104) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 123154228772960) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 9371981919621785370682) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 124809066037336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 140750642462788) (lf 3309881) (lf 3309881))) (node (node (lf 125906229502117) (lf 102262634922012) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537163) (lf 113257751642190) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 140747420647444) (lf 8389501005) (lf 8389501005)) (lf 3473761))) (node (node (node (lf 1253509) (lf 7516422151) (lf 1253509) (lf 1253509)) (node (lf 11879637135) (lf 981879282807242796) (lf 11879637135) (lf 11879637135)) (node (lf 5704933395) (lf 124803965173772) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 1153049058291286042) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 98964100481076) (lf 1515577) (lf 1515577)) (node (lf 53332690018337) (lf 124809335046180) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 120958897029176) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 126451354222599) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 112158239785036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 1153002877862707212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 140753059414120) (lf 3547567) (lf 3547567))) (node (node (lf 1892519) (lf 1135020364117164060) (lf 1892519) (lf 1892519)) (node (lf 121509793849485) (lf 125352379449428) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 990893083023835156) (lf 17114718439) (lf 17114718439)) (lf 3342697))) (node (node (node (lf 10403029131) (lf 94565516541957) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 9371954890327439704108) (lf 11879686289) (lf 11879686289)) (node (lf 14497235142) (lf 1022407284896333838) (lf 14497235142) (lf 14497235142)) (node (lf 139104127525053) (lf 1153035864554209312) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1220629) (lf 1026933973664432206) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 927843785336537146) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345375905) (lf 124809335210040) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522845) (lf 12617236542) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 1144052852743716988) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 1035940071998275660) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 7305739392490930634764) (lf 893003) (lf 893003)) (lf 3440973)) (node (node (lf 11879653541) (lf 1144034160575987740) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 1026940569324912730) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 1153035863748902932) (lf 974931) (lf 974931)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p32603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15da829c5d50d211f963f28590a0a312e4342860d09594086330861b053a0a7c81084b4903711a401443098cc212bc30d83088d771aec40d504f885217ca826c29705ad412e10f902ca093087c2d650478cc2179c3505045817e107a821c2df065d410641487a4a07f195434b4faf86f63d8a3e0c5dd0d2d1e9e40d881d0ea91b0e329882710561b0c35d88190f4e3eba35fc6bf0f813dde3308f76a07b060427443058cc20a5c182503b8cc21a8281cc66102b63dca81bc3c1077a00a2332c6550cca3fcc81ac6550c7e176434945438a1e150a819c5bf0cdf18ac33750318d861f842c8502f8f061f0c39447ad8d7e1eb2816c297028a40ae3308308a053133c32a90270cca206436187a5104e3e92813c4cf0762177432a85f70bf21a44229849ea04b20743d35023878a40861e18028a03f08647c9501d87760edc014501b8d22114e22987a68683022c1a080fb0051406613a85f0a02f154c2a050158fae20b2809c5190a3600a2808c661052e0c22807c8210f031fcc3c0500d897a172c343500b8b6e10a41d6809707a940262f89007903620743f650059ed21faa801c8290fd540062ea8fff8caa1a4a7fec2750be53fee28a86350b8a14c27fcce791bde05946c84ff7817e3fd610f826c9fe73f744134ff18c36121a3ebc80d0fad1f8e3f185909fdf10942f94fed8b221eac3f987e49fcf16742c98fe69fd7118c24346918caa1a427f4c4250bdd3f9e31a85309fcb1e94414877a9fc7050c1764fe189e205e27efc7a51fbb20a440c46cb8fd21b2a7edc33906f90b4e01b81f703320712164c2c90c1e0b4a7ecc0e50315029e019824b014d3f5e3718fd5902e1c0a7e9c463095d3f4607b80f50c393f3e14883029f9b020c11085ac9f970a3c16b4fc9806a04ec0384fc78332070a135c3b50b59094610a826a815700cc12883e901553f1602281fb00e1044607981109f8703cc09d81109f8308542e783b90b5909ae2f1826a9f7f011c1cd80709f7b3a2c2f68e7e9f77092c1404fb9849a1c3a7dbc70f01523ed62e782548e1f00cc0534007902e1c3a000c00b000e0004029836b0d8a1dc640a87709f631124038466d8d8620643364faf8942128c2fc8fa98afe19b27d1c2fb0c0a129235ec1ab0d793e6632d85c50c6a1a0a7c6c3a500e13e2e3fe880d0e893e2632f8f988d7b0d3c31780970a1a149c3e586bd0e4a1dfc396858f07ad3e163c185910d7e1f9a7c1c5e908453dd60aa815900513d9e231865f1eea12d41e1837c9ecb20a43a04eff90521eea229c6bb10551136226806908a539de05f817a8e873d9425a46b58d6a301c62687430ea61b0c3a088271cee3e2c7da4e778caa05140ad8b39063a3e8c17b85871b0f180434947438d6a301c6268f7916720c743a18c4b1f1231223a1c6b5180e197c3a18c4d099a2edc1df8f67142a3de459c8f8b028a0c740c084db0caa12ec5f28b7f1b0e1ab47804d879f0a1d0436186f902ce05a408480971f051d0e6268a150d6a301c7bc8b391f1605140c0831d065a09cc32a8f8d1896361c77f8f850e861aec41586971cee17440b7826c9f17313418e86b5180e3e2c7d44f95884e13a27c5cf951f163bfc33c8f249f17197c7c54fa98d6a301c26d8c4d0d563e5632f8f2b1f1713347ba8bb69f13195431d86210cd220643618741104e3e8c2c386929b0f28540c08c4d0d6a301c7bc8b39063a0cac26d82151b0e1aac18b8f009b0f361c31b8c4905c22b626c3c215151608842d585a70b46166c32f8a1512ba361c34084bb16fe02b404b8d909ef3197c0ad8fb08d6b28547db86b492bf19847d746b5989a28547dc86c30f761d4c37c8f790d6a2ce24adc215017e09b2396c5c31f151ad6265895b12be060418e84e909ce059c0b4832d06560e3c09880cf03e2014c36486b50e5a1e2c13d80cf099619547d4809709460ec421d4f79989a28547dc86c310323de47ca8c4a9ef3313450a8fb90d861be40c082971ef20c340b38f8915b13e1e28686310b7a3e1a7dcc4cb0f4a19545f2845b09423ede0a281491f6b2ce47d9c6611f630a5c7d7c21f06113eb614882d09f571e9422d834f0d861e4423a4fa9841a1eb435f87490f4e1aec415831d1f4514be28a852e9f4f1bac40186da9f4b19542ee83b10d2217fc24f4fa38caa0bd417c8601028a1a5426584cd180e3e5c5db475d8cb6172c1dc86890c1a12ca360c6c10eb93e8614b861c9f3f3da43dd4f9d8cd6160417a4f9b8cbe118c7ccc3bf09593e5e32f8f749f2b1954334862b17c93e4e330829706053e3632a8f8d0d8620647bf87430d7620ac34a86970bee15f43334f7f85ee17ec7bf4f9190563e3e40e87429f1b19543a0882705ee180434a4f8b812e08da7c4c10917c93dde14b8f769f0f06ac2934f8585f20bdc10682851f072a2c1888ad89f03109c2724f7f85f216043334f7d874215e27bdc6550f4a1e9c36186bb103220ac332857d0d213de63308f77843e0c0a7bac3bf1ee7118c25a4f718b2220ac3f1c81d0fc53dbe31382e10c9d3db632b845b093d3dae3a98f699052209a6c3c65b1b0e2ce410f85ad0cea19dc0ad84b30c360c1a6c3c31d0cb6361c7b3c4630959361e4ae865b0cf219d425d85ad142a2dfc10a8221151602b404b8d869ecb11a423580289ec7145c2f181df0a9d15ce032806b050115c62b8806f0ae5) (ReplayFast.packedGroup 6 0x10762d0841c9b0f1ac435c4829875e3db240ec0411c1d205e329908c902b19646c3480d8cb241b2405c6531f39201628a90be90070ebc7d148018ca63ea23a1c65f0e851ffe0198fb68ff3194c7bf47f38cbe41423f8c0471ecd1fa62678fa48fcf143c863411d807a04723f2c50f21211f7e102907e8fbb00bc80147d38cb241ba3e4c0e11f750be632c82f88a471434291410b805a042a29fc50f0a7d06be01781ae836300bc0d841ad805e06b21a9c03106a50d46018835086ab00c41aa409d8056027204cc02b0131026e015809a813f00ac04f4121807a048208fc03d023d046e01e811a821f00b408740b3807602ca05ac03b016902de01d80b6839f00fc0e741cd807e07321abc03106ad06ce01781b283a300fc0e8410d805a04321b6c04106d90dbe020836e86d701041b5437180820dc234ac6550d29150628785408e47207439146fb903a1bea3bec81d0ef91f0e40e87c88e3b20a438e470990521c22366c8290d991e3641487d28edb1fa43b647118fd21c4236ec7e90db91dde3f4878c8eeb1fa43bb46b390061aca3b5c8030ed51c6640187188dd7200c375475f90061dd239dc75f0e751cae3af872a8dff1d7c37f470b8f861c2a3cbc7c30f2d1e0e3e187828dfb1f0c37e47cb8fe61f923dcc7f30fe10cde4068336832f20340cb47b7901a202a39ac80d0e691e4e40687928f6320343e547518ea21ee23d1c7510fbd1e3e3a887a28ef31d443c747698ea21de2320c7b70c811b3e3db86ce8ecb1edc3ee474f8f6e1d3a397c7b70e5d1c6e3db871a8e271edc3894763902e1da237ac8170de9084e40a82128d6320543584761902a1ec238bc8150e2d190640286408c0f2004303471f8ffe181a38ec7f90c0d16463f38590866f1d8c19b470b8eca0cda384c761066d084e38e82128d9f1c7c10941978e16065a366c709032d014e36780528d8f1b3402946c58d8e014a35cc6c500a5004635c80108d6f1adc00846b38d660042868c34f0b7618bc1eb808d04b6068429350178ba6143c80b47c18caa1f0217ac65905e90bf632c82fc85ef196417b42fb8cb20bea335c6530cd51a6632a86988947195c25144a78cae129a24fc657093d128632b84a0894b195c25245258a1a1492293c50d0a4d1af62e186bca18b011c86250b18a3242c234fc5e70d3d029e07080a69fb7011c7ed4ff78bd23fda806c65b20193dce32f8f729fa7197c7e94fcf8cc23f3a7e3c1f71f8d3f0e01a8fc2822300d408840ab81c602aa867c07f1f710df6023837c8d37197434d46a18cba1a820e1c037038512c632f84b0895f197c25744b58cbe12d2256c65f095912ce32f84b28ebb12ec3ae46858cb61a12056c033015902a601980a8833f146c0cf43438a320d0a08bc035022d044e01a81128a9f145c2a740af806602ba08ac0350229046601a81188a63145429845358a2a14d22a6c5170a99152e28b854a838300dc0e041c9806e07220e2c0370389071e01b81c686bf00e41af435d80720d721b1c03906c50d8601c836086cb00e41b243038cc20c0a183c661060d14ce28a85328a6f145429b46898cb61a22343c65b0d0d1a0e32d86828d03196c34046b18d620042707c0d50706423a6b0cd611b6e058c70750cd8b4e0894111861d219711942338028a19339d477283271d85431e2ec8540a18b0cfc1be50c38b7a06ac11950c1852e0b7285fc51b0b4e071412b50bd875a109c20550b59df60c9c7444b9f973e42d285dd0b7064e42e671e81611af942de6f1815f1c812e7e26684cb173d42d65d484cf17f542ce0a0818aa1630e641cf8342a15f057c0b28d68a13b0d3c727cdf31c9e058c6c9474b8e961d7c84e466d8ca619b2856cf690f8d209e3298826a15718a42dc86678ca6199a854c7370e4f1fcc39350a79d3637ac1548ee4a14b0ec47b64fdd82fa0caa334c6530cd138be6e681631ae935be6e68d7502c638ca413c6671fba209a3c3c7f30f0d359e3a08d6f02c638ba3a0c15f02ca359a336c66d0e81428e3608328a14311f430e509f850a0aaa84ec8332069426e15587cd8f9a1fcc39b50998f9620343925097862a096a7c5cf8b0c0d42567f283cea1271fcc3e650918bb214fa364c8030d92014a847c43d20ef41dc029508d8c5216e428682cf03421494333908b8f96203440f50858f361b9e40a86e6a0ff04fc83f47fb903a1fec3034fd5830a421437546e3902e1b8a08ec0ed02391b4e7ea86d2a113011416e50878c621ff640687fd0c0d1cce40e87328daf205436b508590061c12841c8170da542060a0907f81ca01c283ec6d3102e1ba283dc34508e924a6494892700e141e627a818a8d97014c365879ea0ef1b24401878aa0eb010c138507381ba01c27b5cf6b065141c60a18070a0df083417c4fa99eda18ac7d4506d85f23bfc253429f853e0a7480e469d8cba179c34e4eff8e961d7c3d747a59dfe1e92801c20d041e06b26c3c31d1b0e0bda34bc65709961a5a3f0c5910bde400c3f04fa38cb205247d1506b8ebe1d2a3ecc7f30fb11a5e18e8696904f209c3a086938caa1a4c30082f4a0d33d9440c50678be209cc134506580de0a027fec5b71ff91e164148784a0c718fc2ec8690a0c315cc82fc20505d9417604b834f07ad416e1da83eea0b30e8403846f3902a1bca82bc6cb00a51cfe3db873e8d3f198434f50558a92)) (q (ReplayFast.packedGroup 6 0x3f4416852899ffe4a1e2c382f488df1cd43db87fd055a11bc32752858c9a4a0e3db87eea50309d4119527f85c2427a80cc5b7203149f62c582f30ff549ee3248474a4f30b8414287fb10121932223c189088d49de88a835d067211fa93ad0930f5549ce93783d6a4e3148c1e7926f8f061f3a936c3a106c949ae2ea831d239149a632e91eea4cf1e0c3fa526584ea0ca2931c20d05e949862a882730be1497e2ef86a0a487175431d855b24863ffa82dc44320b543be417882d21261edc292864d034243ba92ed24b105d496e1488fad059604ec0895259837e172412a47c38f861fb28dcd1b91059495e2ad92558a4a494e927864ca4a3156c291524f8f862022884d109101d49362a98522a4971ee42f852499ed21a42923cf9f0d2149168028690a27f172489f5243a00a17ba920c6b5184548fe011801d220548f67e8922ea4770ed42f4920e8dbf1da436f523983b648de2f18268a46b11cc919c0ed021d0fe62c985a107e50fc61fc859907e148c61f683df0b5948be09c8112a45b14f40e7522b8b9214c2135c36106ba171c13552298056033c35c52278b3616ac1fa52258046007c0ae84bb0631488e09f80d920b1027e0b2809ea4430594086521f874e15e290ec1a906a9486e31c85368e5f1da4378442188e60ccc1a8441d883a108213dc6c70e5e09ea90cc4e31ead485e1f38456a42b04fc0c5521380d2062a908c5930b420fd2907c5cf22ad48363a9832aa41717b47b052098e2e0732903c06f00ce1152902c0df2165480e2d99008a40316cc8a051ff8d461a727f8cff105b947f62f181df0a9947ee19785f10f721d628fcc5cd0c6e1a221f4c3dd07d216b28fbc131023947d6024804b0c920b9a47ec8fd099e243a17fc0f900fe0bfc0ae51f381f218728f8c0ed021947be147861ca3db06740e251eb8a5615ea8f4c0f30225479e2958360a3cb0f841ae51e380fe02a28f0c10d23bf1b848eec6e70239476e0d881cf23b31c5c38651d78dce046a36cd0830db14756085872d8e5a046a8e9c29b00511bde38986ee82a303c40a8811b0dd61bda8e8c52906c1473e0a280b102e11a4e7b48f650d2547363aa87531f1e3da434951cb8c320b628e4c6590bfa1f2c3a3882f0d2517f62fe8603238f3ffc8e2cf9105e9020604091c381c602a28e0c3bf096940268048666a37f08040e151bd824e46b407891bba3561b6a82cc03920b1003682b80530dda1da408d800d06d5423e1c784e301a6423a8dcc7b70c992aee31786310c462aea8dbc57d1ffd46d632b8655182d46ce30082f4a36303c408d51af82760aec17651ad80f202d28d5c6eb023546a60f281d0a34f1c4c36351a580ce019417651a3a3462b8c3198bf2a34718943138abca3431d443785103a1961202316c62d2205467e31f9035202a1f928cec61b0901466e3db882ca333063c0d65197848e070a8cad03f1f3e13a27d0c6611f41464e09e8118a3233fcc334518f81be02ba8c6c345091211ea8c5c5e103ba153a396c6e30dd11b3e0d0872c8d6f1b3c35b51898e6a0ab28c3c637061a0a44341859b060d461608482aca3070b7c195518183de415a8bfc6210cd1453e2dd914ea2fb0a1417b517b875e0f5a8bcc10908f11be682086f8a2ef2b2460e81ab14f145d631d8694a2e717341878682a2e3077c16e516f8bfe161424f516d95fe109c578516b83420ac28b4c1a1068a14da8b3c5e106f6152a8b2c1091441458e0d586310a49458622d863b2215457e3158668a2bb18dc341515b842a09b28acc6390c39455e10a85aca2ab06ac155515388b612828a8c5e70d41453e1a78526a29b06fc168514b8a3a0d4a86fc63921bd452622183b5222f178488b51478c7214ba8a2c589093d450e03e8028a28318b4333513f837e14c289ec7b70c9d44ee310862b17d944e6037806b093544de2d58258a26b037c1f951338aa214c2898c06508ad093e12785aca25f06fc2e48536a25b171c1b0512b861a1a22894c28505f5449e2f485aca24b122416f864ea0ef0a4430e443b872207d483b843a9ef718ec3108f7aa2471aec33351218c52199a88fc2191f9d447622d910a9f4b0ee47d2511b896e141a88cc6fd02d1445e1bd841aa21f443c2735115867a0d72889c5df0d353dee7bd849f0afe1614888c6671fe61a42885c62b10023dec24f882b2215443e3de87bb0d763da4333857d0d2144367b4849f221716143485109a126148a2b4c6c70eca15a2883cff30ccd44160ce81c0a207042423c86670f2e208a834c66720d20bda880c34f08ea0f3c87fc7810f2943f625e90d2a1f7153c2a581fd0af5382e2398e0aa1f3171431a8680a1ef188c29150f58c9643ce3c68806a1e3171c1ad852ea1df0b7c16550d58b8a4352876c6bb1011111e2238508a1d7050c24d50e9841215d2873c6230aaa1932872c2090af1438e3db87a8822b04ec08a50e18aaa3d9e2dd8f66a1bf06fc16550dd8b82199a86dc34f1e79200681286bb1001436608d90d78dce1ae286ac6350a5d434e2e58680a18f166434050bf8a46424623a908d8f2e1f3a83fc5bf0ccd41be2e584bb0d0141b67ef8668a0a33f7c3335003877e12e42564fbb8b961a0a7dbc48b09c93ea61d7849e9f4b12dc25641c983fe07227d1c2070ae93e761d8849e9eff1894245864a9edb118c2564f67869e148a707c5e50d35) (ReplayFast.packedGroup 6 0x336265ecccd197a473c6484ccd8c32169c183851519b24b8c6848cb719b614840a48bf49977011c2d384f3072e485c12d8259006e03a497092d29943185c28b851919420df41cc8480994316742d290449927342c2718d0c955f2abc6668cd109ba332a557caaf1a5e137c6994aaf89c6138469f481d8d421ab2402c1430732126a285c59d0b4a169c28a85170a321734188880509b6142c65d92d302862abc33c84f9260e2e548d282ed00b201840f0820503f64b84978881d06fa107c1b0807d07de02a240ecd430b4a167420d8c931a5620746a24c9da0ae1c1c0c2481d99e60e1c64e8ccb0bda207264ec041005a04b465780d11937415c0768c958dda046a40ec3ff005a145c98b8cc319ca04b440e4c938a2e328464e8c95192617b464d931787fe14f45db4aaf8a164b4c0a1831125b220142ce85a50b4e145428b85190c16173434090fd09da464c1b19307172a4694176805900c24b84054807d083e0df45574d2d9992057c65c4aaf994616742d2841b0a2a338c6948d511a5a353469c852107fe2aba986ccd91aa12e560368b94a5cf185c23f52438b62490a66cc5150a2e336265dc5cd0c16201497392d2972b01bc1764aaf955e2e5408489d88a17201430585cd1976142c973c4fd09e21a0296bc4ff09ea1a02285d2e71976201418783110c16173496b8681097235042ce869b02fa4bec2858d50a5af4b9c65d8805061e0c442d286170cf21a8c2568d3d0a2e14542b8817d0a1635128dac1390231142e2858517261a19249899317157646d459d8adb18a23024142814902120c7417b81670dfa1d228dad1b50aa6303c56f8b4118aa116c142831d0c7e1ff496b5317a36a142c28a8517166630e456a8c01188a0a140a4863308b60c7431f8f8b05ed4c4e28a851717da4c0e5ef855317cd4bde095811b25d742142494cbb99764b9e98b8d0699b34bdc9818a0b8aae156c5054cbba62632ec66c8311263a19e498692e725d54c7665192d5261a092c0b28c74a637154c56f4cbba6260c4466c8133263619e4986931d19764c7e0798116a63b05849738c70a61b4c3497b531b8622201426d860b044e43f408c811700ca007407980a9197e31d498cc161019601d404c86d38da606128e5c2d323954c4e9898cd2a62f19e467f53138cf2333a983c5150a2e08242bb806d05d94b6628a851b25b1336697d9306900b4bec4028cd9262a4c1a60ecc1d26254c5628a9315183b15542ab8c1ca62b145428b93139836156c61153119eca1cc2987c01d01514c3617092eea617049c08d53098eda1bb2983cd4525ff19e46a852d38c2e1202402ccd90622145428b85cd25fe4b4c97c88052166062c036806b0aee4c1c33c9304a60f351469e864919fd4c166a88d410c92341a97fccd9260a334c28b85150ae24bfc6a8530599b219e466792fb1a8a4bfe97f81812607145428b9301942a155450652ff8a2a145c2ab855b25fb060450552fb8a2a145c2b852f385f6163c25250bf8b760d3c85f52c99a5211cc6a04d038a2a145c8748fa325a91d963b286c6907b3e3c17a483b907620f40384cd999b219e468185150a2e15c497b8d509a07173418892c919b219e40c08d0319a54b960fe82d4a5a300d49684d03a5a6338630c82d699b3173496483110a2a145c28d85190ae24bcc96992f9100a062c036806b027207141b08cd915b62b549728ade99b3145c28a857119c24bdc66f8c9f0a2a04241548cd917bd33866708ca10552340a97cc05d00be062a979d2f325ee060466752f78a2a145c97aca0f143a154c50b52f38a2e14542b88d44a5e304ec08c52ef8a2a145c4d389a50aa6268a1f1c39d01c60f8c22b52ed90563e3c17b52eb98e2059464f52e784964b9a974c5150a3233ee1cf836099b333642908cfaa5cf333c67f832719e54b962a98d44a5a74b4c09f805d03154b8e28a8517164a2c8c2a98b26a42f038c90b52e1828601c4102820104ad4b7e0ac815520254b7630b92db808e121a96cc20103894b5e4169034a5ab334c683832719e94b4e4029214a5a303cc03f9012a59f145428b806d00d615d2402c06701ca037c40252cd80ce062a965c7af20d60bda964cc2b0a2a307c28b8c250b3a154c2b892c90d3619e46a252c98a2e14542b88c25183e154c3568d50a58f454461952c581d21152961c6350d114b062ea863b1ffd44fe31c913ea0ab0e6c82a46cb8d96124a95fc5c90a5d41560fe9054a57b0ce41b052bb8a5a0d8295cc7030dc6042a95bc19903810c0e070870e853b071416982030a99088e14e822306054ad629b82030a5d4ace2e383590a6d4ac62e7825a822304f408852518c46494289ac0e72269491e245863b2043491c273474382b640843a1502b877212dc258474382b61d0c81550218c3640823a1c5ab044608943a152af81ca42ca89ed13d105949c61a79270a55b04fc176510b88b6133c8855249a492201a955c30d22b94aa6403864ea54f0c8c32752a5a04a3e72951c6671fbe3e723d2c7a51f6d4a8633c8e80a53f43748039018a53b199c876864a8bcb1794350529b90421ee42f75021896a0f14810529988c611fa94bd1071ffd4a561bd847ea52740e40ad85ab20553d5e2ad864a9c173cfc7058f56a52341ac4198ffea51f0ee47b95123a2461f5292ac5bd05c206ac92a528d8aa6174c80c528b852a))) (q (q (ReplayFast.packedGroup 6 0x15e214dd2b90309012e00e801b002a008c6758ced0a5a3a340f181ef1d4e3b0402590cb20aa4dac14d8d3582864d5a14dcced19d614b474681e31d4e0a6c00e8023002a006c0f78ec10096432c30e90550a523ad431a851d01d638640278d350235012e75b852d1d1a07bc760829b1c32014402781e101d6007400d8015004600946758ced0096050c1d390cb0236187437691d10eea3ad4199836f0a7215dc9b5935680973adc75d80eb1c32013c08d86e90ec61b8c841852d1d1a07bc760829b2516012c75a833326f20144027923508e64872025c04b004a33ac67683a106c20d7429483c91fa218746ec80fb1c723af41f58d7726ff058c9b3528b8a5a3a340f78ec11c32013c0128ceb19da0a8494586390586376491a8eb526fb0e841b0537ba3ce3ad29bcd2f11bb134d69bc8eba8a5b33b4675829b08ce18740f082b31c32013c0758fe31d76046c01181e1038a14b475a851d1a6a4de675e86f10f1e1ba43b18051009e4c1c6ec847306ae0f2426384db09254afe0e092bf03894dde0c284df1d7d4dd606f937387d602a29b8c72d24694dbe06f80a8a6db11cc1ae8eb4a6d70a3c8ac536986720e541ae536780ea026a9b2c38306d53f560938fd4a6c7082403851e1824a47829b0c073018602d28efc0ed23be043c15091a521914d7e03e80d701514d767d391aca6b70624038535989fa3b0a9abc20905d94d56079932ea6a7005400d80708033004c00c807085833f4408942b385820acc30e535187060ffc21c534f80ca01a424d435f86760d7a9a6c3eb06b94d2e1d284f308ad045615d81149f870aec7e151ab81da46aa9a4c52b06bd4d1e20280b4a3cf0e848f352b783ee4ada9a2c4010169142e016850aa68700b4098838f0a150db6199853d06d94d0603983cd01394cfe06b870ea67b00cc06f8070881f103c20a85aca67718843335339863a083434951f9862247e299bc33d06c5105e20b84190b59097612e82630b5908e61bf80690ece10841e480a8846308c42c08238a3d70e848f55335805e04ac01e839323014cce09380f11fab3f5408d533189ee19e4354532f827a044a996c1e3031e06c2992c209040214c2002c77520ae00141b54fd7830a3f5c0864f8d81d23e328a5c3a508a215d41e4914aa63700c41c59056a3cb0e748f2531380f202ca983c2c325e11d063a08d569a6b18dc31a81c49a67095412d80e10151027e065809e99f303148de4ce5a60e33e2645c0c519152f6e2ab8bda997b049408e4ca98c320b72600c7b90f552b4e28b8ad326260d3c5c38b818aa62e02569c55b0aaa2dfc1a78be495a3145428b8ad115aa155c569481d997a349c1c48d348a17415c372810c8753142c1d4881d264e339430c85a70a1632a418385190a2a182c699836125f620741d485a5048e0b2c9968ca119f2464c6878cb719b6342468685210c922ccc0a48f7318013396654881d0a164cb465b816118d132a628585a70b9a32a4672825b03fe0962672c5cd0a1632a403580670c161a2469991e3097a126c9694ca9a5ba14542e6860b0a160ea42d386190a364c6c654806501c24cba654c5cd0a160ea498d85190a2a182c3448d3306c24bec40e85a725de01c4091932523c60f9c1238ce525a233e46878c971a1232a468581f5071a00f40698c9aa64b048c2e6850b0752146428a860b1a660d8497d881d0b4e4bbc30c851b04b6071415082cd01e604f4809808519f2343c6848c691a1a32141c981f50062032c324803b0e794bbe01b803304b534ce97d881d07521734305850b0d12169c30c85150a36016c034806d00de0dfc992931b1a664bbc997c25b038a47a416652ef848e4b4430c860b059634fe6878cf9260e4bba699d31b044e343c67c81f502664cbc12391e325a2336c1f583e71a7e4c1c6848d0b19521484069803d1a654cbe8f48d2ea637169c30c85150a36182c12c825525a24c6a992c81d0752142c67c93250a1620749968ca100da0ea43058619196e0584634824705960462996c50b25f63362995c0cb265301d404c532799f24c961938ceaa64704f424d532182260b32909c06d24254c7606a80c719154c6e16681c4903b1734305850b0d062074344531781ca04e40c5481d998e167427b881c95b74c6c56d5307992e0aa466d473da0ae1cf417352e389ee04e406f818aa34f01ac0dd811887534bec1d4515b87ce02a2699d1a703653396018802f19b932f61c8838d1a3d328664b815f196d0ea62e6860b0a161a0c2d3868919420ea2637c0cb01a631ba650c13f09ee062c07280df04b10ea62e6860b0a161a242d386190a2a146465083a904aa096c1028d330276456c67284bd0976044c07982dd04be331c65e8ccd1a1d33962e6850b0b4e0ea412d8ca104aa0814699813b01c233928e7c01d0225456e1f583629a67186430582d105da050c97343a999421734305850b0d061a242ce85a525b20afc1d484f31a660f9c071844d015201f42114d3f805a00c464c43a9a5b20afc28583a9048e34ce6638d2f19b333646874d2f98d2059464b43a98b9a182c28586830b3a20742e685a70a160964650860b0d061a2428a8519097a13bc1b18d2b07524b64100803705d601c406b859d22b534ae00c8055015132ee15f92d899431734285860b0d121a0c65d8ca099cb4c3c0894cd18d5a16743504ccd8302) (ReplayFast.packedGroup 6 0xe442108ec08a5300ac0698127010110866758ced07121b4a206c00101ee03d400d802519d633b409c840d1d7210849a9933d1aee14a41c883891d821b4e75a91d10c3914a60608e19005600f402580eb0a523aec09590d88a533af42789322884301a40008139031610849ac8eba88430dfc2068eb900023864095803d009603ac08d86e7245235dc75e92e31d851036000813901ce41e475e42418da6026a0e2c3c9087104769b98ebc809f124c8ee879a8003000401dc01d003600540119102800307140278ec11bb200b402580eb0002398c01d8eb901a60e440408e188157012c0758081807a436201dc0811d6e0e6402780250076104c8fe837c807737640008e6301023adc1cc81c5009e3b0400d80151b5a02ac0388e631b5a031401d8dd902e6050c7578e1901f203ec012801d06ae0e64016804b01d633ac676930b0c3a1ba437686e320ae042c1c682a91d6a4aec74640ab9c320194062801d06ae0e64075840d2615020670c801d1bb2000473180811d720d5c1d181c5009e3b0402580eb003600540118ceb19da108406080cb018a01c46bb811b1b5a050c37786e91d5e1c6c371810b05420aa474680ab03820904207852904ca0472294c3a307d21142210cdd9009e3b041c38041038a48821abc1651aee3af40e7c0e322b50476753853d03a1020670c804f1d820e1c6ec80011cc6034c95640019d7e073c75b8e19009e3b040408eb9072205040e28dd907fe00041cf8eb506660dac3b486f1023900061ff803d0096006c00a933d00e235dc06080d9245200046d686d72689073e70c803d009e3b040408eb9072205040e2804b003600541cc933d00e235dc06080d9245236b436b8073268e3afa0e2c5291bb102061d1914a809f376400d8081009e04b40988e630ece3aea027c081009e07147468dd9003600540e78ebb074e1d9c731835700e20304206811d1c3110363738701030a136c24d43578286386475782a901d647520e7c081009e376402580eb004a1cb408686e10dca1c5c3b6840d0792456475a838b08420d5c1a88eb70a3a003c1cd90550aee3a9c29c81ce881b3764027840d01020094396930f009603ac06080e326863ae2396c4731d6a3af41d0934c810337640408529824a3862040cdd9009e35dc0408e1901d61cb40864081881a013c6ec802d009600946758ced01023aec09884731d6a3af41d0836106ba14a41e483e11d72033c1c786c52106026c03a8e39238703ec8f9440d807a3862040c04f038a3a346ec8e19024a03ac396810b05420aa469a8eae809f07146ec840d020a02048e18d771d7a386402791df1d764db627893098282126a8efc04f007a00b4025802508e64db475a83e11d72033c1c790570dda47da8e1c01d0036037c05487671d7611cc75a915987d63af23b3c3a724390206082802d009603ac00e80251cc6057c0b28e391aee3af48ef8e19007a013c9a68eb501023ae41c490570dda4c2a040c0e307ce02043ff440d838a3a346ec801d0ece38642068e6302be059471c8d771d7a456475d91df255a0e3c1c58eb91d6a0f848e152ad824a00f4910c02d00964dc28efc0c101a6478c1f38eb8a2b3049407591592696050c3748eaf0dc60aa40875159824a4d4c24d84ef23bd10366ec87671c3207147468ebd22b24d4c910840d1d7548860738eb90182049401e802d009603ac1c790570dca043c15082a9255a3aba8accdd9038a38640928e8d01d604fc75782a90e5a043a3b3ce19009f0e9c75d813107363adc1bf80eb23ae013a0e2c1c51c311036278849a847311cc75d8ebd09da126a0e2cdd90096009409282391d6e0e6c8f38eb5038a0e2475c934b0dde1c6c2068dad08260df429c854903a23a9a206c12507163aec07583891d720e6c8a58e6326124d2c37686dd0dd2013400e802319d633b49108d7701561d9c1fd840d082246b42d68e39048203ec07c81c122b2070a3b3c0151f7e0e6c3b3522180e64882984c3891d72049406e80e31b5a35dc03992210dd24c2a910c165009a420c371809b069648828a5c14101ce4d4a0e2c2391d6e3764092803d005a012c0e2914b26114dc635c86e726954c26092803d005a012c00a8fbf26961bb49849056a69703ac08d53098282398c1cd80d3018a3ae46d684130ecf126422a41c5a3ce3ad46ec8ebb038a4c2428e8473024a03ac9a5876706ad4d2e00e83c9015235dc1e68ebd1d724d2c7615309824a00f4016804b229703ac06090d8838b479c75a8dd9024a03ac01181c505424dc23b3d1d70ecd1cb6075872c847308e41c091e71d6908e66ec8125005a08e475d91e722963ad2945c3e71d79452e19983a7007a012c075801b002a046c94586e90dda14e43b1877520ae0dac06083fb00e2050473180d322963ae295cc72f06dd479e01291e68473008c012937b23ee1ba4371812506aa48d428e82a10389013e092803d009600741d283a11d723ad491482391aed012e70c804b1d5e07d476092b907363adc1d08eb506660e9475c8051009e03ac08d86ed0eea0dac1ff8ebea573012c75781f51d82078495c857886ab11cc19991f726120d5295cc02500963abc0f68e8d03ea3b048f38eb503ce3a9c2a48eb7066614e495c537982be4cca95cce1900a2013c075928b86de1da4378811aa43b050499e4547848248c4054452d8a8e)) (q (ReplayFast.packedGroup 6 0x156c8dcd1b925814d16311862917e14d0e104857aa4bb17542d892c10ab649729a0c1ab24c64c448f9533f83560834940532b8bc647f40ef855120cd479640c858723c94c3e2318480a60f118c7d247f38d0e16643f95285a50a17c2971c01f042e34ca93ed19b2581498e142926297b7156c5ed51ab824a46aa001c03d00053dc632a8f709faf04b47eb52558c624952847c135211d433633090cc9fab0e3c7ea47678b661d9a1aac38506a9103631d840ca47f017c91f458d8b1a49f290fc209243d17f62c185fc8ec712ec3b146d381921b4a91ac51526d514b60fe852ca45b04ac08d522381924d028f5c2092445439e09592348e1307a491645138c7a439a288c5110e11065e28981968d9b144c366470b8a221c2a19bc511066d469e07091a68a930e6c2a44711861a1c42101c20323d54b361d09348a5870e7c9a6519983c64662928c5b124a14af60b0932aa32f07fc8cb47e78c7e1f9a3f2c63f0fc91f2610287c8a57701f499f52ad827247a2948c395257944be31c912e9fb70e547ed4fc7806e3f1a945c5e9017e09c27b8c50f1ee240d270cc2951c3149fe1878f92a49b1d24910c7ad094947ce313927ea3e31a2c35651e59eca0bd28f0c14909454576188915ca3bf0c3c80f51dd899e128a8e8c31d02924a4417c51c79dfe0bea2bec57d0b02471a8dec3a7093541c61029070a34f07fc1238280a2b70e948acc2070af5001609d800480970d740258360a2970e3c06a86b8a28f038c057400d8b961a22002d3070581000e006800500063252896c1c1228e070a888c06f00d20a020d7c1e90a42063c0d750d98802032436a86d10ebe1b5c05ac36b0017002c05a45498a920df283cc405016d41de2cc841e9fab137420284389f1b038420c4ebf8b4616ac2114ebb81ce062a75bc0e307ce478a75ac0e721653abe1038f8c9d4f022c04485ac9d1b0f249b44e19852600a26d6c5bf075e0f3a676c66120ed1e7e1498295206d1db61d683ce8ecf09d486e90070be509be1cb837c84d709ac1ae426784de168c13347658a1e174c81847638772172c256872d8c1a1a22389c5c525851c467e786370e0f166c344426ba44e09aa1b6c36d07dd15be0db819e8ad744b41fa45478b624932294c60f05ad108606f841980fe1c3a206c62122210db62e7870f07e10d5e07691e085870e2419983ff06d508e609291f08363415c3cf8494823b0d749b4833b083500060008e1880f31d942b5400f80e601e2000c00f023a398c00084ff1d85000600080f580d64b3203cc0c30135003e75c800f024a37640948eaf023a398c03c80eb024101e600082091d82080474681fb1d4e01bc01286ef0e2601e475a8521265a0a848da4079a36a0d741b082c30097171c298400f807a0004033804b01d6007401281b11bb203d407b8421001e046c37686e720ae48a40178d770e1e469c746400f804a06c46ec80f501ee10840008067009603ac00e80cf019235dc6d6870f26be089c1e4811b0dde1ba4389876300f23a9c0fb81fd1d1a3b0475e93731d6a14841a9800f035d01e60758ced019236b40678d7719d606c46ec811b0dda1dd437787130e360004033801d0e1e089c035804b00f20fec75e93731d6a08e475b84190a8e3a348cc82a1023108e6199936480f30004033801d0e1e01bc0258025042a07443ff853904060df403c41b1823a398c000806f009603ac01281b10472046c75f86ef0dda1c6c39f8775081a3a9c0e881cd0a72003c1be8eb707fe4d9211cc1b1007a4d2c376802d0096006c82b8eb5000201bc012839107063b0475b837d0ade4df20d8c02d007a0004025802506ae1c4411c801b20ae3ad41c88ec103fa080c1048ea71d1a3abc0c782a9036214749be4239819236b40678d77009a0d5c3888775023a398c000806701d6007408d86ef0e7e3af49b98eb50472103475342398002019c00e870f044e0fec6758ced04723a3410185471d8210641b68eb684730004033804b003a063c29481af1d5e148411c452985524664113870e881b000403781fb03ee07f47578e8d1d820aa48fa8ebb26da3af21abc6ed269508e61048ec0823b00f402580eb004a049c2068e3901f603e40798dd9005a047475c80d30842436208ec40d1c7203cc6ec812701d600741ab930b0dd21b8c086811d000201ac0378238881b0514055411d823a3ad2055c17d02e901e675b853d1d81006e018838920ad00062068e63000203cc71c80ab1d7214a475d801b01c635dc0b087071b5a38640758ebf00f2031409391bd02a213247ea4529881a398c3838dad018a3864093803d009603ac08d86ed263614a475a470781563ae406e87071aee4a2c9af4707800202ac75c801b1d7638642068e63024e03cc71c80cb02c21c1c9bb401b8036005409e83a300e11c1e2948eb50062000470c840d1cc6049c01e804b0e0a1c1c364931b06fe3aec09e93528a5302ac75c811d804a479475e40ab881a398c0008e1901ee03d402580eb003a009421085291aee02ac0188eb50e5a035c08e472d8002103473180d31c32049c0798e3901d636b43968eb723761b4a396c0ab00623ad4012839506ba02ac0188eb501d6012c0008e19081a398c01280f501ee108429491591aed02ae012800101ea03dc210840d1cc6034c70c812701551b961cc80708da701e49a2442186fe) (q (ReplayFast.packedGroup 6 0xb7c16680ff28351d3e57b8a451386025c14782750e9e506e3da86f8a7bf37649e48d568df34f8c37c816a8e9f025c07f82d1034208c4390872720821d649f1815f065d06fe75e93c91b1105b68a886a70c4a072426d85cd037e2a8c170816d0ce619e44e181090e9e2c849838af7283611a4a108eb11bbe092c8da931f27bd50864e18af7154604245ca92f106ba376c6f98245069e14dc59b53198b62156c2f7474f9546270c08482e128421d3c0a293191d62377c12591b527bd4c6646c88d526322cdc2ad941e8e9f50549788ddb20be048c6de8ded023e0c7c3a786eea843116c32b8aa305c218941398215246e2cfc28785570c7a4e7432681cb10121fec14182dca83f2e5497893431c0d4c661138b9525e24c946ed82ed04961f7c0918d5b2632372aa0ec625069e49448468478a83716d41398215246e2cfc2e985570c7a4e7432681cb101e4a2c3dc8b05263710a42f7416da2a21a9c2e681c902da2c8425c87130d122cdc3069003160a428c7d28af6a147175c2ad85b1069e10a43e1d25105631f0c2f7416d839245440df8aa305c21a9c2e684db13860424a0c867109ee05b425e8af682db2a8c4e1816d05621ed60a281748563116c17093c127c62cdc3d7916b214505b61d785b50212116c17088d70c4a09cc13b8279042a096412a808d03420ac439b87310e721e0482086fd0f2e0f5c1ea882902da11dc214817f26361ed426c54199dbe4bc46f341bfa2a21a9c2e6865b039218dc8fc8311001a12e427b8af716420ebc0df93fb166e4fcc9e085d7028a4e2c58241bf95ee16d43128273042a09640df8255011a2cdc0d0855b069e49cc29251c7a38e4f8a7f7c3ab0b0a3fbc1fa53ed868a11e271fceb108b6052471f8f8d23d236046ef8165065e39ac3aa84ff204a4fb41fa54179386291457b80971b024f2475854159c7e4c7c6ef53f781ee12ba0dfc1bf27ee0084699541382c611e2833c5d30ab616c4289939d101e072c3dc9066a823072ca07c2df05a95036287863d272d206e8158fa502b2055440d534b85264d2aa05c7e30fda17c2a04c20b0f950bf632c87a90f5e1ff4835858b05f911be312846ea80f11cc3285405873e0d72a01c1310361500622d93ff876212929a5c21726950cee28a85c9225e0cec9fb53fd84ea0cb21e5c3cb0be54fd690d93f50a614fee897913f246a0cf49fa53f988920d829fbd12f227e4fd61d0835ca29b18e48a653f3869e4f4a9f8c7ef0f6e19429f7c6f902d14fb61d584a4a7d7025c2e18234a7d3379c6c481651ce1447e185911ea09f175c82753e78aae17c29f2cddb1c76058c6bd53cf8c5e0d3c9e793e388b64f5a9f0c1091bcd4f7e71f8e6b02c236029eed0930f02434292bc5b124ad4f6e0349342a7b330145be93d7875e12929eacfcd0151096e699807f04b54f4e2d8855b24a24f463e185f0a79f49d429353cd876a41129e5c29112bd0cee19d85aca793038405753c78b2616841f753c586760d8a9e1ca8915262a5c5398a53278318bc2d8855b08b60d3c1d7852324ea12929dfcb950af51c1e3838306a77b014c3bc8438a77714c429a83950672171c1ae53b9935a0b8451253b7971e0b8455553b595860b8460b53b39cce376c0af8e3a80f30e4403c53b19bbe38fc0b18d80839307247bb53af8ab64ea29cfc04706f200a267eccfd100d07268a881c90d4d4e260ec90caa4ab16c42a9928d0f86458a0e4d39f061e0c3433c86a324aa2b8c62a8a97188a289413a81ab02124e242b981190392374a9c4cddb1d1e045c01181c6a4ab1a8c186830f0cf2413416f92f120c20a5c8d1821f246e4e2431e9255273a4eb60e582dca46f077c91b53ab840e0a0292acae115263104626855524a934061e6816513a133f66808cfd0e394ea62ab8c3ca74f4944509408b811601fc1fa4ef19de2377c2398ee8a73f4e449cf8f76a74b116c25253a3808605e29d0d3690a5e0e6c7f3539f843e14b29ccc0e905010c260ad83090b5612c28b2d16515c14e266268a1b151e2b7408482751bb514b68088297061e0c342e286350cc2422429682dd03ba4e6283ac04520e94ad61ae8fe7a56a15e4297452d8b8a18d49c48039273e145430e83410b5a4e8416a92b70a5a3f9a9d0c6350b8a4e7c99281c11fce14b416e539fa71201bc1d081c10a614e7631e85d30aae1504879864ca73716dc11a5399852e4b9495b82dca72f195c22d87faa1c7438c25253958a623df429b5393972a4392972c5310a6e0e847be90e525c94e468a886a6a71f4a0c325538d80d607ec08982cea2d7042431987a90f5e1e4c39a86ff08f2059c1a2832322d614da9c5c0bf02ed4e2629b92b5038141162f4904499db0a444af815702a6404c86082d703b20af48658ceca70f01fc0565385a0324c8681887ea801b12f4006525b8ab616c484987270f72494411a83cd0be93eb6148925b01e63eb48df82cca4b70a4492d81c300d608049905383873615ea9c0c28f036a067a9bdc1df23fa0b542a882df0c994dde10f8fce833f08740ec819ea0d342ac40c8f651ed218a42dc906905f218042c38ffea6e316e43148524a6d7058419650238c360a5481184b4a36f1aec7b491b70ccd4d9625784b108d64d661e28028a69b07740cf446988d20f0c256534b836a067a9a4c37b222e121c8c58467206d3ec62258fb0a68f) (ReplayFast.packedGroup 6 0x29cc22d81491e42080c7934f21859e3c1c07f87990dfe059a448d151132a416c90d816d14ba0b1453983b108b6052425287a90f5e1edc37f906b1e4122364ca888f11260a3c77b888d068a14ac0cf82cf01fe22445518a729123189422d814908f21e443cb8f65102238a4326488d932a416c90d816d14ba0b1453983b11f46116c0a490e2869b1a9c2e584bd079209d43a78e61111a224413c8277051e136c54485b11e620b94193834d068a4a449288f630f8e1ec454785710f1a1fbc2e9863d0a7e17bc1c186c91eb61e2c9a8434d8b6214344ca888d1122196482d816d14ba29cc2eb83b108b6052425287ab0f5e424c3dc87cb0dfe49442f7820f042205a40b38349069a48a408086b09e63398477b85711deb077c16c4539932a223c449827305420b7c17482eb05723ec473d8e8106b6147428a93070a6215e4539853903be05240458e351c6e06cc8ec91a88117022c0d34e81868a2a2494892511ec6424c547880f0a2539ee1f783f10b56168495d826c89af454413a80910e9e3984139828f0d4e18dc3128a5309ae12e433c899514e605249f187a90f5e1edc37f906b1c52193416f8327059a03fc0b34e618aa2155c8fe8a8e9c53180431e82fb151e082c91b44d784ea4544048874f14a6223444886a70c6e196c6f48677132a38a419e92b3093a11a49fa82c509ae4da41018f63151e155c77b83211e4d135e13c827709ae0b941938e7b06961b1c38d8e6109fa13fc8c78e8108e6356c778c3cd1bf93a067a383cd1b3d39862978dcb08e63a041d38fe70a72077c0e88e609cf7136c73d84fd09fe3cd479c8f31229610a43b084d089af136c7748ddf1de20d2c08284f90d923bd477687b30852135a959c275132a294c147862514e6116c0a493e30f521ebc3c987b70dfe41ac78382c51e420d149b4847522b712242424f218c4a14bc2a88fa306420c9c17b81670c02192c2398f209f471894774865108e6377a783d21b059e0d1407f84789c53294c54490a314ba3e6c5398149278537a652987131512428c52e8f9b11af29cc9e1814913291d3e139828f0d4e18dc32d85cd075247e418884bd097213dc9fd874f0342235c0dd82cd01fe3abc6f4855b1c520c9c7394de99bd247f419393af1ce53abe2bd806d058138a62d886250ab61494849880f24ae144c2ff941d05b2077c5c248d784e6173418891f9097a12e432d93fb0e9e06841d482df057e37a446b9337056537a61398625142630145be821502920ebc2da825927c602343d587a90df21e043db83d507ae17b4a0348d785be18942d8855b0a4a424c407865111ae15c4582d34307363d8a46cc14927c5235e6f484731e0d1d3e10a8254883717a420d416d87720fdc1f780e3083240aa048c1c902da1d3c0488312863f14dc29791a71d5e0fc2135c601055908c62988537040e4da47b18f7c81234544353874f0cf219dc33981c902da0c7c0489307164102460e491510d4e05b43a786730cee19e418f8a4504ea16dc32d8625093a116c048851511ae08c404688d901fe0b14959921b0a620d141ad855108f21e543dc85f50be210942e885d704d62c1246cc08d13860a3c46c88d5059e06f47148573050203947d883f1040647f459f85571c0e399e0b28e849c5302346ed81651cce13fc1f88189030e0d6c0384231851e29142db86250462486c29882cf068a154407f84790f2a1c9c3dc9417273508c652285b711b223540d081b9037a08c4392872b0f261fdc7d1923508ce40747148573234e3ec41fa4e299c523ac27d1c5510a5617c482d93de9c5318942978ed5068a49ea46bc51513860a3c46c88d505d20bac15c82bb1f62486c298835b20b2439491a80a1011a0fd491383bb269a432a050c0a10f921f7c0cf8d5b07ea35cc1a090ae814335ec99e80a12766069e8e1815c8123127435389c3051e19e433b8673148a09d432d8b370ab650840d081a71f460b3ca11857323d2044c012801d01d6029ca128091284e0b9446b915b26fa0fc246bc55b11ae396c71491fd02c22cfc08d8e850ba61bb427f93d300363d2aa13ccff0581509663882c0a84733cc76a82c100da4f6e035857aa75736047588ef701c24eaa7d1ca4504ea0ba415d8fa31bb6381c9ed8280a84316dc29287d10f621cac3f78233282f161c2f84fa393860a3c52282750b6e236446a82df05d20bac7d88fa3011a05941fa91fb076a4f7e2eb8b049f470b7c13a85b71f464f7c0af832f23f61d642c3872704693e8e045815d282e1f2414091711b4a01a47d1541799e6470a9efce3b0f9235a218fc9c3148a09d42db865b15ee025c18f8b2124e62cdc9ef846927e94f7e5228097034208c4394878320163e6c5825273a7e61614939431f9386291457b8097051e09d42db88d7075e49cc59b833d282e0b8c18f874d058a4fd40108025015a044c2b98d7a8e9b376c9e48d5a863f0ebc04b82750b6e03fc08282cf034208c439087290e4e41043c1875927c60f5c1ea815f086e006c196874d063d0cf615c93f524360cf491a5273869e49cc9284aa3a05611a47ba474fa2a207240b68a4504ea1a9c312874f15460b84a0d8b370c6a003457b89c30212025c9ef8119022e15cc000541b8b6e06ac2ad92570a4a180484d474fa2a207240b68a4504ea1a9c31b828f001a2bdc4e18097037e12e427b8b210e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc3b640878c4a021c55593b713a22dac142810908b60bf60a482ad0227223439840878d4e18d410a83a90b9a09cc32d86250e82044c14582e1050a042415687310e76410440988d90c9a18f40438c0c851716d413c827704e6189445488ad1586116c0a483af11b21eac3d487af0fb21ee43db86ff20d60f1c326864b05ca0c84193848d05fa0be40b380530d720a2c1468587042211cc3b487170d6217bc0e68337085215041b843c78c7a48dc56e41138d4e18d410a83a90b9a196c31289ad277227fc142845b0e9e044c31e8a1b010f178c7b181df06f209442d6837b010e0f1a3a7c9ad172a4c941768101027e06848f9873120821ed49f147418aa2155c3a6853123fa068456e8c0d23e623642e8d0410e610d3610a91510d4e0ea42e680010122196c29c834d08d20c7c1b1843715564edc4e8808b021219cca0f8ddf1dee04640358eae886f14e431285b5068e10dc56b8bb505c20a1408485d708520ab42f787b90e6d10de29c834f21463cec559857105c22c14774434d8a720d3455593b713a211f45b5434d8a720d3421b820315ae3014170847d82120524a0f9414886f18943e387d120821cec46c8ac3276a0afa1a6ca13214627842f4895a868f284c85189e0863f17a41df85ac857f0a148c24203869e4942089ccfd0c99040629885371cde4392045c2e11a663b7a000c09122a21a9c31281c90c6e0a3c1a685d1011612f425c84f709e619d433c8101040616dc739834705ae083416f82eb00024f2411881a1057e08cc39287210e4e1edc7b287590c9a0cbc30082fb028a05843a040018002398c089831f1bb10d1e14789ff05ae27441d7820d0b6e0a3c32c82eb068e08c40d082330e421d941add17114350d1e437886b0b6e00046748eb902264e1421482d10ba627840dc8a1b206e445a18fc00102be059471c8d7700fe0572101c62514a6265453985b511b205243d587a90f5e1ee43db906b1cc217c42c385d305f62a3c0b6c60126f5040614788d709ae0b5c29c828f05be0bac5828571086e05244488e47034247a4168408ba2a202441a686a70c6e196c0e481010b9600341a3808b08fa3f2c050c515051e0ba417582b90576067c90d853100720d6c7be8f63246a011c7df93071f62028404683f50776432a045d15101220d3408083470d4e172c31b800d0ba2196c0e48893111e39844ca87f7011615cc18f816d058a06f48d382030502362c703416d8a2a0a3c16082ce811707248a886a70cb6024431b834d0ba204042e5800d068e1fdc4ca8e610a2a3b543a782c50406376c0b68ec714e611cc0a48ecf1c7613e4045474f9d620b94171851d0e9d1fde4ca888f1126145414782e905d60ae415d93071f62486c2988a7306b641640a492350116028471d8dc302ca1f7c71843478d4e18dc00685d10fee3f2c29c82e905762c141a385711daa381c3e482811b1736940728e668fef1a9c2e58637001a174414787f705ad34061b083f08fef223c44982df05d20bac7408fb11cf61f241f8474f85423a3c0d9870d1c361b9c08f447d88fa3f2a3a6c5510aae1c8e8fe8a1a88fb21bc43582df05d20bac15c8fb1243614c42a88f7d1ec648d423e85d706f6278223ec5b723f605f423e8502886f30143a78c0c868f284c16f8b050e9e286a0a3c145205504068a88091069a174414786a70c6e196c3128d8b0cee340419e8e290b6e08347398e8502020d1c0a39018868f1fbc3f687930e4608cc0d08f0727ea116c2348b6a828f174c2eb8b851f5e2d5a080c20d0b6e0a3c312809727d64eac39287210e521cac17182e50f6e3d943c187f7203217d42c285d3086e10cc1eb834500620d1c90d81a1058a1d3408084730c96180417d814705aa072c0ef86cd12d2361a742c5b7051e189474290190ba63bd450d4e858fde1fb43c987230466068478393f508b611a44ff4e73841a16dc2a885570a6214bc8fe81a1068a4da450d8b850466025c394878320160f5c1ec8bbd0756106e212841a9c530cf41478a531cc226542da8e29046206f414080691ce617c43f6902511b229cc2348ef5256939ce14785d31dea2a3a714c9951cc2294c3128ed51c4235ec73987ef0fda1edc8128f8f11b229cc23493f5058a14ac6ed8ec702c611cc714864a9ce7294c2da85f10bea174c1e68a8f1d8e39be9b48f629c4302bc8c780ad00ca007403f8113276534066c585391f960ba415d8b050ae23b5470387c90502369403480e901ca0d947a58e851a023cea6c5c28f0c6e1c4c6c582cb0a723af40ff8f19050201a42bd4de58ab650826c5c7130a7234ce58285711e312c1658291fc8e9f4a3494185128ba30a3c35386370cb617341d491f9062213bc25e84b909ee13cc9fd85d1059a0b2c0dd8eaf09ae14e47608f0f1ce63c547108ee3234e05fc246803d023e0b8c6c586e7245117469fd828f05be0bac10a84d70a721d3c0d082bf11222dac60285b527e649cc1a785d10b5a4f1473781651bc92246312845b029222445be93d90b6a1eac3d487af0f721edc83585f10c9a161c30082fa912316c429292570f8e1804446d0411eca4bca3a7c2d1239e34ca29cc55123fa4eba26bc9d1142627fc85193c113c205149c5434da2a21a9c31b80910cb60724139827504ee1d3c73084d7097a172c0068539069a2234190832711224c1c4ca828f0c4a) (ReplayFast.packedGroup 6 0x13bc987427fa4de45ea13ec76109b108d67108d7a815707248a88001168a18940558ae105c20a1411a865b12ee25d45c58a2102120ab4a0c87310ce60c4c82083a911b2304c23484631fa618748e184ad05324d62128c5c30c4a06ac1a791f30f9a149a11ac1c922a200040558ae105c20c545138109283108c628785db0f9504062448480815707248a88001168a4e4432d863723f228845c58a93012e170c14780ab18821714389833d0202304c23192348203025c106814911b21be43d580ff0e4e1b3c16740ab8c4a0d3c04385230f8e1f3c820878311b20f5c60983ad1f362f0a04ec14911b2024677f82f88117118c30e40878aa215548fe8c4c800318948a886a70122000404384bd0ce212e427b84f30cea19e4045809d05c20a1408080ab021208c415685810b0e492c39b40ab93a202ac19b85ab208908c6142862502120ab43988f6508f902ae4e884d7066e4a2c05f841d03be4e8204ecaab135a0274561408b8cb21894139827501160b8414280ab042a08c412c8255176a162c2c7935f0342116c8f9873120821c74252863d0292286c0ef825081570a145298995015629ca118c285042a096412a935f034247cc3988f6505f605140bb410186961ce2055c8d9021246243d4408b84ea2aac44989ad1462085414540878002024432c91510d4e18940e48087020208d4170828504620f1c04585810b0e162c2c782f10be21fbc3f6873508de409415685ff094a042498389fe8117024404381c922a21a9c0008101046a08c417e8091010e07248a886a70002040411a82e1050a08c42e5865b0c4a0ea491d9307011618d43898539028a09f408482ad0e6a1d5c055832e84fb0b8410a886f086e091413e827f0a6e14c482c818702e914e6142862505f61d143a487350f6e1eb4156864d021217fc4f093ff13fd022e10a86a707520b8414286590cb614e417d85d1086e022c13e86730bea0424a0f8ef71d5e377a2fac5b10a1a27844ff85d70762502a2e8ca130292301229cc6250e8e1d1484987350f6e0ab4328810908e64e9a118c2e10b96196c29c85150c6a08c4983923b0ba2256a11ac893135a1ccc11a85810b0e08342f88a310fda40943a84235935a224c39985cb0e9a1d441898a31001a08d43a38759101e17d416f85288ea3196c1d4923b15664c1ca008ac28e9b1ea43d787b720d61b0417d85f505061d0616f82d68e6705140a4902b15850f1e19483c70eaa160441e42318aa2398429885b7034208c22fac625065e19340be860108fb1ed417d42358b6e1c9c3dc8235203217d404685d7084a0fd41da8ab28463083411990a923e505b69c79018820300048a886a7039205b408083130e2614e40454101a2a20244000808702da0a141708625020208c44e8873902120ab439d88130ca20d1e244930e84631a9c32d85cd042a0ea418f82e1066e0424a0c867308fa08c41a3447d8aa214e48fe834da7423faa080d1510d4e0244000808702da1734170834d13a21ce45b5810902925064a0a8673172a4bc4a0f8101048a376a1a6d1510d4e0244000808702da173410a82e106960d3431a8713046310dc1228230886f3b54758923727250d368a886a7012200040b685cd0696196c1d4821505c20d3413e83470bd216b49e28437069e284c23e8c04886f3cec9df8ee8868f0b841a38437021249b4a0f8ef6878f0ca43ac87550f723e3c94385f0869714e431a874082db021c000809122a2072455589ad02da28c41898097037d05b604e8ac30b6a224c45688a90d4e196c26d85cd0752085418f8ab30bae428c21483ad0be22b5c3f787ed0c6a1c4c3db877d0eda0f541a2834b012614dc12287f705c60b940298ed30ea2135204ec5b51126189446c81490f561ea43d787b90f6e41ac2f885870ba60bec56e828302d9021e000809122a21a9c0e48275010e02745188e6105fb0c4c389808a813b09cc32d86250752085491d809d05c20a149838bb508b6174439988090c9a18f41e3810905f90f1e10a83c68e670a1417086250e66461446b45d188b60a1431285510aae1d348fe8bbd021205241d882ad0ba212925dac2e10c4a27fc08482ad0e76204c4ad864d0c7a48dc606495b8aa2155c8fe8c0c91af0a1410a84d1078f48dc50d409d879209e413b827504e6189445488ad135a4c1c561845b02922acc1d884a50f521ebc3db86ff20d60f1c449864d0c960b941908327091a0be40b486c50422420c04e48938aa2155c8fe8adc911b40947c7874f894a163c17c46fb829240947c786fb094a05a42c7832505f11346312940c810f09d4000809122a21a9c0e48087062637a2043d1510122000413986a70cb618942e683a9042a0d3431a8087063e134455593b713a20a1408482ad0e76204c39c864d0c7a48dc5c247398aa2155c8fe8b8489a309e413b86250b6a0cdc3a7888d05c20a1408482ad0e6e1ce439d87b90f2e204c328864d091a123c2ff847900621344448c5d72635134624e84db121a014c7e98751263e1344702488d8b6a09cc55985d7085217bc3f787ed0f6e1df437d876d0fee0c9c4468167028a3f4a446c62508e60f1c32547f78c4a0f1c326474f8b6a15442ab85ed0a6214bc8fe81a1068a2b745de91f30eda1e0c39c43378b6a18944d693b90e9a278414285d7085217bc3f787ed0e6a1edc3be82ad0ca2)) (q (ReplayFast.packedGroup 6 0x41b48524539907a1fea15fc5390b5909ae31282e1021211dc3cc87970e76204413541138292116c312828502260afa737c0ed024a4752735c5e51309399e165800505a1398e8a6800521bd069e75381a69cc30c349bb4e47a73a2c9253cc2df1f9509ae135864e866f2dbc5fb8a79164e280c0a488d90f561ebc39386ff20d60cda71fd34f216538e6541855515151e9621784c90f4a1942714c2e1283538868de83a727b5386e2e683a922ad37a678686791e8d377e1cf83649bb73e143b6416d8ba6155c31e816c9bb318d42e285369aef122c31282030ab635dc84985ff101e192a6d2cf8f107a1f8a6c5c039006e14da6bbc625069e4244101465189924292297c6250f261edc328864f0aa217fc83d852e9ae70b5c699cb9521d508d60af823499fb08643e44ce99ece0d3c93d4bb5971e23645124ae38f6a11d2570c27304b12b7614b901102ae42240a99012956706842994aaba05a4f8a518c81920824f8c22d881f0f2620843c08a30954712342478c9c9463504c8bd497d862a4c7c9f0497787ea4fe41fb495b8b4a187246bc393036122b63d38bc280030004331939091530a4c811489388b60524252486f9c32187241ec58b0c060bd205cc189017205e2409c1631ae51fde1a7876c8f93056c80847b58aa20d1429747a788864f323b3c4250ecd1df61d687ca8ec30524a00446d8c9611b49284757841a09d43e9936b27351d567b2904108b61d460a4874e8e9b15448fe42e3828a45f20c9c7b70b66194c28785d30aae18f40df84d90ffa192c90185ef05c60b940c9920922951ce62e993e684830b941204733862a4f8237dc34f08f11b3e2f289dc8cdf16cc33744d98ba6155c31e854088fb424c101433da1ba1e9c93242fd8b9214ca120c07501960584120429b8b8e14ba11ac0ef025a0a6a0e4c02d006211e20dfc5570c7a19320a3c4d90ec21e22055c5d70be100068a8800118aa06fc0e48b4918b212f42e580ab23462b8c5128147046a0424142845b05fa0bec8be858f094a1ea43d787350dfe0ab4191816685fb116c3a287490f261eb437e8479094a05ac1a283ab011a0fda11ad307182d051e0a48147182d02ae8a8800118aa06fc62c84bd0c6e00340558c1712f625f419e40aba2a2000462a81bf18b212f48fc8a9704ea07245a4820d0b6e172c51286370cb2116c0a4823505f6180c05585fb05060bf2055c42508862f1c2eb83b101550bf622d82750b6e0bf43d587a90f5e1c9c3c986c104664e6c0d0808d07e24fb407f816520860b3a17ec4a507560ec48228bc6846b16dc3a387490e4e1ee43d6939b094a02347f741bf839245440008b49037e4e445c791a315c60a14512810905fa12e460b82350d9d0bf60009151037e4e445718a2502122e3c0e48b49050a16d48d1865b08fa1b3c60b82fd188a145431a85c50e260c4c10a831f178e175c21483ad0be61fbc3f687350efa0abc8b483ce8d9f16d422d814911b21be48e387ab0f52161c3dc87930be60f3423c447d800245445718a25021216d48d1865b03922d2413a8a970b9a0ea410a8235182e0c7c5e38429075a1bec3678327064a11f237dc4ff236a37f2367cdcb263e4fdc08b447d850a0ab439b87310e6a1e047b2875707aa45f40b0832a846b09d454b85cd08b6052446c847d046a311431a916a85fb147417e83c70ba6175c6288bc703be2c14801861b05a917d67e88116833f0a640cf45d1877e12c211ad3e31dfe45f20dfc1c922a200045a493910cb62e3c51281bf097219d433c8c1702920ebc46c87ab0f5e424c3c087270dfe41ac19b8a97042a4fec8688c44837f00048a89391171e28940e48b4912f625f432d91f9152e083413a93eb012e1c8439481bf046a41043c18677279223648058c71182e2f1c2349003063e11ac29cc221043a00a2298c4290ed9135e1df904488fb0d3c31785b5075e23643d590930f023d9c2f683ce886f423429343c78c5e16d49e88f6685fb15442a991fd18a102ae99085f281430d3c317850d075e16d484987810f963d9c2f583ce800345440e48001168a02ac9c884bd12ee25d451083c715c218dc006833d000245440e48b45015628841e38ae1051e1d040009151272228840e48b45182602ac1e38ae10c6e00342e5834b000245449c88a2103922d1405583c715c20bf431b800d097a47e44ba89770b96196c05085731c7e0ba43e482b905023ec41f8806907ea0edc02540a194423b547588087014231021e3c62505c20a1408482ad0e6241047b293071826116c0a492f285fb00048a893910156172c25e81c9168a18dc8fc800d05fa0d2e14782d705ba0ae40ef92e50ae10bf65108a9305fa0c84193834b1826116c0a487d30e921eb437e84a502d20eac1d8808d1786110c1fa434b92ea25dc19e42fd94422a4c8fe8c4d12ea25dc17e8325067a304c22d834b1882021c2898ef710120ae437d822f1d410d2e29890f1037a0ae4735818726b50cf61478aa303b2067c15c82da85fb47f46268a21260e304c22d8149111a20242898c410a620ae47e542f181fe11da055c1c922a200045a2862501560bc432d84b90cea19e45c58a21182605241d788d90f561ea43d790930f021c9c39a86ff20d60cdc54982fd15c20afe17082be866f08349f580970fa60c940b442fd9716085486893fb18810bc605584c50517) (q (ReplayFast.packedGroup 6 0x206482093e3028a351c32a90111e52082c34787ca90f31be40c984bf02261a2c354809d10f22afc1708e7b13e521e678d830b13e629a43a2c0971b4e4e1c7d946f982261a2c3548193097e027437c8f1b06162a9c74089c88df3238446f868b0d523c6c676831a8227044c04e874522a225244a28bfd10f20c341878a09159e29fc04b81090d7a1be46108145052e18d4866901090f3044c8a88bfd013a064c31284bf0d5230d483f881920824f8c43c8acf05c23be45ca8d331eaa49dc79e84731ce521e60a293ca8e8b1d148a886070326130456782e1032621e23a2c607032618dc8a8873a860b05149f14113832645445b9409d8326044c31d809d162a2bac1828745116622dc2678afb1cee02fc0a2817927c605f43d789b70dfe24ec0b38097021228ec1888a9a927722dc2678afb1cee02fc0a2817927c605f49f748b38bb217744594745860a064c04e8aeb02261a2c49d86370c6a2a6c59182e1069e1ab43a249438f02424c28685bb2812434249dc3050326044c345873b8d5a1cea45bd01b105122ce5928faf15f50cde34586ad164e3e6413a925d16450c1604e8b1503262bac089868b0c4a2cac75885bf0cce206482093e30447051473b409d822618ec18e8445116622dc1828abf08b6027411143059276044c45988b7063a18ec0c9831109820c1410685c323e243e419b827524d649741d78bf4860b29a44c5845b013b052404e888d0b0e0c1249ed2c1215a080a49dc113063a3c048f88112927302fc13348b7888a0c7431d8193154e2d9422d88b7062227245268149041a1f4c8e887490b0a488245bc193088a2a9c31b831d23e23e643418b6d0b9a2dbc52688b584ea4972459c113032612fc18e868b0d523ca243ccb730e263b7c6108b95069e0d9478247518f5a20a23a2cee51e122e541b2473b89821a12303c193097e1abc78d458d81be485229cc4cf214914b63fe9025228911be32a860688830d9c7b1433d8cb23e3c29c430590563ffa120c15501f9064e8a881930772118c81c8feb1eda12041cc880509764db435481791f960b6c12f83152191088e4db84451341064e8a886250326172c120829704461ab495590c105ae072c16f939d060a477c14b8f77043e45c42968a771c52306a182d171158d088e12082970326454411190c105ae477c97892b71eee087c29686ad1592280c8bb81091ba90afe6ea86791ba5088e12081930b9618dc186829721823e4c1828045223e088c8668d8b1f5909060c985cb0c4a0cf4089863b0baa090458a845b08822a6c17089b7021209ac24482bf0d2220b439a87b7055a06fc141873a857f22d42678afb076a17a415f444183260cf408982410c4a0a3c7e582dd05be072c0ef8e46848318ec18e8445258220bc41588330e4e40947c786c104822afc22d8751134109067c7902522a21ab42e583c90c4a18dc34183110882116c3a781490b1a262c13a939b065a0904194444193e61d5c5344113a2a22cb45fe811322a20cf4312828f1f960b748b882df03964e74614433d867a11042378b2689a305e405f8ea088df18ec312831d088a2afc22d846f05be26840a48755111a201c415864d206a15448fe8ac688df0b5c16d828303be13445634445863a18ec32a82e1050a111423785fd8e8a17f2303c4450c0e1ff483585fd905a4a22268d03509a220aa222c58b0bf91106222833d867a110459347fb8aaa144c87987e68883454418e8c2e867b0a3c16e81cb1f960b7c8b891510c4a0cf45968b250c7640d42ec882f105a1f643db85430c9e0d9c8ad433d867a2fdc22d8a0302922234415903518450cf68a88c2e83274544354893b067a064c14b90c121120b5c0fd91a5172a3f24312829705ae0b7c86081cb273a130c8b88ac7140204247044193a2a224ec19e844103262cac18e8c34832724ec19e9151088218943fd831d162a22cc45b8eb11536116c1da80bf24023e0c410881f06f61f643dc819316491fee19e84448883454435486251a2e11045fd8b2b159a30d4142863b25824e5c41544418c4a16cc2208445a2a22cb45fe8113959e044c504433d92761894147833d2182072c16b82df273a4304022828f19da45c449c433d851e24ec8a88625067a0b7416b81cb05be4e74222873ba2e22c92222c31d17490cf6147893b0c4a24f439d893b22a21aa4312833c8883441c960433d876a0a3c2f490452112346c16e82d71a32483c220844503f60b7c1758071067a21e239dc28f12764544312873b173e1fec410881f10321f643dc8f692582251c4a18bfd08b6064c5d2d17118511cee8a8893b0e762fec61a8ba908b64b04952882a927b0b7416b917103960b7c9ce8c268e7718942d9873b0baa103249dd1510c4a24ec6178bf7185a2b2431d82e1221619a45d28821103e1f643db864d0c9e15442449167090a120492083670c3617649d685428e772ff439d8baa92773abc49d893d19da2c9a758cb15165a3ac42678afa9d733c5c78484731bd533b667693769d632c54595916116592e7e5cf8c349d5f45443128c2f17ee30b431d831d0cd2442c40c8ba51ed240d47d78c229d431204242846506f90afe24084850c26185c2338465008e0afa747c6af0d393a1656684c3140e3a061708e7b821239ce77c92f11c1120f67438e0902ca369a3fdc6250cd11e6631b906e8e77) (ReplayFast.packedGroup 6 0x2fd61dc85cb17e93f2621283f49f5b18dc8694fa389163d527d0c63721f93e5687f83d69e633cc48554f8b8b8a362a7c2c55b1e953dee1a78f7a9f0315545b7924f1efd3cc62aa8f309efb118c1df8f9b252a13b488b4365a1620d941a14ddb875a376a7bdc4270ed93d6e32f86390526022a7abc5b10ab63b3c9418f4b8bae10bc2f74f478ba617ba79ac55b14253cc68768f7e95c7171431a848b0c4a1e4c3db8ae29e4f0d14791c55121a93c868208650956715445594ae395c63dfa78cc5b5209d3c562eb842f26313c3e4ca8eaf13592b0e5398eaf15853c3684586669e0f10bc2f94ef78baa17ba774c65f0a2e178c7e04ee3899a3e52770c809236e201a3dac5ef0f6a0f4a76ed13f24c249623bec5bf0ef91a1631b86849da71e3c38a4ecf8c463d5a763c7b70bf93b06217843516993ac626687c09a2f196c68b4eaf8b9a45723f9c4b90fe53a161b387e49d03063c8ed4e7b94da05244c84e7782924f5a739c4cd1f01398e17783129c8f0dec2434dd5899a10bc27244b1895e12c430690c69ae744643a442498bc6153211dc23b049216b26a3c4890a110d66865901d06b200a268dc367090922a6231865f186a22a423f46878b9612ec3434d198afa4a5a5fbc65f17ee30d268bc5e91c3533f600381ac986b145c0454c298bc6152a5fac4bb17ea1a02613cff3215519b633682f48f87156c3e14c238b66199a610c1091c09306e1bb834297f708bc6d340118ed200425fbcfeb11530a4c45483791ee92fd630684ac9753118c25a8fd30772131a5d2c30d1f9e166c9554b9f877212ec7b64b6f8c4a43825b2c5570a7d11b6306860f08d92cae31d905296473a9c0ae452d8cae1a44416852d10552c561888e62959f145c2b88d50959b42648614ac980fe4dba563c1ab22c61f341574ac5a196120a2c5c285041a06ac17d9311055d11b62c582d68547156c2d8863b0c4a20bc416846d21261edc29282a30c992afe3fe87a9093d11b62ad850d0c761954312882f105a424c3db846d0ff92ab605f85e9154f41142d5826c95373d943e34a7d83964e7253bd411037d16267f6940084a3116c0848625050a052412884a50b1e16247c582fa94d302fc0bc4a4d8b46096251dc61b14020f0c25a4359a73e0d641a14a2b88d24d642564a079ed23d9494449a19eee48ec18d48e18aaa1f9a38fc5d90a85162e2408805090d09ae2ad8c1a84a30a1431287a90f5e1eb43c9873520d611dc15682fb0c8e162c38f419387723db204ec81f2155000e128809d19fa000a04ec09d00060944312819315d64544231826b15360b84470907f16560ea432f82150b9a0c7c57d89b70d5a2c9c2268a0691c32cb431d881f0f6e0404327409da2a2000c231826b0c4a027418e8acf09020b8469982db0396077c614939d185d02768a8809d04a20ea42e689a104d6000c32f8193042a0c7c356844d11c20b842228a09185e2eac503c109085237fc0028eee91c31ab44708f2294030a648e9409d84d60c5404e49a184d6064c5b98445154d252633c8edc928f1734356868292770af416b46078752181a247cf171e3e1924772425184a2123c18982972526000a470cac908522ab2259c0ad270e020c25948df84ea4ce439093ea9167468426a448f84a2000c0c9848f061a131c184448f84a2000c24783168df34ce4390448f88c61be47f588b30a32146c96e8481073205540ac848f005122d637c85a51ed922ce37c85a51ee51a3e2e1831d041a1cea247c05f09350d8e2438399218909467bb8250866f131c7cd4251916628ec24782510c76000c0c9862508c60d8c54d82e1066e3fac1b38481091234cc3278ee105b6203c34781cb03be1f642a18b2486c7118c575865f0df248d428c8363164522ce1288445091e000c0c988b31456293432f84630df248d428c836314e922ce1288445063a123c34580030d5a34447cc88b30df3197c23186f891672b2445a8ac490f300dc01a82d08e7717741d691c88df318dc8f7448f84a21a2c3548193022509462478003032645445b98b2d14fe1ab47cc8c210df2094456746f98cbe118c5b98637051e48d430e8c210a320d8e1a783631a11181e31b9268897f3d94931448f800609ac8a886a9159e118c17084811a663b92135c003051e118c16b8feb100a1202089c4c71e35027678091510d51000e04e8003043249fc25f40038e76044c31d809d0c4a0a5c43c88b3028a4f8c3d487b726f6181c04e88b3052e064c089863b10f21cec6b9814527c61eb441887a90f6e1eac3ec931f0982116c31288df11c228ac53b82e1021209ac86085d920c6193437c8dbd091e12340e584cf0ab2024c001854291c305149f187ab0f024e1c2e180970df2367c239917a91bf181c43c873b116605149f187a90f6e18944d08a0105c206fc50148b39f66027243cc193013a12fc43c84c10c0e237c4708aa713920b840848fb31ce64c7c3398c9f02ae43049c48fa090f33ddc04e47458bb23dc239dc09d0326181c2608abf14d22d944f9809702123ecc37cd31f270e356a303c4bf02261a2c04e8193061a18dc39d44bf82261a2c04e81930c4a12fc35486f910f2116c1d786070e8a0c2c4598e848e8b1be4089868b0d52064c25f809d127629f43a28a069277027437c8879075e116c089868b0d52064c25f8625116716fc7bd907f1042)))) (q (q (ReplayFast.packedGroup 6 0x16c41598b49215620843dc8767152e078c16a8c511023154c7a342d58c720b523b3c63722a231640b48c55215620843dc8639251a314416acb051765078e31b8c5902d242ac40c904117e6183416a8bc7085210bc5c78c331f4a078c60b42d5884a2fcc305860909ae305c91d8bb4856718dc62c8bf302d2187c30793772526257c1858c17028a42ac54b8819208250049d28bc7075616143b3904483c71d84512416985aa18e40b49151188905a616a863902d22ccc4a9895519d905a618e81690c3e204416a863905421834305860918722ecc0ef82bd05663aac0f18e9885ab0b5431c8b3922a22f8a49dc60f12763dda5f0cf77057a2eca5eec3b909692f6e9f18fdf20652ece3078ef485ab0b545bdc60f22e12cfe3068480967b010401f871e96770ddc2434811a32240d216acb391022000c4dd8b391022000c0008639187a05a462085710aae187c3078a3f1e3e072c15e82d4967305a431d861f0c1e18343348b35903e1edc597c2d7224a1202408d151091605a431c861f10222a74620861f02d2122c54e863d0c72183c2ec8afd17fe2cbc9498b30965f0c74592cfff16333fcc8af4b0b8c7a43d43f348118c7230f40b48b0b25fa2042585c94b129a13340448bac953b18f42d98557253928fe2d9912309b105a623686390c6e310c51f8169166a18342408489188e0c7431d861f0c1e45c416b8c3b05be44f481a41698c7218dc6218a3f188e18ec5088be10c1e257c9bb9293223e05140ab82bd18062a1c54e87af0f5a1bfc4188aef17663fdc3d38303098a2dec04b8d8102d20c8c6c74aef8bba133c3484a9da8024f8c5d987a716f528fe31b863917c21a2c4ddc0010d3923065ee8bed0aaa2f9245fcbdb260522f6345800091770a8c59548b7905249d483648118c56122c31d910e8e6703941404569874a4d8a216c2e10c4e1932109c2751e31080e0c08e82817302e458c8b0b0406454459f84cf21c214e43d688311676047631d8690817310b4592811d01724c3a08ec42d164a118c4dd8b0b023a2cbc2568599117a4c1c46084af153a04247e98213028a11a495a8b3b05c22e54a0a42139376047459786350c722c2c98f873315390476286842d164a454459f8655040643845858569042618dc08e90fd1d5e2bbc4dd8a3f075a16ec1a7809707ae1dfc3bd87830f6240c43fa906d04523c6459c4213885a2c945858b3d0b7215a4150850d22a22cfc32a820321c240a48558b1910424c1c849878113762bbc7b3906d075a1df41a781ef03220f5c04b808f035a084c38645698ad210b445b8b248ad32c2c2b4811d085a2c9410190fd15de2ce48518b3a823b454459f820316722cec851863b15de04745cf8b188ad32c2c8a88b3f04062cec31d85690ce62ce4851811d15de1d8c58c4569a1c2080c2168b2522a22cfc5858b3b0c7620443068568902312f425c8aef10222c622b4ca9d161626ec0849151167e080c1fd856915de2e7c58c84cf1eb915a61a78f3d1c123f6c8c9847e885b454459f8203099a438459d863b0d2220ac812842d21c62c62216c203099a438459d863b0d2220c435f842d167a2e7c57789bb084e40f2216cb3b22a22cfc10184cd21c222fc45d863b0c421a44416882b10621edc35d86bf1616122c9238f7f0c9e13946ea90ab01a607d4099842d0ad13c8e10e831e95fb132c88e420384062bf245bc8b71671088631d84cb2041080e46088bd011317a405f817b02f2080c11081d903aa2a9c8818485090202241b9861b04da1f7c16b4aa7828201c41cc83a3083908867f882dd25160ddc1108a00840702fc2f480e701ca2a9a08ec11d1656132c2678b2515fa3c8c57780bf02f605e40a284fd09fe4f042408485208a2cbc30685992741047622d882f105a20ac849811d204a12242458539164a2bf43d38aef04062cbc2e2863527421212791cb2b099e439208ec6250f261edc23a8ecf0c960d147918b2e81732ce427790eb15de16d427684f1092e122487080b922a212e459f811d163143ae59c84bd116f2cf42d980b89023133c45b411d9616116c59d863b15de22dc2678afd023a20441a78b2f0b8a18d47f348118c76189473e84750f221e5c7b48811254e3ffa08ec5e902390c1698784c481732cf48a88b3f117a230418284890932125c5858b3b0c5618ec333881f0f6e193c16f82db03aa02e40384305a2a20c1459f50e58f4e2bf2182d30f16162c6431590290cce2bf440c80bf0f4e41040bd830515dd438e3288b0aa1c32ce42ea9151167d008e00f802302b93e0e05f83bf1eea0ddc7c150df88c6400a86cc0730165434e1258f8ca1a318748e184a902b943361cf80390086036c83850c99da237742398ec8a18f144c2aa91089dcf0c9477350c581c20a02858cf67069e09fa84dc00121f90c1e2a88532844b02b49c38225060d423e10f9126a11b473c1814e81a11e0caa0f1c1e31d012b3e28a8ace9f83197c7e0431f8cbe0c7a83dc38321b13f560648fd4a0f3032483c506f80ae48fa61ac65f186941b6317914e8e3f18fc38f4e1b8cb6386a56ec5a715b93d9e3178f66a0b718bc9a2504f85324d32821c5bd22c540b627e92aea057010c8f550238c4643ba0edc1db273d406e2de91630356426a7f7c12d0a153dee2dd8f7a9fdb164c34d44af8c7211a425793f503723dd2227c3a3089d) (ReplayFast.packedGroup 6 0x42ac491c5d50c76208440f88190f721edc7b485f10c9a0c84960491fa11640ca482c55521ea1f9235ac6b5206923ce2ad931a9003133c5c947dda3fa27a23d1c7a30fb704143e4c63b02d2187c307860d166a42aa3d1c105013a18ec31b860f0f462e6c2ee84cf17a64a4c588831d1ffe45c4416854317d11e8e31b89231242022237dc237019a08ca04ec1050c761bec0b4809d020a1df63db877c8f0b0ee47ba8f728df72dec08286370df61e144038f691656312a3c2c1050eff18ec3bec61f0c1e1834597476da0824432229c65108a62bba3b3d0ad16dd1c5624580028df7418c35ac543105915b69838af08a871edc3eb810502d2183c47094110a25110630f860f26f510ae31d8b2b23363b3a20dc31d04fd102649f8cec866f025c6c942c78c1a056c25a85ab0f9109fe81f86950b0e46ca136c27304d9092622d86fa845b183424341e3899e1f020edc34f04fe41b2082c1db03c604140b4863717e216e430f866505aa2f9a0edc10503c608b45e8891d123e1d0c18e8b0e820b08b40828169181e078c34586390c6e076c16a857118121a9c2a98f2c83b724c4499831d19da2c720c8c31d1651041630681ad020a18dc0c884db03b60cdc5df41db8322078c345863709b61a9408281db16a6113421a84c71e99076e31b860d0d2d064608286370c1a064434b8ba6832304140b481db0b72187c1248191120a2d4c410834f2126148c2a8855323fa2ee20c8c16903b642ac41090931f2e05147be83bf0492078c35a85531ece0642124c10504532efc4b8896d011104160f184090bba13340b481db0b72195428682a10c1a0414855882121261e043ec822918563e9481c8b8716820d3c3be8f6720da1db410781ef07221f741ff870d0e2a1c5c3d1856d0c7e07342a142298c1a12d40a281690ece06440d6cfa508d906460b48b712072110418e9068820b078c20484cd07f618341dc83c3020a2dc42408feb092e0b541be4105877218e49e283ab0b32078c2ee816903b616e434586550a1a18dc150834f20661d9c410896b12de424c3c0877d1ece41b43b683d7143a07bc1c881910856025c54881ad1286001c16386c50d4e04146fc41db845a078c345865502d2143431c86370c1a314c60a85b10baa1e146188fa5171a0d3c20d8bc5085214c46ed877f0f06082c3d887f51ece41b478c85510aa606841398229189e2a540ed8599078a4f1412b80a90d4e038c79941db92f212d40aa81590492076c614441b8c6e18340b48fa5171a0efc2ea85b117663df47b38c4f0f8e1ec43c687ef0fca17bc1b3841a8f0b136c2364697898e3e22204c46d0c6e08b42048c1502d2309c11681e320c60b54604440983c61a5c2ea8169100210243b390ab10323da481f87db11de23cc3a1831d08811d9e2d8834f0ece40ca220d30715e510260f18697100218dc0b484090fb62e32204c5d50b620d3c21483ad0a621dec7b4878520c610242208c4e900317540b486370c1a2004417882b21261aec4828fa521562e345d98f66920b05a431b90ab178920060b486370c3e1a442ff8801178a4c1c5a9834f2066207c3c9834708e920068318f7d0d6b258c4b080888d2f078c34581690c7218dc23686b5104220648498f6920c631244008b87069e3d9c2a88697177e17842a592910d4e3cfa34bc46d045a303c31b8c5303c605a4150860d0d2d20061168c0f0fb718347d246b58c6e314c85581688d2f17742dc86550a1a3e945c38a1d069e0eb481988211032424c3c0877d1ed241b47b3876d07ae418c0c881ef072215b404b8cfd0fb508b60f1868b02d218e4306822d120a16e434b8bed18562bf4814863f177e200435a469783c608b448281690c1e183434b84cb099e2e9c72390ab184a208431f87d9275a405a34bc69703c624140b485b90c721834855902910322e647b4906310022f9a34bc1e3045a24140b485b90c72187c3068955223a18fc34b8ba7184a20068b3837b0bc243ec1d392948d2f24140f185d5100220ac88e863f0d2e183c84482d512c233b405c4905845a078c0b4863717e2314c61885b10baa132c4af8b8d120a2f141d8842f0ca21eac3d687870f7220c42048f4b20c60d9c2a88c29189d257e2d8834f075e20a421a9094920b078c116863718a605a434586a5093a18e44828571189e154c2618f5e920b078c11686371862132c62985d517e2183c305860924762a543a690190fda1fac812933922a62d1c0a2895e845b05a431b822d18a6078c5f8868b0d4e24145d98bc70f4e2e325e3c45b02d218e430f860d069e42fc244929508fe15c45dad2911e812ece2a8855322ce313a116c90509b605a4150861f0b722ecc8558bb5178e08b447788f301112f1e5c3834f146228725dac7a712092ece482891f123a0222482c63702d2078c4828bb3063a2ed45e284cf0f8220ac812876114452ed60b481e3063a187c2dc90290cca0b545dc4bb3863a2fc45cc84cf184e1f02482c1e302d218dc5d981e302d218dc4828bc5099e2ce40f1863720c60b5462749058b7240a4482890319da2c025d9cbf1173216e48144b399056409429c4b058baa40fa4aac45b25451d9e8078530845b207c3c988210f02424c22d85b90ca60d3c050906d1ece45ec23c84750322157c2ae822d026206b4769849485673c347b341e382d218dc8a88c5518b2)) (q (ReplayFast.packedGroup 6 0x2efc1df8f890d2e3e0c26b85e9043a0f942d64319a2a231540ea8c5322be20647b484db0d4a0bbc2c38c0f12e225b478e8f5d20c6131c6248ee90f460c622c3c1d5143a454462a84cb0b0e20ac812865d028a05247d98b408cbb454c5f645fda34a48522c3c1d509961024831831d18922d0414b917086770c7493142f9875e128a0eac0bd03aa2872179c5d9041a170c7b841d583aa2d0419d8c0f02920bcc18e82f90e9241ac3d688330676303c0a48933177e161c5c388d917d9161e8a4903518910be618e82f905ee161c30286011ffe223441541d59f6628740a28f770cba315419d8c0f12e225b42fe8c5323be0c345488adf03aa2efc26786650f5e1bfc5f6931f021205ac04b8b87097a3082332c33b181e50045f641d59f66054c10f8ff7251607640ea9037050203a482245fd92e225b42fe893301122efa19dc97112da1d0c34c828b0d3212e46298b4105e612dc5c385bf22762fb432f831d0cca3c046248317062a47f42f182150aa20cec1598c3e8fcf04246f946998d323f4a394c097015a368a34cc46912da25c40ac8f751402076416e465d8d160bca2fec7ad104644ec3344409a06a1f046248faf177d0bce62a869d00022fb205ec0bd17f20bcc6188b9f08110b1e1638c351ee60f1451d45e1a06a40543f344238e6a17f2204cc2b22a230cc2ea8b71140a1024594842314f6083446f4423a2a21ab45028b7105e630c405e8bf90cbe0ea42e68eaf15962f5c0848215063e2e9c22684291e2237fc7a6867d0be90bce17986631d1d0f66043865f0b4a0f1443743c18cbe256c25a41918c7e1a6205ec191017a0f020c8c409165228140a481910f5a23ca1e0c409165228140a483d9186606443d68bd708b612942c7858523a102f61ec8c33099e2e9c4a0893f0c7e30941bd918b0bc2391c86583c1017a108a303c1492251180e067940287b306443d6840916522f5c50281492802241a1e8c3d90afe0f422c8c5170a2a15da179cc2b1866102459485b30baa0bcc53d8341841a0c7441383410bf647121a0cfff0bee209a179c5b31866250c40c8f6910421ee42ea84091652085418e9035265630920c8c191185620c43fa874908122ca48a88c330baa0c7481a82f5184a082c2c0932a83234b1c179840903210bce2048b29050a2b2c14185fb1856208c4aa8c330cba308c61882f30b2216dc2d88a7b183e0ea458a42f388122ca41428acb128224fc10682f314f6179c30383111c364e041a08e428b2325546198823185617ec6118c3108122ca430186590bce1ca453d8e1b075616442eb89068e5330ac2048b290eb61ca43a48757140925563008c2b106240024a1d15f17ad234e2dd912088371eb441887af20d6106a241cfcd014d1026204829722a230cc9498bf91f66055c4a0893f21820b5c0449171039607540ec8ba7184a0bb486585dd099e18fc0a18691090620bc1b388d288132504204493b8cee44cc2f849338762477248fc63302120aba484c5bf2281241e2f28ba6920b1ee476e48f3a2a62f5a045c65f0115234e3ec871e8afb18142ff85f9063a15f468c91e50ccd1fc60ba808502f11f6e0438037006a0b3a3d1c08717ed1df60438e668ecf021c3b341f783ee4e323b3c6a10b3a49a235ac6791e0519b610c830b1f6918e631e8f568c6f1abc70744a78c0a129a043d151010d16262eb88f288830e6c1be43d79ece424c407848b1efe17fc85f42d588b642fa15ec91f1ecd021e30786370d4e021c31c82d505ae15c415e8f1e846b16ac1f7416987621622082cec90a423a4204ec60d09321202043c10502d2156c04e8086835b47f405c409d835a08d43079171013a0b1e9878feb07321fc211ac09d0c1a04140b4861f0c1e056c11a81011fd645c41b387db017108d6082863b0bba0c747ff877d105906b604e86370c1a08d416383d702b606b45aa8af51c8e0c7435a8b82835b027430681ac87af470425a83b916a90b1e082809d02d2187c3068933058e056c8e084b507722d42163c1692156207c3db861f02d204143d18933013a18ec163856d00063cc44a142c782d216e4082809d0c76187c306831d0cca41a40a291c1096a0ee42204235820a1e8c31d81690542187c2dd834f11a61d9c8198821103e206441290930f021e4c3db8f691eca1b045b789051ffe161c2c283cf07ae033c163894305f219b4302847519d211e4245823506550b1e163809c920b1e8c0b481050c3e234c3b390331042424c31d8b6f103e1edc04e860f063a4a4c4a148d3869e18ec2ea855b24a24fcc3e390931ed2203c7ff83210c991d9e04e86370c1a1d9c48291c102b623444698088920b241c484874316051d9e3d18169020a18dc306831d0ece2f047238c4a8a8718ec2a1444188822d3a3b3c76720691f267f49044813b04143e4809c8f1b0c7494b4543a4fa3b3a04ec105013a1e3426781690c6e187c307860d020208b41b385430fb645c45dd47db8c7624122a1c22d008e150c17780bf011205ec009801502b91e3631b85430c1e0c7435a91711815150e3c687db0c6e2c7c9bb830b14e205a45f08c0b0a861fbc9468c108f1b1f6c49d81050f4602742658003099e116c0b486370c3e183458187a715ea255405c855516de42fc3e384890f1a3a1423f49558c3e18348b392950aa2122485f4943888202e2499c5b90ab6) (q (ReplayFast.packedGroup 6 0x328a3d1c1c3057209623b3cbfd0e8700045ea471f874e164237fccf319be08bc63846fd92ce15544bd46c3952e155454746a597d615545f946999e1a148a34bc5d30bae2ef225bc6c3096e1454352800117c61bf425b86c30d4a1a9c1d480010d2e338416f85170b62188c34c8beb0ba618f494246fd896e1b0c352800117e51b0e35686c28dcb33ac33c8cf28d87145428b8571096e1a5c6a846b799c633d41178c748d6b338c68382a9194515d628a851700d2019c2ba44418a2e146422046a5959e1a5e28b86968d3309d453346978d2e156c2a98c508d2f145428b93a9188918b62f68cf48bb74c9c663458783fe070a25bd2fb096e15b435644b78a2a310428b84b7189915b60008bee8a8313f485944eb850a18c410681ab218642a415544d199be148469144b783aa15546a844af8c7a188c2aa90f50a8112a69a783a308a911de8b28bee852f0e942c841dd943628942ab8a2082d3143c2ed816882af0e8c8394153a182413414b908902da11dc0a18fb302ae054c0ee813f00da134223dc003017907760ee939f158911de0b690c1209a07ec14b908919da0bb222fc1811d0d117668d871e87b33a1c7a684e11eb90f0e76b8f29064a3a1a132c59320ed05b614b917122a2413416f90c103964a4c1e1816d126a24ac49b863f121e18ac3348821103e1f643db871f06ce1214244864f126105b61e1829722e245447d9814502da2164432886b0c7e099442a84cb0d86418a132d15110d6213c5ed910b108a1e9c424416da09a43040b681fb00ba0994140435d98ea328c0b28cd284cb3ddc02f90c1209a07ec18582ec82db117414b9171002e018c7fb837d078601740198039252643040b6826507b213142288f3d1b4e3d147a68db506ba41ec911416d852e45c47d98063209a3fd40b6816f243e13421ecc5930b420fe41fb845509da13d4268416d88ba0a5c8b8801700c63fdc1be83c3043e45447d980370072413416f90c103964a4c7fa816f09a2121c1ec84890c1a14d422f816d20b616c423b897912f640a44814477a0ce156c4b381b912c905b643d89531296245c312816c88bf161c4ba895d0ff6253a22ec3c327210f6602f8033006e0f642e7825704be05e21ecc4c50566369a1e1cf7700be430482681fb061a0bb21bbc00312250d961c690d686bb00cc01b8ea317f63b5a1a6c63b0996189438a876d25510cc638a864e858f280430e42b39d0e05940b08e0923d23972144cb3915dd08c683180b8823b177408e41b98b661884491933a832b11a47ba9364831b1ad479b416b82b612c20b3c63d1f01024e2e481b725c5023e7bc84eb168a2314464834d1686023c59384cd15fe118c7cb81591c8e02e404988210fb23fac1b383770e3e28049d64093a2be2c32047c08f069a0f642758b4508c607540808463010e2d0c586862b096e2bc446488c50c7640cc410881f1046424c3db86fd0c9e192c16f8551012612ac0b3816b227e2cc45b780b911520de41b2416b828a0b7c4de8a41012e05ac07f828f010e0c5c166416782b2021c58688c9118a3dd470c8c3501722dbc59881b9059e4eec9aa84848127021c46488c5058d023e1a68b4307b22c3431584b715e226f454f81091212207c3c987350f6e023c7b9859907864c3c244849708ee11ec1ae81d50bfe18141a782af16622acc325408f87b212dc57889bd161a2a7c084834d1686242441186fd028a05ac04b8a411186231c0478b310b9206540c6408f8212242441186fd02d6023c0498167103e1e4c41090930c5616fc1a782b320da18b423d81ef0726069422e845f0461065604b8215148106361ec84b715e226f45868a9f02120d345a1890910461bf40a2816b011e024c0b388c51192207c3c98821212618ac2df88c7118606547ba818d095e2cc41a782b320da18b423d81ef08ba117c1c98231826a361a0cac3d9095612dc57889bd161a2a7c084834d1686242441186fd028a05ac04b8a41011e0234254881f0e6a1e4c410862b0b7e13ac5a28655118e230c198856d15fe0eb40ca8379253246341a14195817208c484b81a1055e065414486b68adb0ddc7f544af87b212dc57889bd161a2a7c084834d1686242441186fd02d6025c520808d036e425a1ecc34d119223142b68f6d08c64c1c7e989bd0b320f6458684af0d2d0f667e993071eda11a459884631192231458693c5069e0f6458689bd153e4c7c3f3469792fa2a7a19bc34f066d0d361a684b908d24c1c7e98f6d0ada26f434b8087013a18d454f91e916622c349e2834f0fcd1a5e46488c509723f4c7ba8f6d0b4a118c32f8665853218721a6c4eb168a2c9c266846315fe391c05c863f161a2e7c57881d51f022cc431a85c5069919764a48eec89d7411c58690470cba2c9c23186a10b4212d44de8181028a179457f8767261e2a7c24486330212059c37f88250f8a19a42758b43084e2e7c578465da08e1a2c34e80011619135e1928f008633011c37241d583aa2d042c38c0f12e225b43a142298b9a1a2210ec0971ae61f4a0eac21d22a231540ea84cd045108768a88c55063a075418c8b8722a2136c10e8bbf089a109c204c6ad1e9d08768a88c55081220ac7c7821d0b0e303c1df8f97028a1f4c68b8a90863308742c38b9f181d08765f6915118aa07542c38c0f08c6197c26d897112da2ea496f8319099a) (ReplayFast.packedGroup 6 0x32c2024c04901fa0e9406087e7009103f60248355018203f41b781710e1b10640bd436f806624fa0b8c04906aa03f4670813f0c32145428d860b02e2465c12582d120bd090602b86190066185c1d480a30986090480940fd99c20124956804901fa48ba0b8d31d1906032467840fd82f603041aa85a71976007443789430ffd01261aa80850c2e186428a851b0e1a32d407880490e1a03f41aa836f02e11c36042835511921c3466548c9810a032406a8c7d12863312386ceb7199d03f60428355003a073c66740499996032406a8c7d198a0dbc95d919701fa089c46480851982097c6618049054246648eb870c91934bc4670436f8066146c28c893486ab4b4c1b780cf06aa34e40678085199603348168cf086ab232406090b306de030c0428c7d143a0d52464c36f010a4b4c46484fb09da333a464c0cf010a332c27e8d388a7b13d465743a589fe13d46a4436f86de31b40428c630c2e145c28c848107320df405f8c5b018e319c8168c7486df0d9c1aac617090d0216026800901960314464835518de316c1d2825f18e6319450e8c6d066614f462f808518c203c41b7872f261502160048a1d18da0ccc0428c5d257232f21aac8c901a60d544ad88df1a150d5628d88c90a2a465c0628009074a28146488c7f0a4229c44a68913008a3234644817d001231ec1aa8c7925a205c2489ca05122525360628a0514e2322400488c9074a324428d8515232e31fc29080330182145c1d18a7b190214f44a68a3a94f7011451d4a71818a281430b8397191e12042769216947741c46704a1d882609ba502c943119109be28b851904dd0e961d2882692cb0ccc1b548c981a2034c464896519e201f40e78cf28f4707840f981f503de1e8c67340ef81de3f5a4bec38720ad1e8e2d385150b2a146c66b87a325b125c60b0933292df1b14841896d82c24d9a285c15f01de142a4b5c20920b1259606880cb18cd257e31190c692b7034c64549558cf21aba3e1c51715a21f0c079855b15b1252e07892f692930c7405c494384be32a249fc51b0a32010c03e80290c2e18640b780fc8f87145c56d8ad08db34c5405e46998b621f0a004c699001118b66a8862d1a711a6634c92e925cd1a6628a92908c5313ec75a40b78c5216e434c40698db20262004cd2300d202dc49f8cb900123264042817d02f124fe49f8d2100d2136c65580f11a5213cc68f838f25ee00043458d090cf21a9a49fc06909de34a249ac043228524ce0f382e69247095c18d490987ce131a483c5950c1621bc34148a987ce451a085d1cf0e1d01a6691806900123264085830387464c8a085c10b00d234940048c991a42137c664829782723aea042c0430109042e96980690012326430b86190c1604f49aa83c102163aec664410b8012326414b8c6b26aa32e408580cb266632aa14bc3e70981042e0b084c107ce31aa034c0091932185c30c860b1a3e0a5c0348cc901a622a465c83c11956049c8d893330de205843c78c6b1a12042c690932f098621bc00e83a90cf20c0c96a48a980d2332414b800919324d54690813502161e6c3738d21026a047c6554069801232642ce85a50c2e145c28c8139031601a406c841f09270df424342979a3e34940048c990c2e186430584e109ba33246909355078216942ca922f0986130400e83a907e644d438741b1a1064ca2085cd1f071e03a62498715092902de49a8cc8801333840048cef127e02dc0738942801302dc07480090216250c664410b921202dc0b28c6b1d6e348a004c909001231ac8698d08801302dc491908303620024643807312660262004c0091212248c371816f199204b408580ed195506c60d889088013242400481b18196030c664816f190d002615092d919ba02dc14b8d2703de248c841894901320024692905f120e248c371802d0246050c09f810d1a4222a466484df154606c24a4c0b71267089c4a049099266248c65c890918d6058c07786e30216049465549339246420c65c890918d6058c499894919dd24ce0668933265125264a48cc9054204fc82f49499972242463580b71246420c95e8227126633bc4a0c2052731242665c80ef120e02dc49186e312923324696812d02160a8496c8cdd121225040f782971a4d242605b85170a320dfc02682971a4e0e1c4848d1d0dda0df436e83fb082646b46434949816e038c4a1d21509ea348a4a0ccb901de248c3718cc91a5a04b408582a11a122504677824b1f660c4a4a0ccc9025a32e401680d10d921b6c4a09313190d250601980ff0c2e186428d8519008601f407e8028927f33241928d14926b13dc69449338a2a146c113822f237e3372489c59d0b4e09c205bcca91226347c05b80d5019233bc12f8c8692270dfc48940b7816e32ac0928907005a326a05bc5150a36242437686dd126633bc12f8c8721b202dc63583fb0802465c68e8cdd088207bc69349338a2a07ac66e82d305723422491c6e91211244e28a851721d22072484ccbd1955241e01e8caa91e7093495d48df80fa029a464c0c501a2320a463c5d50bb22a2a079c5550aa60752042c0350a36146404280f30051230e09f8fd891530e341c98d2090df0aec97848599aa234a42908ce290ab410c54d9262908b0e9c413429784120a5a413c2070b21161e28a851b0b0d1f9e90a8ce08dcb08bc37247c5a592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18de01a803300720d3c84e8679006a00cc01c8df91b2e058c728433790a620fc20d8828831b0cdc030805f00ba018c00b877f006a00e425c849b0dca06344a98861114a0d3c0848df4831b1dfc01a803300721c5441b818d1c0637c46ac8679069e025c31b887a831b1dfc01c8109031a227a41bc77f0072215c0c6c34f03191b9602f80630972126c01a80390c7219e470543378efe00d40198039066e254c430834f1be6364c08480971e0a22941888886866f0cdc8fc806100ba1dfc0198037050221e40048d4918e2337c372834f10f50cde3bf83c9040601740318337042a0ea431b85cd063e114418788db106e0424222883e906f227c45190a311310cde02f805d006600e40308063106e21c444f8337107520de01a8037007223741a78e9d1be606ac084883691bb00d4019887b10ae025c0848d5a91b700d401980391ab63bc46f9430792420c1c244806100be0174031801704061a2c01a80390d4e382a432c035007238142398f38860f236c030805f00ba018c00b892112f2189443282030c7600dc01c8973165610ac41689570f6e1724183864a90cb219444548db80be018c4bc8921079200cc46d849b0e2a131c6cf48db80c2017c02e8063002e248401a80330072236c6ae84731b29236e030805f00ba018c00b88db0066368a46dc0331b4200cc2778da890cb025c43248d5913e156c45148ab9b563d041e68f50911f39cc7cf811c90d7133408e4849925a156c49348138a1a421a394d2cb09411bf66e588131c6115260a4858a844700d401980371ab608bc6e9420380be0174030806302da454425b8925002e152437e820312fe457c40c904110f224dc85291530446242a101c0131d5e21ac44782031f42212439488f8840721ac4bd892500be0174031894509361c540c5820290933abc447886b11aa00cc00a80131f4212e447c893702ba025c0a48d6a8dfb1524030805f00ba018c8a8801712f622ac17682e11df515de6ab8dc902c237022a4d151124a000429ad1510d5912be05f857689270c5c31c4471a3fa24621ebc2df05c2226c14787da80e70c3c31b4069900e11c438e401980e6030c03490d8802f0f5c00c85e900e214d447e85e900e2005c2498feb06fa145c25791fc8a6b00642f4807122a22492257c87926ad00662f4807100324d4c25783d711be126c00b84930a6a0b7414782ec8a6b237c00b8493091200dc01c915103be0df4243822d08b2487c29a854911f2256437e87fb8c5e42fa2a4c0370072005c0ef837d045a237c249921f0a6a3fac01a80330a9205d427887fb099e2374493909d10a51fee01a80330072236c424909d11fd152600b81df06fa3fac0b6815c89270b5c16d861b03be124a1ebc5e900e205b400c9353017e05ec2a483d702b915262f48071017e1522257c5e900e212bc05f87a70a934be40bc44af8bd201c400b8037007212bc2e38d8b0a66183c116854905b912be2f4807111be122400b915112264c1c2bd91fd06fa121c7f8861b03960b5c16f892b0ff625644ba890b12f6259c2eb84ae8ff7133c47f89010ff6240a495c927126e24b449589310c5e154c58549138936237e2408ea10c3645c2464cacd208521e6043828f011521061a78f868eff18d47c54639810e0a3c43c4637842a17349774609808a010c2d585a104e117a602380451fe115de2f48ebf04e114f68c9808705810f5e7cd930f017e3f821aac47b13c905c60b889bc85ab3ebc05c417185aa26dc1aa89c3137e18ec2ea853d0172155c0b88691105a1edc7bf89b282e326fc29e80b90aae0d544e185d505aa26dc1eb89b10c3e132c4da8f9b02e227042d98a9d0cce137494d453d87ae26c43068e4687af26fc1eb82d5136e0d544e184cd010e265c31d811d105a1edc7b743d7937e0b5438a89b286ab26f41aa89be874b459c05c435585aa0d544d889b3074a26e431a8636874b0b540438997136e187c30586090ab638a41eb8981247626ba1aac9b3010e265c17082d5136e187c38a8355137218d474743558b62156c9f88f8485ab0d544e089b322be207c3db89bf0efe0b521aac9bf05aa18ec043899705c2187c306863513720e941aa864c874b18ec40787b9074a26d48019307136226bc2dd858913790e964038f69108220fc577808913610b564d989bb1385090624484250a0105c61208171137e26cc16a87150ce218d44dc83551eb10b564d98635137212f44d7834f0ce226fc306817104820b545da847e85ab0d544dc4241937e26cc31a89b90c3e122416a835504810b5624481710ce226fc4d986351372187c4db83a513860b541aac55b13790b5616a8354874b444c70780b9137a18e44d842d589963d820b8c671137e26cc31a89b90c3e18342a882d5138618ec0b88489074e09044db91bd00d6192c1eb8577090e201c4d7837b1ed212ec4d88aef136905c6306817108fd0dbe2dd927086ab0f5c4da84bb135d05c64d98171167d0b56889857082e3154431a89b90c3e12240b8806b237a090625c84bd136a0b544d741718c6a4e0a07ec4c717ba130a024c0fd010a01246538355018200241a285a50b2a05c465680c918f64d7c95d83ef031604e4120417181fa02140248ca706aa05c41f3918f0752131a0b8c049195d03f60428049194e0d5400483450b4a165429e8cad019231ec9af83ef09ee) (ReplayFast.packedGroup 6 0x76e2dd81da8eff188451f475d8b764f3a2b4c6230ad10e061c0896488cb119460d472b81864362165c08705950b4604382d0859b021c166434b810e0d2a394c08720451b963118ce88d97188c6f246a5810e205a31cc6312035162e318858a8c6f189c71445c98b6e4a02050c6570141170e31192568af718ec8dc45698c764d1a29ecad3001114c62da85308a67146c7ad44a5848e3e3205ac12501da02d464a407389ba01ca251c30f0e25124e09a81330c9d11e641492751ecd0b3e04382ce88e3004c50082dc8857004c2b4440d805625ba077c0c501dd02d636e877501690fde065896c87af00b40158d5286ef04f429e4337826e0354365430797c606ac31885bd050a08341839043158e1f1c3e88f650e560bec11b816313e10c1e5f1855123fa1a9217ec631041a232480d832110a90a7e0098615053e412215fcdeb02ca363215ec4f709810096010802502b90a9e1538e79064239b2153c3271dcd09460179180844710d42148afa843f3b5c9e48da684071d2483587ad104a12940b6c57f0cd501ce09880e9210a32f2034c62b20a24e92031c6810b9a0c4a030c63122a9017e7bd8fe50ca101760b18e3c806f00dc9604039a0a600de7f98c22806b17542f84033843e48da00bc5d5203100562e1905c802700cc113820300260054310863b0cc61a2c02f805d006a00e4030806321ba207c40c87b71ed2005c595906322ea0cdc2a8864d0c960c841eb84890d4e0a04864403380260054101803300d206e42a88557006d01a60198880806f47f443e403380e6004c00a806100c600cc01b85cf0b9223ac4a7857b057a155419b40378066080c34580130cc61a9c03980150c4218ec32a805f00ba01840318037129e15ec85588191ed2005c8fe906312b900de02f8035006e00e40308533225e154417688a305c2378c3268d051dd63a5c15380688067080c009801500be017403080630baa16cc0194073802a004c1018037007221dc48d81b90aa2156c17e89168067005c206401583aa080c009891d0c56005444390dd10323da402f805d00c2018c2ea929f0aa247f400b906312c10056009891d0c5607542d98667002607542d982030baa085402f805d00c2018c41088190f723da400b906326562582009c203006600dc009801502da196c111891d11de221c183821525620ea40398931062248ec43088cd08b622944818149063a0a1426787288447004c00a816d04460afc3bf825100e621dc43d8377002a22021bbc20300be01740308063002e22ea128c16d0efe004c00a8223057e0944170806100be0bb401a8063117222c4462857b107e156c0848de084a3080c2228251122d0afe3bf8203006600dc44f8871112e08542e7825700e6228c139818d1129088e0b6877f002a18e4186831110e60fdc43d416d802a004c1018033006e00e44bc88f51116085495885cf04ae25cc139816d114e44bc185895711a2063618e925c82db080c34586a712f2017c02e806100c60a8417082ed002e3bea00ac203002a25e4490822702da23442228493114d00560098223002a018402f818d05420bb40d58037057e0b8474942bf806e0b8474b86791d2900560c681ab006a00dc48e801510c2042415f418d8406017c02e806100c6063448e88ef114a18e41868861119a0c74183893102921f4c3a487ad002e454a183c5cb006600e4183418d831a18e444b83771eee22521bbc2030c76017c02e806100c60c7400b869510563e3c3e981450eba22740a4883a831b188c101863b00be0174030806306ee225c18688af063a005c14786950fb620b416f87b70c9a144c0c6437780be0174030806308f2128c215883b08e2126c1bb818b0e2a06049508e8288e3018c02e80610efe089c25e857b0502228c46a82751da910ae186820300be01740308063002e11c421588c48a473da443544a391360c344584479844e398c1fbc28f0fb60b7c101831d07ed11c638a84bd10c90fde030805f00ba018c00b8623040618ec34a9347105a1edc32685130aa20cde8fe895c84471dfc009820300be01740308063122e254c47186250c760cdc44f8639061a215c45c8017051e0c743ed869505be20b441588330f6e3e3c360864f0fa60cac194871502be12f411143378efe254c48b805f00c20a8417082ed0efe089c02e8035006600dc0308857021235546e7822f0502375a183c3b909760fda0c6c55123fa239a00ac91d006a00dc00a8dd080270c1c009891d0efe245c0c68f791162094631182030c76018402f805d00c6005c1eb831d0d2a20b43db864d0a261544238418d80c2017c02e8063002e06340b688b0831b243c42783af0406052425187ad10622cac48d401380c2017c02e8063002e1dfc1018655031a004c19b863b0c4a11e4030805f00ba018c00b818d0406004c19b877f006a00e4128889d124e04241a788490af637da128c2030c761dfc32a8523113e09440b688b88a47018402f805d00c6005c41487a90f261eac8498625069e16ec5b785230492154408491fd114111e602f805d00c2018c42b8853107614341a7845b105222dc3d487930ffa0a9c23c43378efe254c45289310c5e0d3c22d88290f521e4c23c801582122182009c63906220c3400a801302ba1dfc02f805d00c2018c19b8637125221ec45c845b075e0524106831d1019)) (q (ReplayFast.packedGroup 6 0x29c44b94a0b9ade240e4818a0b1b89018e0318314950735940b28dbe950313b42264387871a0e1c7974a7b9cba38240b18da694eb3be41918e8694e3280c0b289ba94d705946be4a618752470a52bce7f149b36740b28dfe92b73a1c6d38f4d12b6382251fc5ed1e650d861f885cb21f20fd41db8360947b057c7244a3b8b9e090c2d64a2d89862632515ce6906463aca50ec1631b19282e0b28d6a940b38b470e85ed1c4d25be4b78e70940735f46d585ed1b3926ee4dd8ddc94033fb434049bb9c1a17b46ff42538152094c7e6423f847e44124c6cf4d1dae17b47af497f84964f224bec1051db525ee1d1845692b337341938de28dfb256437e49799c123a1c0af8e5c92eb37f46cd81631ca525ce7de8e688ad7172c1fa429187e200841dd856a844b0a44112496f9b120584722496d89de25524b3d03b062d25968fe824e92c716542d283ee92c30a3c166495d90ae0b324adc1650f9925668578dc302c2356a4abcec117463b042148b6c86db0db405449538b3244da4a7c5931499250e2ad855716e924b649689428f9b1f34464842f1389093e50592f4847f08fc12746e192361b8234bc5d50d2d242e48580bc928b08ac00c450b825a142a466d2bf23da2332498c9311289250e4a18db70252371a4a6d207273124c60688930928b24c406a80cd1ae108d62cd8234925b04b449648cd8a3618722a4c549119909ae13580bc928704bc09681251c2924fe67b8cf50c3901160228070926f360c0208d7e859307fc10282c8926b36bc3698eca926324c406580d31af124c66b680cf1cc924b609981271b7124ae02180d700e109ae2ab826a925307fc10282ce924f16cc310900886870a4c14a885710e20d0a492ca510852296a490ceef064e39fa48ec047072a01c245ac55b0aa62a32117c22f11690106020897c92371b9c65e49198c260504240491790520b72489c5950b4a0fca36fc4010da61b7c1c0490fa45a1cbc1b8434d88b60d32485c1d5086a10bc5a945779ace15da481c16102be357a05ac407016924061c183ff016923fe7a68da7079a3cf202ec05d1af9160e10388168a5b160c2964873873a115a396d00309721cb23edc8730fb518ce2da87b90f020f3c79385ee8a5718cc8bc442b861e40321b1c13f01ce10aa1afc36310910a7e30c829e8027010c00941c183360702130c0f1071e252c38a812a84770fac8f141998332098402283a10a563f1c11d883706bd23f6043912a91f306ac861909920d923d625c84b091df165434048eb8fe20572473ce6d1de6138c77748e39b4639640b18e0491bb011416d48db8f76139a0fec04503fa01c246ac62f1f564f8a468c62f0c662b5a466d2191e9d232621a842713b51f3650189c90852275a030c0610f9a3e1a45ac5211119225e111916d164d088e1118aeb085e2b92383ce3d1caa17b472f4307957a299c1838b128a93138426f8f48821304242a444a19f1e40940a491e10942163c44b45f9810e0a4418687068aff15fc2fc849e911b054c51e915115122a1431d888d150e18842be831d08de29841418b251dc21764466488d950a232453a8153147a26348a88a8914c21114516888d14d612e445a48c982a628f44c6915115120c740c088d10ea63da446448d182a628f48a88a89063a0cac16f82e11f9628b2466d37b150123268a88a89119240d44668a6b150213343a88a56919b45d454248c98e920c74464488d911a23260a98a3c918b1df4043806b04020b04166488d88b60c740a4888d10562a149608a8285fb0a1417e43318c4a0cc2165c6230f621edc292864d03420b7c16548bb88b60ebc1a7906d116e22e43e784dd0f060f3a45cc34f212241b2158c0f30562151a1e5c5d5041a09d418e93390df247243f583ca916301b48984813850a204a457c31d1ffe3e448be48a395762b543198bde91430ae40e0456f842e15ba447c02b019a415a095c12b092a421491647c1819e4dfa348c63b09961a423adc4cd111d1d462318e468b0b40142c4443b81a6193c32584930875160e2c28583157d06460c884cb0ea11d2626581910d2a40fc3d6916e84ff0a3c1654191899620c43e091750322228c13f896301122ee213fc83109961d2413f87c122ea1d6c0c0832d04e600cc45048a782921f4a452c60505ed228e50b8faf13b922867d78b00913f3ebc57f41918bb2064237cc20d0baa09d437c939a81230244a00400380062e4a44ec7f110f9202e7d393608bf70c747ff882b1f1e1aec33485fb101522560158031075e16d47ca88949137061c0c4807091330d1c6ea48978c0a0bea44ac45b0391222e15790a9046d055e09581311b79004e00981568633004c18c42c780260b1a0cac01303291e160098784910f004c7c1488180262a9a1acc01306b121f60098a0090f7004c7ba4877802628aa40dc013103521ce0098adc90e3004c9cf486580263ec2430c01326911e7e009879e90af004c70c4855802641c2429c01325bd213e00992e09093004c881483f8026432a41dc01321011f7e00987de906f004c80e482980263f1240bc0131f7d00a6009802880e3004c038408980260222406c12902350d3626d834c80e70e3c03945498c6215223fbc5bb0fed16262d8858883ef021c0fb47fd8b7a4cfa077c15f01dd1f6e330908e8ccb146c33242498c5e09223e8c5bb2161) (ReplayFast.packedGroup 6 0xd8406d40eb813e19e434e809f0006029c1888d3323260914187824b0cf219fc33e92af003209cc075815b1ff6377c0ae8f331cfe37fc7778e9f1ea2148452682a9134505764858041044606344ab415b874e45641c3853681d7000c04f867f255e196c9d1817904be097405d83b708e1012602483f481b723fc1ec883d1391027e04f8003255e29a2053c573269e419424d409f8032000c04f897f098e454435592af1e9a369c3e6815b02860aca020c04112b610bc5ab409f8032000c04f80db2166098c05d9151014e03ac26183f1219a1aac0adca751e5103ae1dc90391f820c5a04fc0190006027c07590d3240a05da075d21107e2489c83a8271073e07e441d8178813f130c1dc903910f20c52024c3b71a01006600183a3258a02fc31481788007006402486790006185c28d8519013e130c96d887a813f00640248679000616947b984c280930064001809f0c5a0e8c9919217001200c431480491aa232c46518cd30f460e3401e81271935027e00183a7259e15d40c58d02808310d44ad4003800605048de804080bb37bc6c881631c99015e02e8ddc800701041d391bd00d615e402b8e210032000c04f84c70982196c33e867f08c612ac0ac8c35090e0e1c1a18545047e14da04fc041074e46f4035857900ae388400c8003013e196c33e8b9f23861fc40ae8359060248e204fc4c302b6027a054c5970b520fca04fc5c709860f5c32f83b902aa05642a288710b5a14cc10b9224800725b4020801900060e9c9a791bd015201ac94783ed07be15e4261865b0bc61c3a001c041074e4c8c8de80030286048c7198e691b9a39b46ba8e171c5e32f40f8803d013e1bb41e4888f116210cc075400380820e9c8de806b0af2050c991825111620a6c1bd90bb013e03ac21a84290006242a14dc019090e118c260425180820e9c8de814326460f2485d809e845b03744bd41eb82ca3612066ca6b1bb9027e0f5822d1cd235d4066809e845b08b470e8d7d11de38f2116c22d064e36144778e40845b0c9c70f41eb925a24c4075809f110213840c287010e061b9c84181eb12b237720f5ccbd1c261f046b240eb9b3a389c73f8ecd0e0e395204fcdcd1aea38cc5308e168083006402083a326da05e4020896d095200641d1934f08ae0f841f283c90936050c091805722ce0fec9b69323242e1054209822d0536027c0f583550cb62e7c2078301164603ac1288a8306ca4c2c3768775153e0e040b28d9684a3094470b435587c20ef41f284c30cbe1e140ad8a87081d07ae48182511ac1027e1278edb1c5a3a2c70680d1013d01060208019269e07ac054d1e3015213020f5c01906aa19e4263404192da28141e18041240a25ca0f4d2bb0e1901069a7801907d600f40938041101626ec0168cbd0dda1b9c51f81e901a209dc4904041824e4d3c00c83eb007a130c51f928f00624d5486789bb197a1bb437381e901a2010449081eb1d49248651586b8878725b41aaca8f269e42cc5018a0512e60f0c9aa89bb14e20d5473784e105423b34699892092db25b400c43d7890e118c26143659bf605946cc40a98152020c7b9425187ae00f46ba8dcd1d1639a473e8125197a07cc066836483d33b3476d80d307221ae412881e903ea3a447548eb30572093495b404183e617b402090571e860e3451f83eb26d128ae00d838d1ea123be38380f126161ba484183f7079225ec22680dd07f628aa383c0f126161ba4841827525790f0e4b987070786281409380f102361ba484188ef25790f0e502812712e203c408d84350785298665e907d26fd28ee078930a945b0d841f84a2b99f236ba4c6c87d05ad221e4438f9692e3032c4b843cb8b6a0f2a450c1252465119610088a0877b0ef423247b58b6a1ed249dc6351275114687e8450881b032c20641698cae05a24adcbab08522dca477c2751d99220685a8ed88e1f3f3438740198a6a00640a191bd09360e8c4c6480b827a464c188810a8def182c47743c3a0fa0fda00cce3f00310e1e88a9369090d064e0738454803305d400c816f0a6a0f0a02dc02506f9006600c819300b606ce9a791e280b700647cd819326aa14d49a7844d2166256a00cd3550a6a4d3c00c807f23c610647dc824300b6196c87c8a3b0752388407d898d09520fa4208848680b74d3c20c822723c6382477c8ed71d4607c415490b31a9638246a48e8700b628b425483e307d210441c3405b9c42147471581b301da1bdc9854019a69e00640bc81410936016c0378880803314d400c90f91c4212a44c64019a6aa14d400c83fb1015006629a84a9003205048de8a2c80334d5429a883d1d0e369c00c8ed69017369c7048db51c56202c65e49f3854e28ac76249378cb60c3c49b49d78b4a167420f493794c2057204fccbd005a1ba4376908304ee09d4193809f126d27564eb89f313c2132c4ea49f3899213344ff49d79412275c26789f2947f3d0451f8ec8953f37e41c08dfa947701fc20c830f02b9006613a8327003236c2387ca3b0e1d2a3e7a7920b1db10d8687c839f06c2377a4a1c943151d2a76800900500692a6e92285f2952b16c42db888c95233a1c6d381611cb92a3e5c08b78870f38247af8e871dae36d47158f5d1e8a0e1c06880b49517032406a8dae9513478c0b94a87842e0c5a45ac8b511192a1606680cf1d990afe15f8e7494e3))) (q (q (ReplayFast.packedGroup 6 0x6ce0d98e3f06c106ce5348175263e019434e8153003606cc12d8bf5261e4d3c2278a5700823fe20d9c17500fe054c00d80650e922fd40d9930e82bb019408b8a0a81c725e425e935e8127006c0328bf50972024c28384b101c620f2049d193261d01763f4832100b9006e40181170d6a006c0ae818700ca3b947118deb012632f4378878f1e36136c07284f109ea121478b8f11106e160c247415d8d6a1b7c00dc803022e24b435a806502ba0afc8d380e11e360afc26b8e751c4637ac74d8eb7047600f465e81ed1e223c2437680d300351b7e957836089670afc78d8deb1cea135c7118cbd23c608ec75b86ed07923c242598f110eee0e24069843e82bb1b7c0ae90d31dc905760ae8e6c8d6b200c0328ee50d6a3b0a36fd0b71cd91ad61908f008beb3adc15f45ab959e1ad43e144b39e3a1384788449f82520202159c2b31d990fb658d84cf15fd0f1620f88a906850c2630686130c2e17d2159cecb1b5e3b2436f8e3c85172cfc98784810c26185c0ce425b82a605d4122c025048909461f68efc825f09447918886812704bc049419d82a6069a049c1291b75019629a82b301260acc14583091fa64c7c032819d062a19cc7b683c50b4a11a4231865f02f2010c163419da7d2024e27e930e80cb0acc1458fd31eda16942d58599260e118c69584b3093e0654033806505da202c12d809305a6067416c480ba2a20acc14593070d4e3db42d28d2b08d2118c1e2865f0ce60b1a145c28b05651fe6014883f167519c6242804710910ace159853488e336243fc8e4485ff381c7a984731e750ace15982bd8312061c27e880b09010ace0ba91510d5a0acc27c81531025010644b831d00810ace29a82bd0a06464c15993e927221bf40a987f105fd05de95d817685ff19cc49b8312856705d49d19391057a140c24c849700fe0bfc15991a502a620a40128470856705e415992ba85ff0af42818499092e0bfc33891a5122d19c617f82d681bb03743384813a746204a324c64911ad204e3f888708ce3104c40942bda2a21ab4277883b0ce20af49af8d2b10f605ca338c1530ce122065a88b4d24ba2d4a338d1510d5a13bc35386710cb6220424081170c36185c26387f121a1220615e883ba2a220ea43dc07f02a621c6011884890a734bc663483b8d5a12f4353480382a60c521b0d19d05ad09be1d48802815300941be83971fb602a4137848a808301041b041178232045c8c9906e906f0e3c24a4813872e1152405c61b0e19200e10c85cd129e254c2d646e18dc222823fcc1631bcd1fa66f18e4102c636123c2c3b50f091f6e0b18e008f7b18ec1708285063a281c90647bb8d5a3e6206dc42f09d21ef43dd902501b51f064588eba8f471db446d4785884a41123adc4db0d591d3e6f48f488e9b3f9400a4749804a23744c6470fa3fa2f32386c2dd05ae2e54414416b897205aa383c3ab20891c0e2ad888c8d8f155c8fd466b84ea194e10693eb0e4241047b288028c1304cc9de45c1a6aa38f2088c83d02222a4208ec4cf0a721eb4418811c8b5316dc13a80170e7215440d644a189424faa257c5dd095d15f622281d48a7f43cc0df44af8292083e1d884cf041d129e93585f3011a0eac7e444a1a05e402a218cab51d5e297a0b0ce751b1a058472443fd8c56188458743698ba6155c26c853f03960d9c257420f8836129c2504203829207962be831d04061fe47ef8536839b18ec2d441378a1e194c2d986210aae18f461189271042207c3ec87b90f6e136429f85ef037e192c0f2836908620ff409b86c70f961c6c10781cc8b5317742fd459784164caa2bfc7b90af31d342f745758c4e49e229bc8a50e9d087e13a821e8427084c933900a8a67182441b452d876a1f6a28cc6210b6617543c644e79942331a26bcdeb147a39d2263c6fd0cf215da255d0b91cd112a6187822889430c74976903e85270c5418b8293036a0b3a1e0c6170781106603f8937083109169d182448783186442983c087db3af41908ede84a70fb412980ae87db0fb4387449f8cbe16642d083b927a9122e00483451225115e30c858705a110ce036806508a9107e20f85490829107e2a48e8283fb0e840fe44159d12137473f440f89ae3b0a1fcc95f01710ace294822883834adc0e0928a85531f3415940e381c6478a020c04105510f5e0ef82da8787021c8f742b18ba60ac21dec91b0e010e9e31d92490c990e1e311864c867b0a1419e437b8cb2204a1b2c48b0eb50d860208c2e868317041a04359842e00a21aac1b50ef90d0e7438f5509be3d72193c6d9159d020e95d80ad228e020c20f40a981520fe40d343019bda392c0b18d8e856723244e542a99716109c5e1426b899609aa14dc63b063a0a147638f6e84d7116c29642638286417a128c5a510a63dca048c1490121091644e82d6847f19ac2bf8668847b139c111c18113c507ae0a288ae82db15f418e84cb0e92106c415849f0d7605b20c6c31d136103ae81386691032410406dcf690fd1027e3b687ba8033128418e882b0e91000e0018019255e454428a85170d5a2b3c6698ccd04d5006607585e501d6027c32d801900064abc0c686ad014e092c188923b2326036a0c6c0eb013e196c001867f014e08f491d831f098105760f58de282b716c494240eb813e006400192af01d6029c1258311232645443568a2d01b7) (ReplayFast.packedGroup 6 0xd7a040c62f117501fe1d1845080630e14487401d8c5e22e2004d2d301aa007497d8d4500fe00c481686af0062145428d83a901ea48140e1800880634b740184009803a00241a284d108c900c600e8ccf010a037c06a934f227200c403883a301aa145c28a801d22721c7c6a2824502e500c6004801d0e3e35141c68031024604f40a18c9f19fe32bc07681f5010103be0c089ec81bf007406a85170a2a037c0b98ccf1a7a137c6a140dfa5f600746a240d5803a035437b80df09f24b4a06fc01d00120d144b185170a2a15c46988d431a8a037c1e68c7126be323c4eb84050a7a145428b8bad1762155c5d740df8a2e14544a18b7701e62dfa06ac07f003a145c28a85711a8a0c2445e86a680ff352400ed2dd01aa037c00e822f19c1007667080d501be0ea403f801d027603bc846848b0981037e25a8d1101aa01fc00e931701aa01fc25892fb0216007407e867901bd03f635780dfa60a044405e40d581aa037c2ca860b0d06007466840df80fe037c08580d5003a19e414b848f01ea46ba06fc0d501be19e41d48115115203f206fd2fb01bd045608592fb003a2abc36c8d0f003a4bec0858aaf0db24bfc06a410b80fe007430b93230732121a077c07f0b4a185c08a40d580fe0074077829701aa12ca077c0d501de03f697d807f0bb6169c2ca8259025903be03f801d25f6037c06a851505da1aa407782c5239503be2ce80d50b2a169c12b896681bf01fc00e825b19a60c0c6a68d511a82137c36c40d5803a01fc30b92d101f901fe03f80d5003a06ca06ac07f003a03bc08583a901be057400e80d500fd037e1d486190a2a146c06f9215059a071c67280d506b9042e077801d05a103be03f801d01de0ea433c81cf25f6057c00483450b2a146c07a912d0215073e33c83a90b1a22a4902848e81df01fc2ce80ef25f6073c3509330839f057c67040ef82fa00742ce85150a2e182c2c681cf25f61abc34d862d091e12dc0ea9241091217646a8931504420f042aa8bfe80ff007403f80ef040a0c6c429823b0752161c22b8d3f0752115c28a8517045e098c55781731a1d0b463578d10840b185c4228327104d04466a68cd309be3502077c07f0a2a146c8cb811125f61864168851708823e3445492bb09ce03bc67289a3134a26a42aa8d0e81df08147f180ee888300741d481cf0d5e096a088c01d00fe092c45492bb13ae11044aa81108883185c422844108fd01fe2d3859525f60c6c03f825902bb0574096407fa5f60c6c03f815d075208ee11d84b5803a1aba03fd2fb00fe186418d82cd19ca0d763e18d0e80ff0c6c97d823b003a01fc0ae83a90d5d01fe18d92fb0c320b4403f84e719b101fe03f8528864f0e6c23f431b8476007433c86a9003a3a3a11dd2fb003a096c11d835d2619096e1938d4d1a721384669422f875225020e7c01d047506ce07287e682bb186428a851b04b6071a077ccc7192603ba096c22f19d5035690980f50b21007606a84f31a2204b433e80d5003a04b208ad1e9096900762798d1109ea13cc00e8115120e4b5208ac2ed25a9007668881cf003a045496a412d81aa13b4279858281ab002428a851725a613bc06a848b025a06cc422815d1aa106ce27784f11a2221bc96a415d9a7231d429e83cd0c210446088930c825b035496984ef09e20d742fe40d581aa4b4c2778d1081ab0354969410b8c320b3c2d540d589de13c406a886f02164b5206ac61901aa25fc12584bd02ba0c6a06ac4ef09e2146c06a81b325a9035627880d5257605e206ac4ef0a2e14542b8862d00120d1440e84f101aa145c28a8571001200c41a286170c32182c1138cd3194624fc6a8885919c604b40f7895104f5160e00483450f8a2b3c184c5150a2e22fc2c1415f8612057a12dc25b059903be0048cc71a1a325c65b8c8508e603ba33ec4b119c1185618e89be8c23250c5bb45db9976176a2fed2fb261914a62d392d90a51160e28a8517118114a68d287fe8967122c30583c1098912c610291ae85db0aec176448f8a2a145c2b8862d260a0752232c5a70a2a165412b86ff1119057e2d3859504ae00241a2851502bd0c2600483450c2e184428a860b04020ae4466422f801214546348cdb045e343a176c5a70b2a4b64491425b80120d142ca851b040244b206ac0851996035466242459a8634c42708cce821704f4070824b0215043e239810e847724241d488a8836709342324173983a02f20afc8590d6e22320aec929218904466698ca302be059465f90d318e9024e43c84c080cb367c3ed8e5680b3185407c8b228037006c02c813f00ca2e548d281531052044404980651e36044602c801b0bfa04fc5ca91a5105213c4240861b05b9024e049806280b30164032815d0222006c0ae806502e634cc8d281b30286125c41490fd0127183c16e405982e6196c00d815d028608ec24b84b9097a4694176815300b206cc049867f0cfa0c4c1d4884f0b4606740ba409380ca006c049815c8477006c699815c83674d7c544417380ca054c18a8f1b0036054c18a815d00ca024e8d28d3504c6464c04984ed1a65024e78884b301263b0a0aec48106124c3c032815302ba204c505415d82ea045e03f80e382a64c3c0118670812717b478f401b8366006c032815306c213c478d852900c5006e0d98153012609140d98117003601940b980e302b9)) (q (ReplayFast.packedGroup 6 0x35f202bce1d00aa36bc01f8e69000e035c4958319073e3b2c76482c30e5e28ea02ac03f016205e2023c3e109810116005812709c60e3c08f908501d100fe01f8ed88087006c510403f9c3a001c02b8ed10282011471e80f1007e36bc02180d900260c640388ecd1d960e7c76482c30ed21bc4090403f8162011402b8ed1007e0e8c1cf8399056500fe70e80451c7a015c7688141000e002c01f80710c5203047668405235a1b6c3758cbd021900fe0228e1d1c7a03c4005804700aa3b2c203805b0dda00fc90a8eb280b71b743ba93610da60e046be8ecd06fe3b22022c35102de36bc0228ecd080a2a2c02b8ed11c3a001c09280ed12023b2c0238399243a35f48dd9360808b05bc02b8ed10282001c07383a30089015e70e800b00ae38f40b78daf00b604e46ee8cbd00e61bb476686dd0e5601b46be405b80ae38f4956805a80af387400580671d9a3874078922d0dd21b8c07381450912002c909829700ae377411c8ed7219201ae1f0887280cf1374130405b82de36bc70e80070016377407680731d9a039c02d8045808a099a003c00b00ce01ac0c58006815f0f8c766403f901a3872003c00705be27ca003c06b00ce01bc7598829040208247548e911db6063c0878e69067e0dac1de80071d9600fc1e48ed707d63b244be833306a61dbc38d8708807f3b34104836b04023a44033806f00d620a475481e100ce478c71e83df01a600bc01f86b90dae1b4c27340079d66043c73483bd1d9a034c104833f06d60804748802f00ce01bc03588291d5200fc0f083df0d8a001c08293691db63a4476481af044e02ba082ceb30402082419f8ed71db612ac1f5810489573acc104833f06d60804748802f00ce01bc03588291d5200fc0878e69077a3b3406981e107be1b14003932d0542006c64e83e389c23b621efc1271c390ef619f806f001613421bfc00b07c50dae76d800b07220e3476683e31d910cfe759810f06d60cfc76c436b9cd203342558fc31d850cfe759810f1cd235f406582011d2200bc033806f00d620a4754803f04123b6c0f0836b067e3b421b5c1350726137c64e433f80de01ac005849a821f002c07a410da646377202bc00b09a2015a02dcddd06fe0e8c1ce83971da23b248648ecb02620ccc203836b0ee61b8c086847f021d002e70e800b1dae016c76684ed0221095e18c8eca80b7002c76b805b0222464c0438cf7040a4cba02dc00b1cd2034c09384db1bba016c0668253877a061202dcddd001639a406984db067e3b449bc8e3d00163b5c76c8e6901a6109409384db19ee32f437686e70eee1b7438081851d860db4765839900b641e46d7405ba5764d7c06b88f30b9e090c88d801b07be094c33682570bc6016a1b6c9010a2a4d4219fc00b084a351a005c4db0a123b340058e3d01e23b5c2788ed1071e4bdc91686e90dda420c37a86dd067e3774864836d1afa4dd41f5807d26d224d21b6c0f1150a01d40b19329029e39bc11382ef05420c4c761433f99ee091609c8119010e0912010c021067e0db228acdaf07924d7a282d1a119790d469568ddc80173b5c9568ddd00163b242848ecd09e23b64768838f02de36bc54580b5197a3b2c37693690eee0f247ea400b868a4ab400590c909e23b5a005c16f0a123b3428a85050712136c6d78a8b08721e2c3c4876b0dae002c1a8451582de36bc2028ed88a0b0f241e685048a1313d476b4505959235f2273d35f1b5d01b603684d1a42e3b5a25bc4f10909124e08885048657155c2a98b3285cb124c172832a896b0ebc050820b27b912ce40f879310421e04849845b0b7e18ac1a7906d1ece09246d6917b08ea07bc1c8860288f711ec245c48b02a62c22245d15117b21ab424541ff879607fa245c31d09162adc48a831b01123cac4008bc889170a8424544b19fca1fda247c5b704ea105e39387b9082d122e00d89e48907178c0ef854d0a9e0f5c104839b0fbe04fc40b80d904cd103613a840d22a2294a206c275130609d40a98a33003621d418d8a4b095e022452341ff8baa16dc10686f904ea1f4c2e483290be60cb40f68391026610320e0c1c1256e07fc49c447f8542006a01bc621006d119608885028033132c00c445788b6132c3d144518a1a156c3f044438d5a3aba220c13912c110ee4d789cd13320a6c4e844178b92068449d435984360d621d2c6212539057e2a88557074904460a981110972057a1f4caa11d5e290a1e1cf6b25810f062ad87d0860b17d426b417394de3abc5604111822205cc18243a98892237a049c15313610026004809280b3002402c419d801206721bbc0092141094e004825286bf0024791435580120d521aec0090785069e00481a6833300240cc432780122c8a18fc00911890c6e0048878861300241bb42ed8012120a163c009058d022e004808a85a300243be42c580124342160c0091d4d098e004831e800b0024002425d8012097212dc0092385096600482c084af002420b4245801248f211dc009241d08be0049230844300241f4420580123f420e7c0090b59071e004861c836716cc77b41738892110c46f415f902605d20aeca770efd051e403843a8277002433089a0825b051c21e4129829214da091c53f022b18f42e98b6482234e44284410ba00e224207ec5d50bba276a06fc00113e101fe27c807e81ab04a44994085a5b6) (q (ReplayFast.packedGroup 6 0x27c4512841508f61ab43d2868713fd105606f900c87bf4b0481a8a16877b1ab4757801a876f3abc1b191f886ff0c6c00d4369a3f2006a19bc0a10f2a092218cc62f086e11d213fc651180204120d8c1b10f3908ee5768445155108be311855b0b6218ec417882d21261ee43db92510a4a3bdc01a8ecf070e0e2c0d48336840b063c1ae41bb8c1e1c32090c2e9037609fa077c0ef0242006c0da412181de0db409081b5a2a227c2090c5cb0cb604841b491f9062212ec25e86ad223e179c10a8e1b045e0edc1dd8953256206d411d80870cb6069c10284c711860c621b4c121010e0da4186800d0d5a40ec2d18fce86d3048432d85350d46299c5f9831b06ba119c1b4817d01990da614782750b6e1e9c7e5917105be2fac34b86c68243021c87e8eaf0916060434e8a6704ea001c2b980a71fb23a0c20a8089129903be1b685cb0d1617541b4848b0d5a03bc0908eaf25561e6411184cb0d2220bc415883110661c9c3dc8f8f0d7e1b041bf81810032036c274878515f10dfe4c38851002626ca090c0ef0d161ab4090837f17ea088a1bfc63b0d161ab424585d50d2220b439a87b706fe006c4ce842d0aa2156c4f386351ff645cc0d091f313650486077863b0d161ab424582270b6e09d40038573014e41847ec83430976088c2658121084a239c17084a681df1a2c356848b01de299475783de81df17541de8b0f063a4ce43a980ef27f90ef62e592ab07bd0da61b683691f420f7c1b684bd06d243e47d085cb085609d4022801b08460ef454c442b86da0da47d0843108560dfa218c36d06d23e841de84a686d30db425e8369077a10c4251846123f2129e00d899c894712f42ea85cb0cb616dc13a804515322e7c1ae8467051e3f2c8b880cd05be02e40be86c688c3261c51b87a7173e295425782228863172c02a8b0f23f2011453243bd877a0a841ef43bd877a0a8400d82e10c4e15ec1f1c5570aa21f721dec2a1063a006c4d94369897a172c47e8369077a0f8c00d8423897a172c47e899d0c4e0b8431d85d523be2a54942855b13cd0f8e25e85cb11fa0f7a1dec275097a172c47e801b23be261a1b4c4bd0b9623f4251836904ea0dfa1b4c4bd0b9623f41de882f07be4b0400d8368877b12f42e588fd0e261754251837f0f72123c10583bd07bf006c4f643bd8b6e175439c801b265627a21bfc01b130d0db60a98ae7047b08f48a88b62821b1754086423d847a0db42a8837f23fa2d6a1bfc23d06da2d7c2ab8b5c86db2d7c3db863b063a10b45528b5f0c761a2c5ae9001037220bc5b087b9002e29241b5d1f91d5e09ee1b186ac847b2d7c31d831d105a40d47ff8b5b0bba3ebc5a541358c4618ec18e828505c21ef414d9341140e101c09a8753100e06a4194842d01a2158413d422388c2088c5e98bcf0b66054c58385d5047a208440c87b91ed20d0418e8a5f206a08549958bcc847b0db4111cbd1021f45445ea8153160e0c740878a5f122210c4417882b10661c9c3dc8f8f0d82004c5e7410f821e0c441bf410f82a62c1c111823d17a61c4c5e5810f14be47e455a8bd105c245445ea831d0ad22f3a087cbd1179e08f45e9836b0b962d6413a810f17aa054c583820d04461c4c5e586230d9618dc92d81a1156a203c13f82df037e108a1b5c223047a2f4c3898bcb0d122f4404386371569043e11e8bd30446054c5838bcf0796043c5ac423d82a62c1c5e7823d17aa0c7401b8bd0847b198c1f1422397a211840a98b07063a10c441588310d761afc8bf8bd307be122c111836b0479088e0a983bd09162c1c18e80891722133425382232329129e0a98b07063a10c441986c109c61ef455a8483a3063f2a218c63b077a3ffa1efc4bd16b2054c583863b105a1edc5e7836307960f7c216843088c345445ea4423a4be2f32203c285063a108c84f43e3a7221a721efc5510aae1c3a1dec5d90bba2f347d78b9086ff006c4f1436d97a645fc5e8436b899a02245c84369863a054c4d9436389e613dc2778464847714cc11d40738bd201ca1acc5e909050d4e2f4835886a317a41b1412f8bd204ba19fc5e90ff10cce2f4889a863317a44ae43058bd225aa14fc5e9053d0b1e2f482c6832b17a40ca40898bd20222159c5e910f909b62f4887684c317a440d42578bd2219211cc5e910c108762f4879e841317a442b42018bd221520ffc5e9109d06be2f49058831f17a441f40298bd200a2038c5e900e105061828f1a827b13b478d41378bae04da090c5d51535027e04f84e4821f172c02240578b76015a086d3390fd6005a082c5d71e0d03a62648f9c81bb052410e40cd91d605d2058c4611fdd02be2aa851305be1a92039c08710ae071a02dc3690fae1fbc05f805b0e72082c136406d8b8e3f9a02dc50f0ba6155c1b487d50fae1f8c3f783ab0f91015e22d83af2201015600d89a8808b17542db8275041a4ce437c87eb094d00fe0f881f50be1004e2ea831d03fe4062005d2eb023d001e00580551b5e004c76680dd000e1212009c0071da200fc73480451c39001e01f8e6900ae02bc01f80551b5e001c009814313e5015e02a8daf000e015c766801302863acc01f8e6906463b1202bc03f1cd2387409380551b5e001c06980571bba3b6476283231d66050c65e86ed0dce1ddc3808185019a035c1b6825680af3b642e0813d007e39a470e805712e2) (ReplayFast.packedGroup 6 0x1f4c17a8381034601ec146801080a7189c18e82e10af500be27a8110803b007402b802f031a3ddc187801b1442286c92a8994803b007402b85cb005e178c14f9170805f00bc0294057805e014c051805700ee16e4034801b13c101a61d88fb3028a01a203bc01b144d015e09d801c805f006c051851d11a200744d68a210b6200bc51386671042424c3dc805700ee265404093710342173c2d882ef062a08543d3825513c209cc05540819442156c51240778b62199c41087270ff9015e4d680a30a3a234400e8a21005e16c424e8a270cce208439384c300ae173c3fe899480af007428e80a311a216c433388192082282432889e1076a20843dc8057016e0d141f78425102201867d78a1a80af15442a99167143500be0178029132900be17e92550aa21c8a00ec0a3003a00bc029c01b138500be0dd834f075e014c0c6821900ae1eac3d487ad0f26208c03088d3005e289a02bc05304322aac0dd402f861e17349ee401d836e063400e852100ae1e440178b6313a2018622d852a805f015c3c8877b036e0074290818d0352147c017828500a6089c31883af0146116c8bd852b023211d41e780cf072621b436290832652026403b91c680af028c0c6801d00c241049f1814d02962364029886d20824f8c0a2845b075e06dc290818d034a147c01781a1044e18c4040805708ea0e443ca878122f6033c99486d514421d7c35985530a62075a040c48900bd01867b2904116c62744303858f1125017e0cf817b017619c200ec01d0b1e017c820806116c6224c4e8406180be00742c78581031a0a140298227036e18c405190410a1a195c22d834f01021d7483681db11b21c7418c87cf0c861e0c3cb83cf0232033c0d8883680bf06343e3805f20da028a00ec01d08b6028a00ec01d031a1f1c02f906d13e239dc77f860680bf1cc41428b63123e274200ec18d1eca181c4e8818d1eca181c0db850d0cae0ebc2dd903113e20d3c040906d03b622dc00e87cf07261e0c1e780cf0bd6100c0964053836e0634318851d0a1a195c0e9830708b6014c47d88f714a62bdc2de81ab050a0834084806101f6430c37d823703e6025402f809b020e1b54157858b0e321cdc398814b21261c7429383490d66053c36640fb850a06ac22d86310e4a1cd41bd82ab0c8a2e3a04ac109041a0a140d585bd08b618c436486b90daa1c5c04a810301f608dc39287210f620dec7b282fb029a053c293819706921ac20a7c53b03a103ee084805f013502561068285035616f4318858b1116053404d406188b60e4c1c6831880bf01d41d980fa80a714740e98307036e063402f84db00c21af404a886d00a502560f981f509d6270a029c8410f9e1e5c12481030c6204642dd83af069e1e0c1e7845b035600741c981db012a1d7403a802b0f8e22dc35e850d2452014c3798779033a10f42f688f9041a053a030c01b1329017e2a8806114fe017c52e91670d8501862dd81ab0102018459641d3831a006c4f889d1132a06ac825875c836f06ec0c681b70146116c3e884790c620ebc1b780cf086a3d9c3e3904127c61f3c3cb834f0a5610a40e9932904fa1b420e9c0a308b606347b387cf0f2e1fec0db81d30f8e195c12481ff0c62143431c86470e3907fe0d58601054a170a0ebc3710a21074e32b845b0fa21fec31883af06de033c21a838f1ece1f1c82093e30f9e1e5c1248119069e14ac08180750852225428684950f361e743b890830132075c38e828703a60dc438586b1121a3ebc4b441d39ece1f1c2d881d283af3d9c24a87a10f8e16c432081d38ba61d9411583c6836f028c0db81bb803627420dbcf670f9e1e5c23b8248833b41049f183af0cae100c0a7820d2061063600d89ac8233116c1a78249026211d2030c20d050a0d3c42088f900c21f1c19084be81f7116c1068285249a0bea06dd18706c617e2051c01b13e1027631286270c462ae2042c097043d01fe16f836080b30d7400d40498ab610b2014c0a30052403402484f9167e0032024c0a300520034307860d097a1c4c3b180db076e02242e68465092e126402480a500e2054c0ba80250046121c67d837d046a4f1c14e81d704aa080416c402981b6028c25e85cd0cb60c3c014807f031a009419382c101f601642838673058d016603f85cd0cb608540e7818d061e00a419380fb00b20b0401180a30112112c2248119033a0a2c042809d03fe095c0eb82d8831b036c0ba41198486088203fc02901b6028c1db80890b4205d408c83a9089612640dd807e823312f42e6850707ea19cc05284188053028c25e85cd07722fd425684690ce6186c2358353005225dc13081b70ade413c0e9939481b7028c1db80db21fa183c04e81890e19036e05183b70579028e1ad808923be0ef423d8b9f13aa0464051817d2426064c0c686791e4a11ec18e89b501b626c20c6cf2b1e9e10bc0c6411988da251a051c3bd06b602248ef80a308f62e7c4ea8443049a19e40018e890a9210cc1f081191c160c744d9424d88f6000c3568342814702241de8b9f13aa1ab47954029814609340cf802886b702241ad836b00350d6e4f88423097a105418789c30cb20c444d68a250002426c98390f90c1e27fc509845b0a1a156c2ba863d06b5108e20a8311135a289417089e108f61ab421789f10e2a000c7798f49172a469422a441593c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc94082411988f60eb42eb83c90e2618cc26087bf1131026604c89ec813702044c9409981321c4c507850d144a19541d685d70b6a0d3c04d83d3011a02040498993105e17343dc87cb0be6082c570409b82321dea04cca2509720d8c4fd89ed1f3214e42588a0e80ff017c07d80b7079201fc04d8099027612e41b18f4f1f32053c26790a313e9026604d8713013204b404080930b0a0532096c65b075a16d40b88081012620bc3c087b907aa162478c808d111a09cc13740998e2602641148081063a490c4464099810e026204dc0691f3204b203fc05f0f7611ec07d807f13ce0d94509407f9aee3c544f885230fd5017e03f805f0ce61a7203fc05f01f602dc03f8635013604b650990a313e1026e31a80870102024c04c882f02e21ee418785891119026618e924313ce11144d1407f80be18d430f80fb0bae02dc2da8a0f13da28941a78093056220bc2bf8a1680bf03ec05b83c9013219fc33c805f025a12e403f89fb013628942678f4e825b017c04c867901f602dc1e4844d08f61a7451286551a6e04b202fc0990cfe0f240a5805f00ff2a0496b811080bf02640a5867923fe12e407d83ad0bae02dc7a7814f214606344ff8a130c661cdc3ac87ab2802051402f84f102e9017e088817d00be265413a807f065d017e11391731e1e270c8f981a100bd063685183ad0bae024c08e882f0c6627d20a7c223099e27c20a5c0990cf203ec05b83c9089a11ec69d8d370136000c3a7871513e204b604984cd029620ba059c081130d026e33c869c813303ec2eb80b7079200cc226809922a2026c356868121f2173450989950d3209d41a2812c81371a2c3568f4c813300cc8a88a250d5a020434085cd132500ce07d80b70066026451280690d3902661d685d70b6a1a2c0408093132620bc41585cd06d612a43c087870f723e3c02a89bf1e3217bc142831d24d609e42a882f7042205148fe824f0f6a02647e986d113f61b5c26780b3081500ce07d85d7016e16d4019814f0d16024c417882d0fb21ee439a8f190bde09dc13c85510aae159404d818d06d6065c8fe89a4832f18ec31382e1050a1ef422288af0a160ab20c6c093105e1ee40408579131d053e1d685d70b6a01a434090f90b9a053c34e8994829f196410684510d3a284a019c0fb016e00cc034814f0d3a270a0a7c0690d02164c87c830d029e063434f8a12831b18dc34d89ac829f1a042e685930d362652019c5d70b6a0204049882f0f723c642f782730aa2155c0a789810066263a0a7c4a9035905364dc84a91119052e1d685d70b6a1e043c387b90f960f5485e8945020904ee2268a81005d04b61e488ff27923b32084c989010227fa07dc9dd22a2278407d91510212277c4f0863b01260dac416899b0f6e04b4170833113a504262da89dd021245444f041098c42175431d81b90102024c081878d0ab62614417899b136227641858219120902de21480b707921f3409d8429016e042209dc00113a504667b480928207028c90040b7885202dc21489dd0852277c1e487cd0206266c08c812d8c7602040498985105a1cd43db842d0aa2156c4ec8635245606848f989b122e60d8c254411988520f2408c87cc820710a44ef83c90f9a040c08cc06902131a744f041038852277c1e487cd076e03ee01a8984816f028c81989d28147206435d8f690145024e05186bb0baa03ec0498fff0bee308a049c0a30d7603ec9008081063a054c04480931302265c10a831b020626d426780b681f702043458109063a054c04480931382260407d8029042a203c4d781030f7216d44a488910aae26fa084c3df01c70d648fe917107ae05d43f8828f1a6a038a083c08913a9028e0a985d51012022407d831d207e4b0405187ed01021a2c1ef85790b6a16cc08484cd08f6041c0f18989138e00a44fe4109930a271401489de817b02f426689dc820f0c742ea9307139a27742da85970e7503ee0408981136203ec10a8103016e133c34689b506364c3c4cb84891ede26fa081c5e303be3d8c8b8827106f202ec15940fba58226fa051c1530112028c05b83df063a1a344d88aef085e10a44da89b7260e26ba05bcb050157418c4a440a3815602dc26780a2815702ac4da831d258227ea05bcb2b0c2a2c12055c46301021a2c051842f085202ac98384810636122421d40ab93923ba44c540a393620c7496089dc81372cf48fe885a810302dc0558551013620bc41588330e4e1ee47c786c10102459c425801301250206051809b10661b044158f8f105e1ee4393885b00260202051c09b105e1ee441986c110563e3c3ec8727006a2cf400980a2813702dc07d831d013503ee05b80ab0aa200d44ee916707bd02de01a85d5016e288c1a080a2816f02ac2a891fd049e0fec86a8fdb006a16dc0a98feb137e27ec10683b124d502ae08680350147054c4df409b8112024a040c153017100d6040810d006902062a889650136155c2a8863b0b6e09d42ea8ffb0342054c0408fff105e1c9c3dc8233041a16a204dc1530aae15440408037012b47f450c4081a3fa252201ac5b704ea00d431d87ef0f6e10b43eb8153132e0a3c8b880b90fca01ee26c807786ce072c7f840698d46037a005c38f0015015e078812a803b284c00e89fe802316f4311831d041a17642aa90350e8a4ce48cf882b066a1f1c7c790f70a4a) (ReplayFast.packedGroup 6 0x228a018c65704d5008679a8a24801705d400592bb0062006c88f91f90496090c03e80d7008e061c010804f00a220a424b805783b219c2028c087269609a40c7859f038d013e7e5801a8043186c1048487090213ec0104047a40a062c90a8139052619c201ec20900e60d540c7402186720082018c00b257601f406b8175003600c40c59215088100c600d8121051e0ccc24b84810ce2184c1aa400b806200f40ba800b00360aec023404d8c261202023c0d90a820d8201ec047007a097c1284047801625bc06c8031242a13f4789922f01ee040201ec00b00360b6c15a82dc8063002c0a5801b005b0adc15d82d680171bf406c8a7b0a82121437e80d914f600b40188d5b0a8201940ab8dbd01e2046c378878f0dda1ddc373803d008e136c0c384ff12ea033c005838f245220dc0f0891d102e37cc17f83cd0ace10fa023c6fd01b229ec01680310a8201946de88e31bda48549098067276225d41908413258a4f92018ca7b0dfa00b406c81630a8201946b180470036238c15086e108e6393c1ca936906724a44026921500ce00c44ba8413258901362e3808709fe0ccc1489325037a082416740478dfa036453d8541090900b637e80d91ad2370c708802d008e0192016c0ff011a1bf406c8163003632f418082a10dde1cfc370802d027e061c9d887150642035471d825f1c6d00b607f808d054232f437486e321ce393c377873f0dda00f409884710dfa058c016818b09b601349d882b9060a38d472d82e9266a01c4067839d1ca501361908e3b0146396c0fa91f50c91011e2a08a7a806335ec6c783211b01003e0078031018a39d2018c00f006236cc0638ec3018636340648f1101820344711814b1bd63c6c45484f5048e230c03590a70dc100c6007804d0182034478b8e23029600c40b7807d26be392478e8f1b07ce4dcc7888eb909ba252a018c00f01a2388c0a58deb024a36340678f11016e05bc7248a1d00ea3c6c1ab81511d721274023400f801e034478b8031029a3c42018c00f09b6034478b8e23029637ac78e84df1cea3c6c073806b06ae11fc370400f801e034478b8e23029637ac076803125ee01440f0804f001e00c408c878b01a23c5c711814b1bd603b475c8f1b02561c54088813f09ea3c7478880571b66036448e84b680af034478b814b1bd6388c05a8fd51d1a3c2a028c00f0062049a027c00f0062388c0a58deb01da00b4772849f01a23c5c711814b1bd604940828eb9009d00c60688f171c46052c6f580ed024a01441c7838b072602f47888f091e3e05041a88ee502361bbc374873f0dc600c485388a1091a0b9a018d2cd07c23c6a007c0d11e2e388c0a58deb001e1bac8fb400f829637ac71181250e0a1e2c00781851ce9003e78d800f1e2213d423d400f801e03ec724400f81a23c5c0078f0b070a052c0708eb91c4637ac0768125005a00f478e814f07fe015c6d9843d245a00c4376855720ae3c7c815810481f710940688f17001e3c2c1c28103087210f404a816f0839003e0688f17029637ac0708f1b1d72388c9b483c907d6363408581131c92046436a800f01f50466711814b235637aa089c0ed26fe41f4916410b81a2042a070ce2302960d5c6f540d19c46052c6f581250226136c08c8e75018a094c07080d11e150386089811902963c740a08f11057e04f40288e75018a136c7118deb01da04941ff8901023636cc376935f0eee0712068c14b0232135c15f813d0732050c25280e10402034474d41438232103c73a413d8226050c0c6813d1e21063608981191cea031426d8e23029637ac092838307123c2c784833904a604640a582bf25863c6a0a1c1191cea0314093ce23029637ac092802d007a326a08cc1190227044c711814b1bd6049c1cf83991e1632f47848f110dda1dd41618f1c824f4c24093413b810e006a093ce7502263c4423d84e11e39044e08986291ce9044e1d18113027639247118f1b242e049c6c6413b9c92052c6f5813b1e35044e0a581130c520502089ceb51cea044c0a1818d1b19050e1e48e23029637ac076812502361ba48418d13001e36cc78d83db07ca097420741138286044a0c6ceb71e35050e7cc83a3029637ac711849b2272050c73790a705420b4c8f682d8829f3c5c71180f11e3a10149ae922c829b137478e414b8296344c122412794761ba4841812700ea0fdc0a883c9093a13020a5ce751e3a052c26d84e109be3c441818f168297052c68983088297124c23d40c5819603146c6413ba42e2872035c06b1d7104b69b4841c823313c478d410b82163c6a082cee503da041474d410b822211ea068c1ed1dc9031668980d301a203147888ec31b664d7c95d85cf07ba0972082cee51a26079c0f881f51d5a3b0c78f91e70331040e20080fb82de36ca05ec38507163c2c19c8f08816f13d478d40a3840e06ba04cc9290501025604c915101f6175c05b85b50146289c5118093105e1ee42f785510aae0252051c0fb016e02f40518105012620bc41587b90d7616240d990330aa2279c89f810313390416049882b0d7640cc01a8986814702f405189ec817b45444f8915101f6175c05b85b5206602f4410857f03b9028e0519032817b16d408590328133454403fc05f01f6175c05b85b500fe289404c847b017a27b408c8a0f1ef61dec3c087831ed21efc3fa903f1dc6)) (q (ReplayFast.packedGroup 6 0x8c00280ad08e10156019801703aa0d8c23f8055010e1a242cd8f9314862c041098af28067005c0ea836322a247e42e6802900b600cc396801b012a2732019c05b22a2005c0ea802906c647e402a830f0066024c4e689bf1056017c18e8f8f05c6174202dc36323f2006c02d9151002e075401489cd0112017a02dd151002e075401485cd06c61c4c019809313f6283c4f689cd096a20ba019c36306d1005e08983630066005c389805b23f2407c00d89bd141a217c42e81348227046400bc05b0066005c0898f771481044e00b805b110621fc1b180330e26223431d831d026a28bc14780870d1216bc08080510e52231c7ff405b86c600cc02d8077863a3bf202dc3630066016c11491f9203e006c0b8405b86c600cc38980170c7619544468a950ab601dc043800d0d12164c1478711059628cc3f780510b1202e402d8a3480ef00cc7bb8076806700cc1db801706c619dc47e8113063628e451b811d011228d2089c033076e005c08a831b1cf629b40448112822b0c7496088330d8200cc1b1867711fa196c046c35d06363f2c23382df1fba0332019c01b0066023408c844513d60f8c029408d9cc600ce00d8673002e0d8c01989bd09522642019c01b0ce60d8c8a8815300ee00a44d78089006501de00b8a2905c2189c046812300ee4e7203dc2b91ff5005e03d8153002e04540448051017201ac831882b204a2bfc18d8b0d0a722c6a08ac07b00a2005c31d831d022a02245db85dd1ffe20ac7c78a15114e0c6c6034115841a0c7403d85d9206a47344158f8f0fa605140ba817d0905038618e874b067501ee0a9801706c6089c00d8313016e217c4de885d0e2604d4506401786c6005c389807b019f0c34097407b86c6005c38985b704ea175431d807b25822a7441785510aae04ac10681ac80f716dc13a831d00f6023607180b880f701ec39c401784ea175431d812f051e04c404686230ab6033c00b810d05be1fbc3eb87b726f602e447081cb05b50236098812f0b6e09d42ea863b0caa0d8c08a812725822a74417882b10661c9c3dc8f8f0d823ff421280e10df208346d28013011a0eac2b588e4824f089c1b1865b063a2bb4040835d0636119c09341158796014407080b9002e01ee3f787d700f60452098ce61025f006c040412b8b6e105a093c0cd009e13f427f818703120ba424281e9123a0fc2092ca6d0e0629ba090c363000d046e1508021097205ca07cc61b053203e41364119876e02da089c10b063a45440f2810f17822e5c0ea844515620dac52c87d320d620cc0289035176d043e2ee820e821745442b64105980e3ebc5ce4103878a282a080c55123fa38e207dc89f017100c638a86250c76132c018845b069a0a0c3b682df059a1e4417840f780fe276a078c60d0c6a400c00e40ed8336073a070c551065606b206bcf9b0cea04ba062c2a908f5027e31d84cb09b6116c2298715069a18943b68457013e0c8c06240d589860d0c23d40d185b201c617482eb00e1033e2ad815a81930c744c040c7862e003a062c191028d030e92990f68183093c98081d4817b1c547aa40b78036028a05ac23b16f1028e051899f0112266c8a889ad00aa04744ce40a3a2a226b40428751134a176404e80550c760efc81c85fb132d02764d5809d21be021204ec055010a197c23d809d097626744cc84631f2e1d444d28167134618d40ac81550cca0cfa04ecf9b010b02144cc8095134d02160428b9f135502164cd8085260e11ec8a889ad00aa21ac58c899c810b01544cc85bf22a226b44cd85dd0c7618847bc878d132d01d633186ab00e70c54007403583fa0c1416c4021a3f200d404386810d0a0c340398a4100423eb457880970b261a6c5a28f5d1b4e020c035407380ea00d404386810b2647e4039869b152501ce03980350042021c34085931f5a43e432d869b171631041ae83af08b22fbc00a8fe51ced01ce01a80870d0216647d680731eda2d9a039c035010e1a042cc8fad21f2196c7b68bff06ba4cdc86d8222806b43e48fc8685061a008403980870d02164c34d85991eda00d403e8fad010901f654b8a73111a29140a493c114cd00d601a807323f243e403e809d063a0f2c44685430482490a04ec07d0baa021c34085990d0a0c340108f6d00e63eb48fc90f9013a28e458b827527e6043a04ecf5d099e02144468a350ab63d7c7d7857080fb1a14186802100e63eb48fc8075010a290a03ac31d1e5101ce01080870d0216bc2cc8685061a3eb48fc90f900e63db4020806116d22bcc257808916a501862ea840d0c760184576855b0c4629e49424061863a29e41e1404195ee294c5b5820d02920224028823d16ae05a45c240219f5a47e402080211306020434e89d080431a7401a80410d0a021c01991f9054243e40108093010220bc4c9888d08fa261a010ca131e1e00844f88275078e174c03040418d0a0c340438681137a47e44c88fad13963fb4510868f0112276a01ac0870d02164c7d691f908f61a6c03a8041139a272c4c1803513a101d6342830d1f5a47e487c865b06360d742339337019a463c3e088fe80833eb402084db06860f641168178808301cc04386810d0a0c347d684db0f823ca47a6800b04ca0102005c16f001501ce0438a0080d7023c1f640678112237a032c60d04b101461479170805f13b40174047813a) (q (ReplayFast.packedGroup 6 0x4440be803f0022008c18e8149002e14dc8358f6510661d4c800832d0bfe4f5c2064023808200441db800d152a014400080210222008c7d082a1009228dc519801587d20d3c31785d50c76156c49e93f30642030a008c051007e00040108111004605f4020802f1f420edc002800d00222c345788a4108b60ebc04b80150fa21dec8208fa901e60b540354011863a00445278a630eaa1f1c7b3810103a9004618e820d00aa0db447488ed01222d4411c8b7f00220752028c00100420444011803f02fa01047d083b7000a0034446805116ee2cc402ac31d01b901461db800d111a00040108111009309d4003873300de019a01fc041076e003401f8043911a0204506403f80820edc0008021005e3e8400680490b3219fc8229377007e010c4c84049800200cc7d092ab008603244c88983008b24f404d4043810226f418e8051018215c47964041800200840178fa1076e00140068041142626544e889f10c5e0d3c22d8a21007e09d405f90450242099410e92ab1386083405083370f2a03fc23a80990912111a020c04300820edc002800d004629145898b37168a025c1e08b48808701040008fa1174a2bda020c0011f420edc0218a53001a2df42de82ef000a1274020404385de0edc002849d001a010c03e8a9280870ebc3358bef18821d3446c403f812a004a019c0b313d500ae8fe80c0800b0004002802b17ea05ac25c87f30042018c00d80f113a201fc510402b800a00340008c0500562c844ff801b05423e845618b6b041a088c609862f069e27fc13a84a127d62e843928faf0f62151c606402b800a008c00d89fe800b054c002402380022e92002c0010cc6008c2ee802b0036001425c87f3013a00cc03181950cf60d7c4ee844513a50016015801b000a267a015c0230bba17642ea8001004212e40824023800200ac01f811b007e0004015802109723e8401181d507962da201fc0010056008425c82231f420edc011831d001a18ec7ff882f105a20ac41990930f021c9c3c987b71f1e1b04312831d007e049410682f50c0a07240218bff125e27e45b3834f0ac6025c372868f08ea3a041e840438eae042201fc6250c7629e4326402b80460c74006801b007e18ec7ff882d0f6e00ac4cf89f5009227e2015c01b0002198c015403f8036000401f8bf509721fcc4e681d500c601fc3069002807f006c4fd402b813a07ac47a4023804600ac019c01b000212e43f9817100c500ae00d89b4804700340008021076e3e8425c8a3915d2088c58b8b1b04ea4fcc58e400d801a00042e28f991f960d2c03d40178f5a20c43d7906b0baa2052006c01b00023e6400b830f21f212f4051800d06da27444d7844513990036006808900fd005e006800121f200bc25e801b002601fc0e080bf025a3762009c9d10102260a006c04302a6006c4de89eb0afa028a002c9fb044611144da4001800a042c0028069001a0014000915100360edc533400d801a001403481530002454418d827501de088c3298b12801b089c002815300020d8c8a883130e260c1a002c017000a19dc0068023005600cc00d831b163a133c0099063069606b2009c023001a005c01581d50066006c18d8b1d0026084c41590250a7203ba019c01703aa00cc04d402b802e075409880128047004c002801703aa033c00b800d01122c02009c00d000a00cc00b8a43061a006c4c9400d800a19cc1b1805b002e00cc01581d504e60d8c002800d00260c74537802314a216d41d7926b041600fc800882b204a3e3c094809a8047005c0ea800500660d8c00680130f4e008c52d403f8c7e48dc546402b86c6005c0ea8005001a004c18e8033005600fc0228a6f00aa180431f82f5151a41ac7d7883303c6296a02ac5d523a2026a022d307005500fe1e48889110a0c742ea84db0b0201543a987eb065a0ca42f885f3026600fc1c880d3277a01149838a6e808b12bc64e402b86c6005c0ea8005001a004c28e831d0cee00cc26d802b0416011402acf69206a038c546404594a216d44448885063a17543a987eb065a0ca42f885f3026600fc1c880d3124a01e43648263206a1c14537882b030a40947c781288057005c0ea8363000a0034009803314a216d418e85d5239a1a4c935832d0fd60ebc0be85f10be629bc2a8842508d2140ca0290d480270c7433b85d5041a4ce41e58045091e473439087eb11e21d1c009400d863a001433b801703aa17541b1805f001a083437c810d26720f2c02291cd00561c844788b79065a0ca4861855d0abe04cc065873c801b00cc00b800d14de017c0ea8a95063a0014339836300aa2a742a891fd1169017e006831d05de00143398033002e07541b1865b04ea29bc02a900110661b04046831280b73f4c07c808a80ab18fc5468c3501f23f4a006c00d002e00cc0ea827500b6005c0ea803300a9003600b81d5000a00cc54a867706c6136c006805500b7043c0448a5a80ab052404d4023895e026a006c31d0baa083437c810d26720f2c02291cd24d600ac3f588f116f20cb419483b11ffa15742af80cb0c11001600b81d50066026c0028033002e07541b187130036021c00686890b26020c011805514a22bcc0868faf128501566c4809700ee290a011d37700350016002813b001900161b187130066196c02a82ef00360a3c18d82d1063e3f1c0e182d9003e) (ReplayFast.packedGroup 6 0x1b400a84f10902013401d848500ca004c1cd90f106ea30140578c0c80db352c7ae8e2b04b213542828e0880d7136c111803d0eb6305c71f80bc80c7018c034cbfd030200f474340638e86089c030c1530011000600080d480bf0004431405d80021aaa02dc001062d01560008a2280a700046164051800227f2025c0011381012600089ee808f000450c40458002277a021c001139d01060008a1e807f0004433403d8002130a019c001144d00c60008bc0805f000462b402780022d0a012c0011831008e0008c10804300045c4401f80022bd200ec0011421005e0008314802b0004262401180024e42006c0011d1d002e24b83730909002600080c6800f01cc000c01f0002004407a80170e66002400385e5001a1a72004c0270002004407a80170e662ab40008011003a005c00492bb01b205bc0c59215216604e48ce82cd005e004400a8679001500260bd802300110036000801124261ab492f8e3f1d4100260068025002e004421080270002484c00e80870cb60084147800905ae0b142e58fbb07760fcc90a82b9269e069c02584850a8a3a82017c05d0029009e0088001003a021c3e080172426064c2f286ad00420f840739215076a172c07a82970c52196c7d7919d090a01b4167841101da070a008c00d00220074043865b04b623aa008c02f0022009c00b8573003a021c32d8258804f007400a80170aee0b248624011802200bc00b8001002a009c0188679014e040a018c001003a005432d80210dfa19dc35685e705d9009e8a8801d057600bc013801700021ab4991841f273207e416d402f805e4544003402f802e05dc011801d002a282c0b082bb054d008e8a880228057119c066401f9cc2007600d8015802e00744c88015003a005c006800108f6262400f8992802b000423d802f0056007400b865b099600c41778839106a264c06480150c7645d4051882d06ba1edc4c384591efe2b8c381809e806300bc015801d002e00044c98981002a028c1868031130d00be00e8017001a2622015c01d002e265200ec01d036a004400e800d0cb6088c0a984cb1366106c015835d08b23e7404489d2805700740a989b3133a005407080e317cd007600e801501460004006865b02a60d7423380cd0053484c71f8066803b000400e847b002e07542db809b04ea289413f86ce803b00344fd80150c4a028c00e828f0d420b5c2ef82dd05be27dc53e89f8803b00344fd89ff0c760054051800d0002007441687b714f20cc2003c001000d009e00b9110803f261c3d28e6a802f00340008017003602dc23d801523be454404489d5144a27ec4df89dd083619444f640178b9a196c00b801f039e086c10b8204803f3abc00085e70d59005e8fc800d0002007c32d8311002e081200fc3bb0981005e013801f007900361bf8011002e00ac345800d00022e7c22687cd00521334204402b86fe004400b868b001a000401584cd173e11340628408805700344ed4029802e1a2c00680f71389005e18d837f22a2003400b808480470004356400d801a0c6c05b4017802a2892006c2a1077e345c7bc80d70019001e3568006802b454407182a10036000423d80170c76005400e882d0f6e3dbc248842d05c20cc439a882f0fb220ac0a980230bb22cf42ac89b30f7a060c0cb402385c218ec31389f710b602e44a482850f7a101c19e82ad030607bc058401d82a6000408380e3015645d200bc0150542006c000847b13fe0b844f8801d0e2a171431a852f0f52194404489e0802b3de400a863b05c20a8400d8001002e26cc19888071ed2024c4de4017868e0a6a00ac01105c20a8400d80011fd62e7c9878805269e02244e8800113c2113c213865d1ddd0046000847a800b04d42ad80528003000434e8004801b0c4c0074005802a0014006802903a900360028011005e006c00b40058022001401780150056006c0518001201a43f42e5800d008e11140b8830f0a5a008a015c02f0022003426d8153005500560178011001a136c0a980150057006c05189b313ce27b44268851026a08bc04940158022054c0068047005e001422d802b002a028c01989bf063a0a144df846f0c7e038c50b40338022028c002802f001a18ec1708445051226e44d885bb069e3ebc1fc402b82a600bc008800d016a006c05189af10862734423802b026900be0088005093a003400d801c80570a8c0494023808603f41708023130a18dc4ed4023899e0e9c2a8802a802f026c0ea40158022006a009c189066607dc0684011807e004c0008011091201047d083b7000a003473081d5002e047400a808916a100560ea811d075e00544468baf16623ebc18e82f3186d005e58684af01122e5a00ac1d508b604743fd88d501e6052407d401380820edc0098015010239844c040158002008400884f11f420edc00a830d01b608949aa82be802b005c0098041076e003454a800100420044278802f1f420a84002849d0cb6125c011800704ea223400a8a368047377c04393c922b222ac19580b90bc6152c1bb82950199005e0098041076e003454a80011f4239840308af2802701040008021005e3e841db8005001a0c74011801306da10340a484af002e224c38388808047010418e801109120edc002800d079622342a18023008a00ca011c14911aa2992008c041000200847d083b7000a)))) (q (q (ReplayFast.packedGroup 5 0x6c31d831d001f013c071828f05be02e416e864f0396122422e40098446457c40f87b70036007c23d8621001e0024019802b002a173c01a831d06960a3c0d6815d163500d6111915f10323da431d9035006e3ffc2ee8104806718ec31084890c9e0b7c027402b8a0212141cb8066803f1a2c26d81810056017401e8e87044638fc7d1401d82a600cc8af88191ed2007458e831d206a038c604401d8066457c315801b01d6080c0158b0108f61e9c00f85bf003a28c41a2912f006900ce1118203161d00ae34584db0996017401e8f5c803b0ff483f8b1d119e232c58784b3166500168a88005009600ac01c803300aa012422280a3003a44fc01ac01100110076019805500921114051831b00a2007401a8555008e459c08e8044806b007423d803300921114051831b00a20a3c31d831d00861d041c34005809611ec01c8055006618ec015831d007e017c2a88035003a0014051828f0636014402480650087203c40390931ed23d9c81a8aef0086011c8a4804480cb188c2a883870c960b7c24482d920aa121201ac01100720154019802b063a0024003912f006a201c7b492c1008100d61d08039009611ec003828f0aa20154019863b006a0d74233801300c900d6025847b000e00e4147855100aa00cc31d80651232062401a40658926012424486250c95012e01c80330082024c41886bf09b6017400380550636041c025842f008a3ebc034404b9f6e012201cc02b009600e418e80370112276c015804b039a00e6044804b00721a7401c800f002e038c50d8065144100e68a880388097454451281d5012620ac35d866f13d900ae044802b135e02544de402b805611ec02587a71361012e02589bf005611ec8a89307138626d431d806a805700ac4e1806d89b60032015c9bf0096136c31d89b30e2a26f42d9802b074a057c4d8406ba21626ca015c63b005626ca032c06500221a74036406580ca012c18e806a80cb0a3c043863d00ca26c44d9910b011626d2036c869006621b44e1813713c101ae2ab92c1105a1edc0dc80490c4a29e40df40698066011c2ab804b063a17840e58093105a1edc0088007051e0124312940f037d019631d851880c70044007403ba04a1aec11f403981be017200fcae9003e454457b80eb01122b92015c62b099a00e2012c0250ece1d6c012c0250056124c034402b80360094032806314e600ec007830b00d605fc015835d1966353c459811e80d733547448e17061213542828dcc807700ec26d803c80cb00ec1b1803c807700ec3a1805c8077006c043802508be2ff424c806c804b01ac5fe8025182e45fc40f87b70e86006c0c38087051e) (ReplayFast.packedGroup 4 0x20647b48eb1206a2e747d79240803f116c00e9151001a0064315816d0cd2206482080e901122f0a007c01d00da006400e84db001a0bbc18d8074801b00340078019003a18ac00f8b1b0bca19a457f8f211031007e823800f803218ac33488192082007c0a9801d00322c6c5a2845b01d2227c007401f8032007431584db0cd220647b4808f003d00360478019003a136c315800d0cd220647b4801f9ef22d1483180e324810076008869d08f600640ea917f103241040048a2106fe009422d8153168a39dc3b088ad1715002600c801d06fe002200ec01902a600e200cc01d00a6007c011804122a200bc00c8020803b0074010c153004d00768a8802f003a007c0118041095e052420d803105f21e9c010401d803e008c0448031099e007200fc4630cbe0164020401da2a200ba00bc01b051e05d4027817b05ba001c05d8056800f38fc00b849709fa06240388006802f005c80f801c802f38fc00b80e5092e080200bce3f002e125c199401785d207ec00e8017043240440b78266803b38fc27e8060801f132c01d816d105608c2004c153003a18ec310801b0012080c3348821103e1f643db800e80130074345801f0c761884111915f1042207c40c88250fb21edc7b486c1001209ec015869505ca3ffc2ee84d30f661bac08f8e248057)) (q (ReplayFast.packedGroup 2 0x34147849700260332001c01b051e0b5c000804d092e006c031815300b600b4006800700e2329466a81651a96003c63b40018052004400480630036000c000400f814a0052000c31b000100160a98004801b3de41bf800480134544006800917dd00360068019003a136c315800f22a2007c609831d0cd2) (q (ReplayFast.packedGroup 1 0xc1ae8467000e1214249801300160e5c1ba8501002a002408b80168013018c0a9805b0b9e003400d80870152005a003c00102a6006c001835d08ce) (ReplayFast.packedGroup 0 0x500220004006801b051e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32603 : (runProg 6 (evenMask 217) (s32603,get4 s32603 0) p32603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h107 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u107 (R u91 (R u79 Z538 79) 91) 107)
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have good : Claims4 f s32603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R Z4884 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,(R Z5825 u124 124),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7163 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4174 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5178,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123),Z6050,(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123)⟩,⟨Z3205,(R Z7479 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z447,Z4534,Z447,Z447⟩,⟨Z1481,(R Z5539 u124 124),Z1481,Z1481⟩,⟨(R Z2501 u111 111),(R Z6519 u46 46),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3469,(R (R (R Z7740 u30 30) u64 64) u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u32 Z774 32),(R Z4754 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1822 4),(R Z5699 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z6835 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4900 u78 78) u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2028 u111 111),Z5842,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),(R (R Z7255 u30 30) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z258,Z4294,Z258,Z258⟩,⟨Z1288,(R Z5337 u124 124),Z1288,Z1288⟩,⟨(R Z2318 u46 46),Z6162,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u123 123),(R Z7562 u46 46),(R (R (R Z3263 u95 95) u111 111) u123 123),(R (R (R Z3263 u95 95) u111 111) u123 123)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R Z4582 u106 106),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1611 32),Z5565,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,Z6610,Z2576,Z2576⟩,⟨Z3527,(R (R Z7772 u46 46) u95 95),Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z4792 u78 78),Z864,Z864⟩,⟨(R u68 Z1860 68),Z5731,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z6875 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z5111 u120 120),Z1108,Z1108⟩,⟨Z2057,(R Z5859 u120 120),Z2057,Z2057⟩,⟨(R (R Z3024 u27 27) u43 43),(R Z7352 u64 64),(R (R Z3024 u27 27) u43 43),(R (R Z3024 u27 27) u43 43)⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨Z1329,(R Z5394 u124 124),Z1329,Z1329⟩,⟨(R (R Z2396 u78 78) u106 106),Z6294,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3339,(R Z7650 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R Z4664 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1703 65),(R (R Z5581 u120 120) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z6686 u64 64),Z2635,Z2635⟩,⟨Z3589,(R Z7817 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z911,(R Z4824 u78 78),Z911,Z911⟩,⟨(R u117 Z1913 117),(R Z5748 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R Z7058 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4038 u78 78) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1162 87),(R Z5151 u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u57 Z2102 57),Z5966,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4488,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1407 32),(R Z5414 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2463,Z6394,Z2463,Z2463⟩,⟨Z3412,(R (R Z7694 u30 30) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4698 u124 124),Z654,Z654⟩,⟨(R Z1762 u106 106),(R Z5670 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6749 u75 75),Z2680,Z2680⟩,⟨Z3621,(R (R Z7852 u64 64) u111 111),Z3621,Z3621⟩⟩,⟨⟨Z970,(R Z4858 u78 78),Z970,Z970⟩,⟨Z1961,(R Z5777 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2844 117),Z7126,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z4888 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1998,(R Z5829 u124 124),Z1998,Z1998⟩,⟨(R u121 Z2931 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4179 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1245 57),Z5182,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3209,(R (R Z7487 u64 64) u111 111),Z3209,Z3209⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨(R Z1499 u95 95),(R Z5544 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2505 u111 111),(R Z6538 u30 30),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3477,(R (R Z7747 u30 30) u64 64),Z3477,Z3477⟩⟩,⟨⟨(R u79 Z793 79),(R Z4760 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1831 4),(R Z5703 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z5074,Z1077,Z1077⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,⟨(R u57 Z2951 57),(R (R Z7288 u46 46) u75 75),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4309,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,Z5357,Z1302,Z1302⟩,⟨Z2328,(R (R Z6194 u30 30) u75 75),Z2328,Z2328⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7577 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4628,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5569 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2600,(R Z6626 u64 64),Z2600,Z2600⟩,⟨Z3533,(R (R (R Z7793 u46 46) u64 64) u95 95),Z3533,Z3533⟩⟩,⟨⟨Z879,(R (R Z4796 u78 78) u124 124),Z879,Z879⟩,⟨Z1865,Z5736,Z1865,Z1865⟩,⟨(R u117 Z2749 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4006 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,(R Z5128 u106 106),Z1115,Z1115⟩,⟨Z2067,(R (R Z5863 u120 120) u124 124),Z2067,Z2067⟩,⟨Z3072,(R (R Z7361 u30 30) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z341 4),(R Z4408 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R Z5399 u120 120),Z1335,Z1335⟩,⟨Z2403,Z6318,Z2403,Z2403⟩,⟨Z3353,(R Z7666 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4672,Z609,Z609⟩,⟨Z1720,(R Z5585 u124 124),Z1720,Z1720⟩,⟨Z2649,(R (R Z6698 u46 46) u64 64),Z2649,Z2649⟩,⟨Z3595,(R Z7836 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z916,(R Z4842 u78 78),Z916,Z916⟩,⟨Z1924,(R Z5761 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z7072 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4045 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u87 Z1177 87) u95 95),Z5165,(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨(R u121 Z2126 121),(R Z5990 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7433 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4497 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1422 91),Z5524,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6453 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3424,(R Z7708 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4707,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1771,(R Z5684 u124 124),Z1771,Z1771⟩,⟨Z2689,(R Z6775 u46 46),Z2689,Z2689⟩,Z3633⟩,⟨⟨(R u4 Z980 4),(R (R Z4863 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R Z5781 u106 106),Z1966,Z1966⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7135 u30 30),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R Z4892 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2009,(R Z5833 u120 120),Z2009,Z2009⟩,⟨(R u121 Z2939 121),(R (R Z7184 u46 46) u75 75),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z242,Z4187,Z242,Z242⟩,⟨(R u121 Z1268 121),(R (R Z5187 u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z6094,Z2259,Z2259⟩,⟨(R Z3232 u64 64),(R Z7511 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4559 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1544,(R Z5549 u106 106),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6566 u30 30) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,(R (R Z7758 u30 30) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4764 u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R Z5709 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z6855 u64 64) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1097 u30 30),Z5087,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2040,(R Z5850 u124 124),Z2040,Z2040⟩,⟨(R u57 Z2955 57),(R Z7303 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,(R Z4382 u106 106),Z281,Z281⟩,⟨(R Z1314 u30 30),(R Z5369 u120 120),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2345 u111 111),(R (R Z6230 u64 64) u75 75),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3317,(R Z7639 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z561 4),(R Z4638 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1659,(R Z5573 u120 120),Z1659,Z1659⟩,⟨Z2608,(R Z6658 u46 46),Z2608,Z2608⟩,⟨Z3563,(R Z7804 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z888,(R Z4815 u78 78),Z888,Z888⟩,⟨(R u53 Z1885 53),(R Z5740 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R Z6988 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4011 u78 78) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,(R Z5135 u124 124),Z1121,Z1121⟩,⟨(R Z2079 u120 120),(R Z5867 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3078 u64 64),(R Z7376 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,Z5403,Z1339,Z1339⟩,⟨(R Z2422 u43 43),(R Z6338 u111 111),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3372,(R Z7681 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z621 u15 15),(R Z4679 u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1734,(R Z5659 u120 120),Z1734,Z1734⟩,⟨Z2666,(R Z6710 u64 64),Z2666,Z2666⟩,⟨Z3613,(R Z7842 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z4848 u78 78),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R Z1946 u46 46),(R (R Z5765 u106 106) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,(R Z7085 u30 30),Z2806,Z2806⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4126,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5170,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2145,(R Z6014 u46 46),Z2145,Z2145⟩,⟨Z3196,(R (R Z7449 u30 30) u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z398 1),(R Z4503 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5528 u120 120),Z1461,Z1461⟩,⟨Z2493,Z6470,Z2493,Z2493⟩,⟨Z3430,(R Z7723 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R (R u79 (R Z752 u75 75) 79) u95 95),(R (R Z4712 u120 120) u124 124),(R (R u79 (R Z752 u75 75) 79) u95 95),(R (R u79 (R Z752 u75 75) 79) u95 95)⟩,⟨(R Z1790 u43 43),(R Z5690 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6787,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3642⟩,⟨⟨(R u4 Z987 4),(R (R Z4867 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,(R (R Z5786 u106 106) u124 124),Z1972,Z1972⟩,⟨(R Z2881 u64 64),Z7147,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z4896 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2022,Z5837,Z2022,Z2022⟩,⟨(R u121 Z2943 121),(R (R Z7228 u30 30) u75 75),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z249,Z4270,Z249,Z249⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5330 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2275 107),Z6138,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,(R (R Z7522 u30 30) u95 95),Z3237,Z3237⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4570 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1551 u78 78),Z5561,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6598 u64 64) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R (R Z7764 u30 30) u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4787 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R Z5714 u106 106) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z6868 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3979 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1102 u30 30),Z5107,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,(R Z5854 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2981 121),(R Z7333 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4398,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1325,(R Z5376 u106 106),Z1325,Z1325⟩,⟨Z2377,Z6262,Z2377,Z2377⟩,⟨Z3327,(R Z7646 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z583 68),Z4654,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),(R Z5577 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6670 u64 64),Z2613,Z2613⟩,⟨Z3569,(R (R Z7812 u46 46) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z899,(R Z4820 u78 78),Z899,Z899⟩,⟨(R u117 Z1905 117),(R Z5744 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z7042 u75 75),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4030 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z5144 u120 120),Z1126,Z1126⟩,⟨Z2083,(R Z5872 u124 124),Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7392 u46 46) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4420,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5408 u120 120),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6358,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3384,(R (R Z7686 u64 64) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z640 79),Z4690,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1744,(R Z5664 u106 106),Z1744,Z1744⟩,⟨Z2675,Z6743,Z2675,Z2675⟩,⟨Z3617,(R Z7848 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R Z4853 u78 78),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R Z1950 u46 46),(R Z5773 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7108 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4162,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),(R Z5174 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3200,(R (R Z7460 u64 64) u95 95),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5532 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2497,(R Z6494 u30 30),Z2497,Z2497⟩,⟨Z3451,(R (R Z7729 u46 46) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111),(R Z4722 u124 124),(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111)⟩,⟨(R u107 Z1805 107),(R Z5695 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6823,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3651⟩,⟨⟨(R u68 Z1002 68),(R (R Z4879 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z5820 u124 124),Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z7151 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R (R Z4885 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1985,Z5826,Z1985,Z1985⟩,⟨(R u57 Z2927 57),(R Z7166 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4175 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R Z5179 u120 120),Z1235,Z1235⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u123 123),Z6054,(R (R u107 (R Z2239 u75 75) 107) u123 123),(R (R u107 (R Z2239 u75 75) 107) u123 123)⟩,⟨Z3206,(R Z7482 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z450,(R Z4542 u124 124),Z450,Z450⟩,⟨(R Z1495 u95 95),Z5540,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2502 u111 111),Z6526,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3470,(R Z7743 u30 30),Z3470,Z3470⟩⟩,⟨⟨(R u32 Z778 32),(R Z4756 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1825 4),Z5700,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6837,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),(R Z5843 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),(R (R (R Z7256 u30 30) u64 64) u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z264,(R Z4298 u120 120),Z264,Z264⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨(R Z2319 u46 46),(R Z6166 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3293,(R (R Z7563 u46 46) u64 64),Z3293,Z3293⟩⟩,⟨⟨Z546,(R Z4584 u106 106),Z546,Z546⟩,⟨(R u32 Z1612 32),Z5566,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R Z6614 u46 46),Z2581,Z2581⟩,⟨Z3528,(R (R Z7786 u64 64) u95 95),Z3528,Z3528⟩⟩,⟨⟨Z871,(R Z4793 u78 78),Z871,Z871⟩,⟨(R u68 Z1862 68),Z5732,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4001 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R Z5112 u124 124),Z1110,Z1110⟩,⟨Z2058,(R Z5860 u124 124),Z2058,Z2058⟩,⟨Z3060,(R (R Z7353 u30 30) u95 95),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z335 4),(R Z4405 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,Z5396,Z1330,Z1330⟩,⟨(R (R Z2397 u78 78) u106 106),Z6298,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3341,(R (R Z7651 u30 30) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),Z4669,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,(R Z5582 u120 120),Z1706,Z1706⟩,⟨Z2639,(R (R Z6690 u46 46) u111 111),Z2639,Z2639⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z913,(R Z4825 u78 78),Z913,Z913⟩,⟨(R u117 Z1914 117),(R Z5749 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),(R Z7064 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4041 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1165 87),(R (R Z5153 u106 106) u120 120),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5970,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3158,(R Z7424 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1412 32),(R Z5416 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2472,(R Z6398 u64 64),Z2472,Z2472⟩,⟨Z3413,(R Z7695 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z657,(R Z4700 u124 124),Z657,Z657⟩,⟨(R Z1763 u106 106),(R Z5671 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R (R Z6760 u46 46) u75 75),Z2681,Z2681⟩,Z3625⟩,⟨⟨(R u4 Z973 4),(R (R Z4860 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,(R Z5778 u106 106),Z1963,Z1963⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7127 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z4889 u78 78),Z1023,Z1023⟩,⟨Z2001,Z5830,Z2001,Z2001⟩,⟨(R u121 Z2932 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4182,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R Z5183 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2254,Z6078,Z2254,Z2254⟩,⟨Z3211,(R Z7488 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z461,Z4550,Z461,Z461⟩,⟨Z1531,(R Z5546 u106 106),Z1531,Z1531⟩,⟨Z2507,(R Z6546 u30 30),Z2507,Z2507⟩,⟨Z3481,(R (R Z7753 u30 30) u64 64),Z3481,Z3481⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4761 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),(R Z5704 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z6846 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,Z5081,Z1079,Z1079⟩,⟨Z2034,(R (R Z5847 u120 120) u124 124),Z2034,Z2034⟩,⟨(R u57 Z2952 57),(R (R (R Z7289 u46 46) u64 64) u75 75),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z277,Z4310,Z277,Z277⟩,⟨(R Z1310 u30 30),Z5362,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2330,(R Z6202 u75 75),Z2330,Z2330⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7588 u30 30) u95 95),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4630,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5570,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6638 u46 46),Z2602,Z2602⟩,⟨Z3534,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z882,(R Z4797 u78 78),Z882,Z882⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6883 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4007 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,Z5130,Z1116,Z1116⟩,⟨Z2071,(R Z5864 u120 120),Z2071,Z2071⟩,⟨(R Z3073 u64 64),(R (R Z7366 u46 46) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4409 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R Z5400 u124 124),Z1336,Z1336⟩,⟨Z2404,Z6326,Z2404,Z2404⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1723,(R Z5653 u106 106),Z1723,Z1723⟩,⟨(R Z2660 u123 123),(R (R Z6700 u46 46) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3596,(R Z7838 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R Z4845 u78 78) u120 120),Z917,Z917⟩,⟨Z1928,(R Z5762 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2787 117),(R Z7078 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4046 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1178 87),Z5166,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7440 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z387,(R Z4498 u120 120),Z387,Z387⟩,⟨(R u91 Z1423 91),Z5525,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6454 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3425,(R Z7711 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4709 u120 120) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),Z5686,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2690,(R Z6778 u64 64),Z2690,Z2690⟩,Z3635⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,(R Z5782 u106 106),Z1968,Z1968⟩,⟨Z2865,(R (R Z7136 u30 30) u64 64),Z2865,Z2865⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),(R Z4893 u78 78),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2010,(R Z5834 u120 120),Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R (R Z7187 u64 64) u75 75),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z243,Z4188,Z243,Z243⟩,⟨(R u121 Z1270 121),(R Z5189 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u43 43),Z6118,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3233 u64 64),(R Z7512 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4562 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5550 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6568 u30 30) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R (R Z7759 u30 30) u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4765 u78 78) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1838 4),(R Z5710 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R Z6859 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),Z5103,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2042,(R Z5851 u124 124),Z2042,Z2042⟩,⟨(R u57 Z2956 57),(R Z7306 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4393,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1316,Z5372,Z1316,Z1316⟩,⟨Z2346,(R (R Z6232 u64 64) u75 75),Z2346,Z2346⟩,⟨Z3321,(R Z7642 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z563 4),(R Z4640 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R Z5574 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z6662 u111 111),Z2609,Z2609⟩,⟨Z3564,(R Z7807 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z890,(R (R Z4816 u78 78) u106 106),Z890,Z890⟩,⟨(R u53 Z1891 53),Z5741,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4018 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,Z5137,Z1122,Z1122⟩,⟨(R Z2080 u120 120),(R (R Z5869 u120 120) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7384 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,(R Z5404 u120 120),Z1340,Z1340⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6346 u64 64),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3373,(R (R Z7682 u46 46) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z637 79),(R Z4682 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1735,(R Z5660 u124 124),Z1735,Z1735⟩,⟨Z2667,Z6733,Z2667,Z2667⟩,⟨Z3614,(R Z7844 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4849 u78 78) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1947,(R Z5766 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2807 53),(R Z7091 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4134,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨Z3197,(R Z7451 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z418 65),(R Z4504 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5529 u124 124),Z1464,Z1464⟩,⟨Z2494,(R Z6478 u46 46),Z2494,Z2494⟩,⟨Z3441,(R Z7726 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R u79 (R Z753 u75 75) 79) u111 111),(R Z4714 u120 120),(R (R u79 (R Z753 u75 75) 79) u111 111),(R (R u79 (R Z753 u75 75) 79) u111 111)⟩,⟨(R u107 Z1796 107),Z5692,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6789 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3644⟩,⟨⟨(R u4 Z989 4),(R Z4876 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R (R Z5787 u106 106) u124 124),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z7148 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z4897 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2024 u111 111),Z5838,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7234 u46 46) u75 75),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z250,(R Z4274 u106 106),Z250,Z250⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5333,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6142,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7530 u30 30) u64 64),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4574 u106 106) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5562 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6600 u64 64) u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4788 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5715 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z6870 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,Z5108,Z1103,Z1103⟩,⟨Z2053,Z5855,Z2053,Z2053⟩,⟨(R u57 Z3000 57),(R Z7339 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4401,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1326,(R (R Z5379 u106 106) u124 124),Z1326,Z1326⟩,⟨Z2382,(R Z6278 u46 46),Z2382,Z2382⟩,⟨Z3331,(R Z7647 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),(R Z4658 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R Z5578 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2622,(R Z6671 u64 64),Z2622,Z2622⟩,⟨Z3570,(R Z7813 u46 46),Z3570,Z3570⟩⟩,⟨⟨Z901,(R Z4821 u78 78),Z901,Z901⟩,⟨(R u117 Z1907 117),Z5745,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R (R Z7043 u30 30) u75 75),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4031 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z5145 u124 124),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z5954,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7393 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4470,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R Z5409 u124 124),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,⟨Z2454,(R Z6362 u30 30),Z2454,Z2454⟩,⟨Z3385,(R Z7687 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z641 79),(R Z4693 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1750,(R Z5667 u106 106),Z1750,Z1750⟩,⟨Z2677,(R Z6744 u46 46),Z2677,Z2677⟩,⟨Z3618,(R (R Z7849 u46 46) u111 111),Z3618,Z3618⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z4855 u78 78) u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1952,(R Z5774 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2818 53),(R Z7114 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4166,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1205 u23 23),(R Z5175 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2162 u46 46),(R Z6034 u75 75),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3202,(R Z7464 u46 46),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z431 65),Z4511,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5535,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,Z6502,Z2498,Z2498⟩,⟨Z3452,(R (R Z7731 u64 64) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111),(R Z4726 u124 124),(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111)⟩,⟨(R u107 Z1808 107),Z5696,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6825 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3671⟩,⟨⟨(R u68 Z1004 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R Z7157 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3856,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z4886 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,Z5827,Z1986,Z1986⟩,⟨(R u57 Z2928 57),(R (R Z7167 u46 46) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4177 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5180 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123),(R Z6062 u30 30),(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123)⟩,⟨Z3207,(R Z7484 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z453,(R Z4544 u124 124),Z453,Z453⟩,⟨(R Z1496 u95 95),Z5541,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2503 u111 111),(R Z6529 u64 64),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3471,(R (R Z7744 u30 30) u46 46),Z3471,Z3471⟩⟩,⟨⟨(R Z780 u15 15),(R Z4757 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z6838 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z5844 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2949 57),(R (R (R Z7261 u46 46) u75 75) u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z270,(R Z4302 u124 124),Z270,Z270⟩,⟨Z1291,(R Z5353 u106 106),Z1291,Z1291⟩,⟨(R Z2320 u46 46),(R Z6168 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7566 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4586 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1614 32),Z5567,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,(R Z6618 u111 111),Z2582,Z2582⟩,⟨Z3530,(R (R (R Z7791 u46 46) u95 95) u111 111),Z3530,Z3530⟩⟩,⟨⟨Z873,(R Z4794 u78 78),Z873,Z873⟩,⟨(R u68 Z1863 68),(R Z5734 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6879 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨Z2060,(R Z5861 u124 124),Z2060,Z2060⟩,⟨Z3061,(R (R Z7358 u30 30) u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z339 4),(R Z4406 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,Z5397,Z1331,Z1331⟩,⟨(R (R Z2399 u78 78) u106 106),Z6302,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3351,(R (R Z7659 u64 64) u95 95),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨Z1712,(R Z5583 u120 120),Z1712,Z1712⟩,⟨Z2645,(R Z6694 u46 46),Z2645,Z2645⟩,⟨Z3593,(R (R Z7829 u46 46) u64 64),Z3593,Z3593⟩⟩,⟨⟨Z914,(R Z4838 u78 78),Z914,Z914⟩,⟨(R u117 Z1917 117),(R Z5750 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R Z7067 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4042 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1174 87),(R (R Z5154 u106 106) u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5978,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7428,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4491,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1413 32),Z5521,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6402,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,(R (R Z7696 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨(R Z1764 u106 106),Z5680,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,(R (R Z6763 u64 64) u75 75),Z2683,Z2683⟩,Z3629⟩,⟨⟨(R u4 Z976 4),(R (R Z4861 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,(R (R Z5779 u106 106) u120 120),Z1964,Z1964⟩,⟨(R u117 Z2846 117),(R Z7129 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2004,Z5831,Z2004,Z2004⟩,⟨(R u121 Z2933 121),(R Z7172 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,Z4185,Z228,Z228⟩,⟨(R u57 Z1254 57),(R Z5184 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2256,Z6082,Z2256,Z2256⟩,⟨Z3230,(R Z7502 u30 30),Z3230,Z3230⟩⟩,⟨⟨Z462,Z4551,Z462,Z462⟩,⟨Z1533,(R (R Z5547 u106 106) u120 120),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6550 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z7754 u30 30),Z3488,Z3488⟩⟩,⟨⟨Z811,(R Z4762 u78 78),Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z5705 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2734 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,Z5082,Z1082,Z1082⟩,⟨Z2035,(R Z5848 u120 120),Z2035,Z2035⟩,⟨(R u57 Z2953 57),(R (R Z7292 u64 64) u75 75),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4311,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1311 u30 30),Z5366,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2342 u111 111),(R Z6210 u75 75),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7596 u30 30) u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4634 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5571,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2606,(R Z6650 u64 64),Z2606,Z2606⟩,⟨Z3547,(R (R Z7796 u64 64) u95 95),Z3547,Z3547⟩⟩,⟨⟨Z885,(R Z4798 u78 78),Z885,Z885⟩,⟨(R u53 Z1874 53),Z5738,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R Z6972 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4009 u78 78) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,Z5131,Z1119,Z1119⟩,⟨(R Z2077 u120 120),(R Z5865 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3074 u64 64),(R (R Z7369 u64 64) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4410 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z5401,Z1337,Z1337⟩,⟨Z2409,Z6330,Z2409,Z2409⟩,⟨Z3357,(R Z7677 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z619,Z4676,Z619,Z619⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R Z2661 u123 123),(R (R Z6706 u64 64) u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3610,(R (R Z7839 u46 46) u64 64),Z3610,Z3610⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z4846 u78 78) u124 124),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1937,(R Z5763 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z7081 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4047 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R u87 Z1179 87) u95 95),(R Z5168 u120 120),(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨Z2138,Z6002,Z2138,Z2138⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7443 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4499 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5526,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2491,(R Z6456 u30 30),Z2491,Z2491⟩,⟨Z3427,(R Z7719 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4710 u120 120) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,Z5687,Z1788,Z1788⟩,⟨Z2691,Z6781,Z2691,Z2691⟩,Z3637⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1970,Z1970⟩,⟨Z2878,(R (R Z7141 u46 46) u95 95),Z2878,Z2878⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4894 u78 78) u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2013,(R Z5835 u124 124),Z2013,Z2013⟩,⟨(R u121 Z2941 121),(R Z7191 u75 75),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z244,Z4258,Z244,Z244⟩,⟨(R u121 Z1271 121),(R Z5190 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u43 43),Z6122,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3234 u64 64),(R Z7518 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4564 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5559,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6570 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3496,(R Z7761 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z828 1),(R Z4767 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1848 68),(R Z5711 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z6860 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3977 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),Z5104,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨(R u121 Z2977 121),(R Z7316 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4394,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1317,(R Z5374 u106 106),Z1317,Z1317⟩,⟨(R Z2347 u111 111),Z6234,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3322,(R Z7644 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u4 Z564 4),Z4642,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1672 1),Z5575,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,Z6666,Z2610,Z2610⟩,⟨Z3566,(R Z7808 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z895,(R Z4818 u78 78),Z895,Z895⟩,⟨(R u117 Z1900 117),Z5742,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4022 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R Z5138 u106 106),Z1124,Z1124⟩,⟨(R Z2081 u120 120),(R (R Z5870 u120 120) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4418,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5405 u124 124),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R (R Z2424 u15 15) u43 43),(R Z6348 u64 64),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨Z3375,(R Z7683 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z638 79),(R Z4684 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3615,(R (R Z7845 u46 46) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z4851 u78 78),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R Z1948 u46 46),(R Z5767 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7094 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4144,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1197 32),Z5172,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u46 46),(R Z6026 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3198,(R (R Z7452 u30 30) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),Z5530,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2495,(R Z6490 u64 64),Z2495,Z2495⟩,⟨Z3443,(R (R Z7727 u46 46) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111),(R Z4718 u120 120),(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111)⟩,⟨(R u107 Z1799 107),Z5693,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2715 u120 120),(R Z6792 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3645⟩,⟨⟨(R u4 Z990 4),(R Z4877 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,Z5817,Z1974,Z1974⟩,⟨(R Z2885 u64 64),(R Z7149 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2025 u111 111),(R Z5839 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7237 u64 64) u75 75),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z251,Z4282,Z251,Z251⟩,⟨(R u121 Z1279 121),Z5335,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨(R (R Z3259 u95 95) u123 123),(R Z7542 u46 46),(R (R Z3259 u95 95) u123 123),(R (R Z3259 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4578 u106 106) u124 124),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u32 Z1557 32),(R Z5563 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3517,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4789 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z5728 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z6873 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,Z5109,Z1104,Z1104⟩,⟨Z2055,Z5856,Z2055,Z2055⟩,⟨(R u57 Z3001 57),(R Z7342 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4402,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1327,(R Z5381 u106 106),Z1327,Z1327⟩,⟨Z2388,Z6286,Z2388,Z2388⟩,⟨Z3333,(R (R Z7648 u30 30) u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z587 68),(R Z4660 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6674 u46 46),Z2623,Z2623⟩,⟨Z3585,(R (R Z7814 u46 46) u64 64),Z3585,Z3585⟩⟩,⟨⟨Z905,(R (R Z4822 u78 78) u120 120),Z905,Z905⟩,⟨(R u117 Z1909 117),Z5746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R (R Z7049 u46 46) u75 75),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4033 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1158 87),Z5147,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u57 Z2091 57),Z5958,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7394 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4482,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z5411,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨Z3386,(R Z7691 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u78 78),(R Z4694 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1760 u106 106),(R (R Z5668 u106 106) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2678,(R Z6745 u111 111),Z2678,Z2678⟩,⟨Z3619,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4856 u78 78) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R (R Z5775 u106 106) u120 120),Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R Z7117 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4170,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1209 87),Z5176,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u107 Z2217 107),Z6042,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3203,(R Z7467 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R Z436 u75 75),(R Z4514 u106 106),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1473,Z5537,Z1473,Z1473⟩,⟨Z2499,(R Z6517 u46 46),Z2499,Z2499⟩,⟨Z3456,(R (R (R Z7737 u30 30) u46 46) u95 95),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4728 u124 124),Z758,Z758⟩,⟨Z1814,Z5697,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6828 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3672⟩,⟨⟨(R u68 Z1006 68),(R Z4881 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1978,Z5822,Z1978,Z1978⟩,⟨(R u57 Z2920 57),(R Z7159 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R Z4887 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1995,(R Z5828 u120 120),Z1995,Z1995⟩,⟨(R u57 Z2929 57),(R Z7168 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4178 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),Z5181,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123),Z6070,(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123)⟩,⟨Z3208,(R (R Z7485 u46 46) u64 64),Z3208,Z3208⟩⟩,⟨⟨Z456,Z4546,Z456,Z456⟩,⟨Z1498,(R Z5543 u106 106),Z1498,Z1498⟩,⟨(R Z2504 u111 111),(R Z6530 u64 64),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3472,(R Z7746 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4758 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1828 4),(R (R Z5702 u120 120) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R (R Z6839 u30 30) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z4903 u78 78),Z1076,Z1076⟩,⟨Z2032,Z5845,Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R (R Z7282 u64 64) u75 75),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4306,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1296,Z5356,Z1296,Z1296⟩,⟨Z2321,(R Z6174 u75 75),Z2321,Z2321⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7568 u30 30),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4626,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1623 32),(R Z5568 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨Z3531,(R (R Z7792 u46 46) u95 95),Z3531,Z3531⟩⟩,⟨⟨Z877,(R (R Z4795 u78 78) u120 120),Z877,Z877⟩,⟨(R u68 Z1864 68),(R Z5735 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4003 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z2065,Z5862,Z2065,Z2065⟩,⟨Z3062,(R Z7360 u30 30),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z340 4),(R Z4407 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1333,Z5398,Z1333,Z1333⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6310 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,(R Z7663 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z607,Z4671,Z607,Z607⟩,⟨Z1717,(R Z5584 u124 124),Z1717,Z1717⟩,⟨Z2646,(R (R Z6697 u46 46) u64 64),Z2646,Z2646⟩,⟨Z3594,(R Z7833 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z915,(R Z4841 u78 78),Z915,Z915⟩,⟨Z1919,(R Z5751 u124 124),Z1919,Z1919⟩,⟨(R u117 Z2785 117),Z7071,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4043 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z5156 u106 106),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5982,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7430 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4494,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1418 u27 27),(R Z5522 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6450,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3422,(R (R Z7704 u64 64) u95 95),Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4706,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,(R Z5683 u120 120),Z1765,Z1765⟩,⟨Z2684,(R Z6769 u30 30),Z2684,Z2684⟩,Z3632⟩,⟨⟨(R u4 Z978 4),(R (R Z4862 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R (R Z5780 u106 106) u124 124),Z1965,Z1965⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7133 u30 30) u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),(R (R Z4891 u78 78) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,(R (R Z5832 u120 120) u124 124),Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R Z7173 u75 75),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z237,Z4186,Z237,Z237⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5186,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2258,(R Z6086 u46 46),Z2258,Z2258⟩,⟨Z3231,(R Z7508 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z464,(R Z4558 u106 106),Z464,Z464⟩,⟨Z1535,(R (R Z5548 u106 106) u124 124),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6562 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7757 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z4763 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z5706 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5084 u120 120),Z1088,Z1088⟩,⟨Z2038,(R Z5849 u120 120),Z2038,Z2038⟩,⟨(R u57 Z2954 57),(R Z7297 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4374,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1313 u30 30),Z5367,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2344 u111 111),(R (R Z6218 u46 46) u75 75),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7633 u30 30),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4635 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5572,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2607,Z6654,Z2607,Z2607⟩,⟨Z3550,(R Z7802 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z887,(R Z4814 u78 78),Z887,Z887⟩,⟨(R u53 Z1879 53),(R Z5739 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,(R Z6981 u64 64),Z2753,Z2753⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4010 u78 78) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1120,(R Z5134 u120 120),Z1120,Z1120⟩,⟨Z2078,(R Z5866 u124 124),Z2078,Z2078⟩,⟨(R Z3075 u64 64),(R Z7373 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4411 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5402,Z1338,Z1338⟩,⟨Z2415,(R Z6334 u46 46),Z2415,Z2415⟩,⟨Z3359,(R Z7678 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u15 15),(R Z4678 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R Z2665 u123 123),(R (R Z6708 u64 64) u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3611,(R (R Z7841 u64 64) u111 111),Z3611,Z3611⟩⟩,⟨⟨(R Z941 u27 27),(R Z4847 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z5764 u106 106) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),Z7084,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4048 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1180 87) u95 95),(R Z5169 u124 124),(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨Z2140,Z6006,Z2140,Z2140⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7445 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4502 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨Z2492,Z6462,Z2492,Z2492⟩,⟨Z3428,(R Z7722 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4711 u120 120) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1789 u43 43),(R Z5689 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2696,(R Z6783 u30 30),Z2696,Z2696⟩,Z3639⟩,⟨⟨(R u4 Z986 4),(R (R Z4866 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,(R (R Z5785 u106 106) u120 120),Z1971,Z1971⟩,⟨(R Z2880 u64 64),(R (R Z7144 u64 64) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2016,(R Z5836 u124 124),Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R (R Z7201 u64 64) u75 75),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z248,Z4266,Z248,Z248⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5191 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u107 Z2273 107),(R Z6130 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3235 u64 64),(R Z7521 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4566 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5560,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6597 u64 64) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7762 u30 30) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z833,(R Z4785 u78 78),Z833,Z833⟩,⟨(R u68 Z1851 68),(R (R Z5713 u106 106) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R Z6862 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5105 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2046,(R Z5853 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2979 121),(R Z7328 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4395,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1320,(R Z5375 u106 106),Z1320,Z1320⟩,⟨Z2376,(R Z6254 u30 30),Z2376,Z2376⟩,⟨Z3325,(R Z7645 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1680,Z5576,Z1680,Z1680⟩,⟨Z2611,(R Z6669 u64 64),Z2611,Z2611⟩,⟨Z3568,(R Z7811 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z897,(R Z4819 u78 78),Z897,Z897⟩,⟨(R u117 Z1903 117),(R Z5743 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z7038 u75 75),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4026 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z5142,Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R Z5871 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7388 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4419,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z5407,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,⟨(R Z2425 u15 15),Z6354,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3382,(R (R Z7684 u46 46) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z639 79),Z4686,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1738,Z5662,Z1738,Z1738⟩,⟨Z2671,(R Z6738 u30 30),Z2671,Z2671⟩,⟨Z3616,(R (R Z7847 u64 64) u111 111),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z952 91),(R Z4852 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1949 u46 46),(R (R Z5771 u106 106) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),Z7107,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4150 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1200 32),Z5173,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),(R Z6028 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3199,(R (R Z7458 u95 95) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z422 65),Z4509,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5531,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2496,(R Z6492 u64 64),Z2496,Z2496⟩,⟨Z3445,(R Z7728 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4720 u120 120),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u107 Z1802 107),(R Z5694 u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2716 u124 124),(R Z6819 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3647⟩,⟨⟨(R u68 Z999 68),(R Z4878 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R Z5819 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2914 57),Z7150,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4899 u78 78) u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2027 u111 111),(R Z5840 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,(R (R Z7247 u64 64) u75 75),Z2946,Z2946⟩⟩,⟨⟨Z254,Z4290,Z254,Z254⟩,⟨(R u121 Z1280 121),(R Z5336 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u46 46),(R Z6154 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3261 u95 95) u111 111),(R Z7556 u64 64),(R (R Z3261 u95 95) u111 111),(R (R Z3261 u95 95) u111 111)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R (R Z4580 u106 106) u124 124),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z5564,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨Z2573,Z6606,Z2573,Z2573⟩,⟨Z3524,(R (R Z7768 u30 30) u64 64),Z3524,Z3524⟩⟩,⟨⟨Z859,(R Z4791 u78 78),Z859,Z859⟩,⟨(R u68 Z1859 68),Z5730,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z6874 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,Z5110,Z1107,Z1107⟩,⟨Z2056,(R (R Z5857 u120 120) u124 124),Z2056,Z2056⟩,⟨(R u57 Z3010 57),(R Z7349 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4403,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1328,Z5390,Z1328,Z1328⟩,⟨(R Z2395 u106 106),(R Z6290 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3337,(R (R Z7649 u30 30) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R Z4662 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1698 65),Z5580,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6678 u111 111),Z2634,Z2634⟩,⟨Z3586,(R (R Z7816 u64 64) u111 111),Z3586,Z3586⟩⟩,⟨⟨Z908,(R (R Z4823 u78 78) u124 124),Z908,Z908⟩,⟨(R u117 Z1911 117),(R (R Z5747 u120 120) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),(R (R Z7052 u64 64) u75 75),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4035 u78 78) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1161 87),(R Z5149 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2093 57),(R Z5962 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4486,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,(R (R Z5412 u120 120) u124 124),Z1394,Z1394⟩,⟨Z2461,(R Z6386 u46 46),Z2461,Z2461⟩,⟨Z3390,(R (R Z7693 u30 30) u46 46),Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4695 u120 120),Z653,Z653⟩,⟨Z1761,(R (R Z5669 u106 106) u124 124),Z1761,Z1761⟩,⟨Z2679,(R Z6747 u64 64),Z2679,Z2679⟩,⟨Z3620,(R (R Z7851 u46 46) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z4857 u78 78),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1959,(R (R Z5776 u106 106) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R Z7124 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4173 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1211 87),Z5177,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),Z6046,(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,⟨Z3204,(R Z7478 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨Z1479,(R Z5538 u120 120),Z1479,Z1479⟩,⟨Z2500,(R Z6518 u46 46),Z2500,Z2500⟩,⟨Z3458,(R (R (R Z7738 u30 30) u95 95) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z770 32),Z4730,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1818,(R Z5698 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z6832,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3674⟩,⟨⟨(R u68 Z1008 68),(R Z4882 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,(R Z5824 u120 120),Z1982,Z1982⟩,⟨(R u57 Z2921 57),(R Z7162 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32603 ok32603)
