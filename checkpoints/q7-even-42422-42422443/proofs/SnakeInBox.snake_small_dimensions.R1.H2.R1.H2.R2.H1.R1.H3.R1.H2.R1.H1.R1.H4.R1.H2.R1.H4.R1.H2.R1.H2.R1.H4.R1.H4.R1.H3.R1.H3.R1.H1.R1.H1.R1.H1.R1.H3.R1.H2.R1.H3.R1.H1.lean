import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 95663954804782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7674737329858134196246) (lf 1958125) (lf 1958125))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 138550948364346) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1022438074309378108) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 90170691190816) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 1728709) (lf 8560009903114404757516) (lf 1728709) (lf 1728709)) (node (lf 1153058409375531192) (lf 6936768496512700645414) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 17044242358287) (lf 9150611968144450551838) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 124805710831654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098192) (lf 1153009475066789902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 114361826410556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 12080382004) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 7010483408616565243930) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 113258757996549) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 1135009369001164858) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 1022438074980466758) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859795) (lf 7674674284960909033504) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 126452897726560) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447603) (lf 8486466156383682871372) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419007622332438) (lf 8117396131735627300876) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719069) (lf 1153035864956862502) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720663361889681550) (lf 125355869110316) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021045) (lf 1022435872064864268) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 1153024868229808142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 1153035866567475262) (lf 3195173) (lf 3195173)))) (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 3959791659) (lf 1144013269855240244) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1022431475763118118) (lf 14564270277) (lf 14564270277)) (node (lf 1135037413527748780) (lf 7969822186842263846938) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5435957263) (lf 11677319173) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 13825343566) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1044959922884509788) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 1153025968949411872) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644179) (lf 7527082316872943042590) (lf 3959644179) (lf 3959644179)) (node (lf 93696104730989123407855654) (lf 9150621000632472748108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 8560226075896518934540) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 8117504237917893689392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521290481808) (lf 6862999539014284247086) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638307647519) (lf 1044959917650018318) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 5903651740395191353366) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 1153040265822011472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 113257214492726) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1022420481854636088) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7969930273233320935450) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688721) (lf 16643981402) (lf 62125695688721) (lf 62125695688721)) (node (lf 941365585509941392) (lf 6936669403027247153164) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 1153049058693939232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241345549) (lf 117658348077086) (lf 6241345549) (lf 6241345549)) (node (lf 1116994424494424216) (lf 138546787516506) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555817037) (lf 5903651735997144842254) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260675) (lf 114361557975096) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 117659421818926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 1022418280818081818) (lf 5570617411) (lf 5570617411)) (node (lf 136904835899561) (lf 7305658333195195957270) (lf 136904835899561) (lf 136904835899561)) (lf 3309881)))) (node (node (node (node (lf 286731) (lf 3359055) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 95665028595758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1022421579755667488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 8560226081394077073430) (lf 1941675) (lf 1941675))) (node (node (lf 94567664820362) (lf 3416479) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915460010125) (lf 918836586081779770) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1044959920737026108) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7674593220167616217120) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 17046757502) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 17046683760) (lf 12550840499) (lf 12550840499)) (node (lf 2007257) (lf 8117306059743079727116) (lf 2007257) (lf 2007257)) (node (lf 1007675) (lf 1153018272770555942) (lf 1007675) (lf 1007675))) (node (node (lf 10551816850933027094542) (lf 98967589650476) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1548349) (lf 1022405085738827788) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 8117315068041846112270) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 1153040264479834172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 136351522422836) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1022425978070679588) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 87971265249306) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 10603446277) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 13690994764) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 140754334302278) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 8560118000500578123808) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 1135033558995271782) (lf 10805780631) (lf 10805780631)) (node (lf 12685058227) (lf 1035940071327088716) (lf 12685058227) (lf 12685058227)) (node (lf 118761685926086) (lf 7969840193544191967244) (lf 118761685926086) (lf 118761685926086)) (node (lf 141304224522429) (lf 6936804530807277813808) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 855771350710796430) (lf 138550008840236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135011022429913260) (lf 140754333827084) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 7969930266636251168782) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 17181425726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 13825065014) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1044959919260631078) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 7010609509406131847194) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 442375) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 14362034262) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 2097379) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 7674737335355692335136) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008776339) (lf 9371756724247253647390) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 9298122896727891165262) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 120955675049996) (lf 16711885015) (lf 16711885015)) (node (lf 140754603163838) (lf 120958090969136) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 11208532131) (lf 810743596478529582) (lf 11208532131) (lf 11208532131)) (node (lf 11732696719070564040734) (lf 1022420479572934678) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731273498665) (lf 8117261029244364079126) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375413) (lf 127557308317776) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 7516979254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1022435875017654328) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1153035864151556122) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269907) (lf 786437) (lf 1269907) (lf 1269907)) (node (lf 11216124826914795094032) (lf 15435874400) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912656949392) (lf 8117261023746805940236) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303956283609) (lf 1153018272636338212) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6241624097) (lf 126454441230366) (lf 6241624097) (lf 6241624097)) (node (lf 94905178124558541550600218) (lf 125351842578528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 8117261024846317568014) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 126455514972206) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1022424877887946778) (lf 14161633475) (lf 14161633475)) (node (lf 9150634525732254580904) (lf 96767089967126) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 12080037940) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 1022435873407041568) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 1153042460952985622) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 963872582355566650) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1022431477776384068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 6936768493214165762080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 963883579015348302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 7896134317226884448332) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6936768482219049484300) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7674701309857208188966) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 102266124582956) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124077) (lf 828739303894351884) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (node (lf 3375389) (lf 127555966140476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 963869283820683316) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1044959919126413348) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 8117315074638915878938) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600770206283894702214) (lf 1035914784774340638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 136353133035596) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1044959922079203408) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 7969840204539308245024) (lf 8389566517) (lf 8389566517))) (node (node (lf 1515673) (lf 95668115193886) (lf 1515673) (lf 1515673)) (node (lf 12416622757) (lf 1026932871938179148) (lf 12416622757) (lf 12416622757)) (node (lf 118211594469526) (lf 7674701295563557027852) (lf 118211594469526) (lf 118211594469526)) (node (lf 9445872513900345000124) (lf 7010609521500759752752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509830175) (lf 927836087681400876) (lf 6509830175) (lf 6509830175)) (node (lf 138551150149804) (lf 1022408384407977998) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563297027211302) (lf 1153035863346249742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 1153035866970128452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 15301640246) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1022420481317765168) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 8117414153830718210074) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 12482723845) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 14362214486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 5903597691702104670220) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800679) (lf 1153035864554209312) (lf 8523800679) (lf 8523800679))) (node (node (lf 102265185853586) (lf 1026907583170396190) (lf 102265185853586) (lf 102265185853586)) (node (lf 11511308765289750265880) (lf 1135020364117262414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 1153049057351761932) (lf 16711884953) (lf 16711884953)) (node (lf 141304291885304) (lf 1153049059767681072) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12013854883) (lf 1135002771930923054) (lf 12013854883) (lf 12013854883)) (node (lf 140200551768223) (lf 1022438071759241238) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500754985) (lf 6789122477532624715798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522869) (lf 1153042465382170712) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 113262180548666) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 140752723574840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510992464) (lf 8560280126788628873242) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 17046683744) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728707) (lf 6493974566855176880140) (lf 1728707) (lf 1728707)) (node (lf 141303956185305) (lf 1153024869706203172) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1279072875734843404) (lf 139648580960286) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 105016045559979) (lf 9298194966416557129828) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402717) (lf 6125039686479826386958) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 17181376568) (lf 3227913) (lf 3227913))) (node (node (lf 1026915284316102818) (lf 139649654702126) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11953940559313576148996) (lf 1022435873004388378) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893003) (lf 101165136543766) (lf 893003) (lf 893003)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 112162266251316) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1044959918857977888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 6051252716781923729434) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 102262098362426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 140752723673156) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8560081971703559094304) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 8486430127586663841868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 1153018271025725452) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050675216444) (lf 1153029267886997542) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014032031895) (lf 113261241024556) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810925) (lf 1022421578413490188) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 101164599672846) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 7969930293024530235454) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 9371972909123995729972) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 1022420480646676518) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 96767358402586) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1035922479140667399) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 13825163342) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 1044959922616074328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 1153024869437767712) (lf 2040053) (lf 2040053))) (node (node (lf 14564139161) (lf 9297942726354516951070) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 1144026463994642508) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348761) (lf 107761535320076) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884832141422) (lf 1153024870511509552) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521290481808) (lf 1144008871808598060) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705591) (lf 1022431474152505358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071984270166999238) (lf 1153042460416114702) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408175) (lf 114362497499206) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 16912449590) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 1022438073504071728) (lf 6107521035) (lf 6107521035)) (node (lf 17114718439) (lf 7674701303260138422298) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 13690830855) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 786522) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901350691461164236816) (lf 82472767504396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 8560280130087163756576) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813709) (lf 837756398552432670) (lf 2214813709) (lf 2214813709)) (node (lf 101716906541208) (lf 138546787385434) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388745191309338) (lf 7010438366023221690382) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249059064) (lf 104465953177656) (lf 17249059064) (lf 17249059064))) (node (node (lf 55528894275619) (lf 8412553062806469427246) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650795946142) (lf 1022405086678351898) (lf 139650795946142) (lf 139650795946142)) (node (lf 108807751456828358694338600) (lf 87970996813846) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 1153049062720471132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 1022425979681292348) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488242360368) (lf 1153049058291286042) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253523) (lf 917511) (lf 1253523) (lf 1253523)) (node (lf 97318457376912) (lf 138553766936676) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832836819) (lf 7674566187574735667212) (lf 14832836819) (lf 14832836819)) (node (lf 1153058410180968664) (lf 8117504231320823922724) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 34636831121435) (lf 86867861782558) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399583387) (lf 9372063007504822370404) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 7969714093854136991758) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 8560145037491505184828) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 8486430111093989425198) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 1044959918455324698) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 1153024868766679062) (lf 811083) (lf 811083)) (lf 3342661))))) (node (node (node (node (node (lf 286727) (lf 3391821) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 1116988373153300526) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 1022418281220735008) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 108861718052886) (lf 1941731) (lf 1941731))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511117) (lf 139650460008506) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 12617277500) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 1153011675298037792) (lf 958515) (lf 958515))) (node (node (lf 47832447049751) (lf 16912539772) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 139653412798566) (lf 3557187619) (lf 3557187619)) (node (lf 14832836805) (lf 1153009474932572172) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 7674638259462424887334) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870935) (lf 9150620975343705309214) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 1022395190134030348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098144) (lf 6936723447322287325198) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260687) (lf 8560226102284798001212) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 125356405981236) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 828752498033885220) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 7674566195271317061658) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 125353386082309) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 113263388508236) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 15235334214) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1859763) (lf 7969822190140798730272) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1035953267681312868) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 963882477960216652) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1153022669072302092) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719037) (lf 118758396592166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 855771900802187414) (lf 126455380754476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100906021037) (lf 1022438071088152588) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 8117423154432903200782) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 118760007204926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3375461) (lf 139271) (lf 139271)) (node (lf 3154468899) (lf 12482723894) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 1022435873809694758) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8117396139432208695322) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 11677319175) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 136353267253326) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 140752723869788) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7305793446681575456800) (lf 2007269) (lf 2007269))) (node (node (lf 3959644171) (lf 7896017198347805163550) (lf 3959644171) (lf 3959644171)) (node (lf 93696104703966975552176150) (lf 9298276018015710412876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297584074776) (lf 1153035863212032012) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358887615) (lf 114361021104176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805772432) (lf 98967723868206) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672815) (lf 1022401787874983958) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 6493947550754970746902) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 120960238452816) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 117654187327542) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 1130506872911527992) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 8117504225823265783834) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 737285) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 16912449626) (lf 62125695672361) (lf 62125695672361)) (node (lf 941365585509941392) (lf 7010456379322219577356) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164280) (lf 6789149506826970382372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241624091) (lf 10603937822) (lf 6241624091) (lf 6241624091)) (node (lf 1531963) (lf 1135043453861691482) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 6493947546356924235790) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 8560226100085774745656) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044227608580) (lf 11677679662) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 1022420479841370138) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129425608) (lf 91269531746326) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 1035923579323858990) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393167559) (lf 1022424878290599968) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 1153035863883120662) (lf 1958115) (lf 1958115))) (node (node (lf 112159850864778) (lf 3441021) (lf 112159850864778) (lf 112159850864778)) (node (lf 130304812884133) (lf 7896134307331279798330) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 140752723607612) (lf 130306960629901) (lf 130306960629901)) (node (lf 811091) (lf 91270202834976) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 927853682484691020) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (node (lf 1810629) (lf 1153011673955860492) (lf 1810629) (lf 1810629)) (node (lf 2072827) (lf 1153022670817132582) (lf 2072827) (lf 2072827))) (node (node (lf 88521357615255) (lf 7527082324569524437036) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 1022407284762116108) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 91268994875406) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 120958896275516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 138550545711156) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1022431475628900388) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 8560009910810986151962) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198697611) (lf 10603446279) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169870) (lf 125358016593996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 1022435876628267088) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131109) (lf 1153022670414479392) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393367) (lf 139646433361927) (lf 12416393367) (lf 12416393367)) (node (lf 12148170917) (lf 112157702963276) (lf 12148170917) (lf 12148170917)) (node (lf 118761685926038) (lf 8117414146134136815628) (lf 118761685926038) (lf 118761685926038)) (node (lf 139104127525053) (lf 7969822198936891752496) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 138551150198964) (lf 1022399588314824718) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 8117504219226196017166) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 14362001462) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 140752723427366) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 7231970438291049119770) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 1105974) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 14362083414) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 2097403) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 8117504229121800667168) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008776331) (lf 10603642910) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813337) (lf 9371909873022863589454) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 8560280119092047478796) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118554302) (lf 1153042462697816112) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11476967587) (lf 8412526041208705155118) (lf 11476967587) (lf 11476967587)) (node (lf 105015911243935) (lf 1022425977131155478) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642343) (lf 84672461881366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 17181573200) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 139646433230902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 1022438074040942648) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722695761) (lf 118757591285786) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1466515) (lf 786439) (lf 1466515) (lf 1466515)) (node (lf 11216124826914660876304) (lf 917600) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 84671790792716) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 7010609514903689986084) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241624077) (lf 10604118046) (lf 6241624077) (lf 6241624077)) (node (lf 94905178115550791936065562) (lf 126451354222688) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369947) (lf 84671925010446) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1153040264211398712) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 11677859886) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1022425977399590938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129196200) (lf 1153018271696814102) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1022438072430329888) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 127553416003606) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 102261024571450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1022438074846249028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 7674638256163890004000) (lf 2056437) (lf 2056437))) (node (node (lf 963853893275631750) (lf 113258758144078) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 927853679464792140) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587159) (lf 7674638245168773726220) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366109) (lf 8117423167627042734118) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014166282391) (lf 7527109346167288709164) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 1022418279878557708) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 8117360104038119899150) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 17181409340) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 98963563429940) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 140752723410980) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6936768489915630878746) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 86868935032839) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 140752723771472) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564533) (lf 8117414157129253093408) (lf 7852564533) (lf 7852564533))) (node (node (lf 1777817) (lf 7527055295275178770462) (lf 1777817) (lf 1777817)) (node (lf 134702591025317) (lf 1035940071327137868) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 8117423153333391573004) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 7674692308155511570480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509830169) (lf 927836088755142700) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 1022413881966198798) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 8117540248023215046670) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506477) (lf 120959433146436) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253521) (lf 3506535) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 15435874358) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1022421580829409328) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 103364428267546) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 12482723847) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 136353804124246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 6493893502061884063756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 118757993938976) (lf 8523800663) (lf 8523800663))) (node (node (lf 102265185853578) (lf 1035914782559354910) (lf 102265185853578) (lf 102265185853578)) (node (lf 11511308765289616048152) (lf 1026933971449806926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 5682272792713718054926) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304291885304) (lf 7674692312553558081592) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12013887651) (lf 102266258800686) (lf 12013887651) (lf 12013887651)) (node (lf 105015844126878) (lf 15234940950) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 7010483406417541988374) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408183) (lf 17181638744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13624270987) (lf 3473779) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511147) (lf 117660227125306) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 1022421581634715708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992432) (lf 1153042461221421082) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 15435874311) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409704) (lf 126459138850916) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728659) (lf 6789122472035066576908) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 7674701308757696561188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 7600977379558972555294) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 9371981942711529554020) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369933) (lf 6493974567954688507918) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 7231979464182001549372) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682362613922) (lf 7600977388355065577518) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 11953940561512800755716) (lf 1022438072027676698) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 892971) (lf 1153022669743390742) (lf 892971) (lf 892971)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 113261777895476) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 140752723378208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 6493974574551758274586) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044590043142) (lf 3473791) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 1144016568389992506) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 140754334285892) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056419) (lf 1153018272367902752) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 11363716799950966136882) (lf 9150512914241415659596) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 6936804511016068513804) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050138345532) (lf 8117504232420335550502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014032031887) (lf 117659287601196) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107765) (lf 1022424876948422668) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 7010609502809062080526) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 8117504245614475083838) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1035926877858742324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 1130506871703568422) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 94565516541959) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 13825212494) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 140752723837016) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712114357) (lf 8117423164328507850784) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 810734797969588254) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 8486529206778466173004) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 1153029266142167052) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 8117423173124600873008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521290481808) (lf 1035922479812231212) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576082975) (lf 1022435872199081998) (lf 34638576082975) (lf 34638576082975)) (node (lf 1071984270166999206) (lf 127552879132686) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440943) (lf 118760544075846) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 6862972516324592599178) (lf 17046683702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 15235153968) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 8117423161029972967450) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 13825531982) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365777) (lf 15301640282) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858317001) (lf 5903651734897633214476) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 1153042461624074272) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911067) (lf 837756399626174494) (lf 4093911067) (lf 4093911067)) (node (lf 136351858458792) (lf 1035953265466703962) (lf 136351858458792) (lf 136351858458792)) (node (lf 104576584816600607743361050) (lf 8117243010447808053262) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249042680) (lf 1153025970560024632) (lf 17249042680) (lf 17249042680))) (node (node (lf 55528894341157) (lf 9371783754641110941742) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 1022407285701640218) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 8560009908611962896406) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178809) (lf 17181769832) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 126456320278586) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1022431477239513148) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 7231862355198526914592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1482899) (lf 1106032) (lf 1482899) (lf 1482899)) (node (lf 97318323159184) (lf 139653278580836) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777875) (lf 7969714092754625363980) (lf 1777875) (lf 1777875)) (node (lf 1153058410180968632) (lf 118758262374436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 18144022421519) (lf 86868935524382) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 1144040757645934694) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 8117288046444081840142) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 7674728343549600366652) (lf 3244301) (lf 3244301))) (node (node (lf 56628003266595) (lf 9150512897748741242926) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840344261) (lf 140754333941786) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 104463671476246) (lf 811051) (lf 811051)) (lf 3211591))))) (node (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 1144009971320176686) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 1022420480244023328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 8117504223624242528278) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835723) (lf 3375485) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 7600977394952135344186) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960662733) (lf 15235252284) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 6789149504627947126816) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 17046683653) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 16643981424) (lf 3959873587) (lf 3959873587)) (node (lf 1810649) (lf 7231862344203410636812) (lf 1810649) (lf 1810649)) (node (lf 1040507) (lf 8117360117232259432486) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870927) (lf 6862972516317008347180) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 1022399588180606988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323032608) (lf 7674593210272011567118) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293455) (lf 1153035866433257532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3293529) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 126455917625396) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 1022418281489170468) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 7969714100451206758426) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 126452897726469) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123601455) (lf 117661435084876) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322920480632667160590) (lf 1044959921408114758) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 8117396142730743578656) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 125351842578439) (lf 5973155865) (lf 5973155865)) (node (lf 12416622771) (lf 9371909871923351961676) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 7010609501709550452748) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653533) (lf 1153042462026727462) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771900802187406) (lf 11543642156) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100905971885) (lf 15234859020) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 104463134605326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 120959030493246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204807) (lf 3391845) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 102261024309302) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1022438072832983078) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 101165404979226) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 11678048302) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 138552290541646) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 140754334482524) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 7674728328156437577760) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 810734800385507358) (lf 6107389979) (lf 6107389979)) (node (lf 93696104730988573316399126) (lf 963883576398102606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987383320) (lf 118756651761676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140754603163886) (lf 1153035865627951152) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 2617548835) (lf 7527082325669036064814) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 1022405086409916438) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755045) (lf 6936669408524805292054) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 8560280156475442823248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1812062219) (lf 3408241) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 6443188278) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1022421581366280248) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 114359544709146) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 737287) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 17046683738) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791199888) (lf 7674539165976971395084) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543863466033208) (lf 7674593222366639472676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093911053) (lf 10603986974) (lf 4093911053) (lf 4093911053)) (node (lf 94905178124558541550665770) (lf 1144052852273938522) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 6936669404126758780942) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 1153035866164822072) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499043) (lf 11677728814) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 1130506870898262042) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425576) (lf 1153012774138593302) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3440975) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 9150620984139798331438) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 1022425977802244128) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 118757322850326) (lf 2056431) (lf 2056431))) (node (node (lf 112161729912970) (lf 3473789) (lf 112161729912970) (lf 112161729912970)) (node (lf 130303739076749) (lf 927843784262795322) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 140754334220348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 1153012774809681952) (lf 811059) (lf 811059))) (node (node (lf 118208171532435) (lf 112159246467148) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (node (lf 2007237) (lf 7674593209172499939340) (lf 2007237) (lf 2007237)) (node (lf 2089211) (lf 7010609516003201613862) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615247) (lf 810742498443296812) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124085) (lf 1022408384273760268) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 1153012773601722382) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 8560280145480326545468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 139650057355316) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1022438072698765348) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1153009475872096282) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198828687) (lf 10604306462) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 126457528238156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1022438075651555408) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131061) (lf 7010609512704666730528) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 94568603549726) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447589) (lf 1117004865827717196) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 8560136003903971360780) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345131228) (lf 101166881374256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214846489) (lf 918828889500385324) (lf 2214846489) (lf 2214846489)) (node (lf 138551150198956) (lf 1022401787338113038) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798918) (lf 114358739402766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 114362363281476) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3408231) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 737334) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 828759095103651888) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 7674692296060883664922) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 126452897726518) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 140753059471464) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402512576650) (lf 918821190502891550) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279136309) (lf 113256140849230) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043033) (lf 1153042460281896972) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204511707326) (lf 127555160834096) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013838499) (lf 8486313017503677579310) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1022431474689376278) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 1153006177068728342) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424565) (lf 1153049061915164752) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 1144052852273938486) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 15235219512) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722499121) (lf 1153040262198132762) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1728659) (lf 1106016) (lf 1728659) (lf 1728659)) (node (lf 97318524526761) (lf 16643981408) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 8559982881516640485388) (lf 6107619411) (lf 6107619411)) (node (lf 136905641238745) (lf 7674692301558441803812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1279072875734892570) (lf 136350046027806) (lf 1279072875734892570) (lf 1279072875734892570)) (node (lf 94905178124557991190806554) (lf 1144040757645852768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 8559982882616152113166) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 120958627840056) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 136351119769646) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 936833391532834842) (lf 1613893) (lf 1613893)) (node (lf 1117020815994978472) (lf 7674674279463350894614) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 837768492777685044) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 15235022880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 17181098006) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 102262098313274) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 15235317828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 8117360113933724549152) (lf 2007267) (lf 2007267))) (node (node (lf 963857191877664902) (lf 113257214492679) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 927853679867445324) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 8117360102938608271372) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347548) (lf 104464745218086) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282383) (lf 837764096207568940) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107771) (lf 1022420478901846028) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 96766553096206) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 7674728344649111994430) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 1135006070466101300) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1022413883576811558) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 7674638252865355120666) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574581174406) (lf 918828887084204039) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656582) (lf 1022438076188426328) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980582645) (lf 103364830920736) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 8486285987109820284958) (lf 12416458905) (lf 12416458905)) (node (lf 12685058213) (lf 112157703012428) (lf 12685058213) (lf 12685058213)) (node (lf 53332287348809) (lf 104463000387596) (lf 53332287348809) (lf 53332287348809)) (node (lf 9335178535360133824700) (lf 8117414165925346115632) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830161) (lf 963864885774172204) (lf 6509830161) (lf 6509830161)) (node (lf 34638576148527) (lf 1022420479036063758) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 118756785979406) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 1153042464039993412) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3539303) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 917558) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1022425978875985968) (lf 5302214667) (lf 5302214667)) (node (lf 8523735087) (lf 8560136011600552755226) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901283135817486237712) (lf 7674485122781442850828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 1153040262600785952) (lf 8523800631) (lf 8523800631))) (node (node (lf 102264984453258) (lf 102265185058846) (lf 102264984453258) (lf 102264984453258)) (node (lf 136901614280873) (lf 1035941170838765646) (lf 136901614280873) (lf 136901614280873)) (node (lf 12765696388745191374922) (lf 5903633721598635327502) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304291885304) (lf 1153024871048380472) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8338730055520019054755) (lf 7527109347266800336942) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 16845553686) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227497) (lf 7674566193072293806102) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 127558113624156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 12482986042) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 1022424880169648188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111225344864161882050265136) (lf 127553684439066) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 15301738596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 6936696424625011425292) (lf 14430134467) (lf 14430134467)) (node (lf 141303956054201) (lf 7674728330355460833316) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18144022454295) (lf 9298077834343338311710) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648939) (lf 1144039658134306916) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 7010483402019495477262) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 8117423179721670639676) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682631049378) (lf 918829987938271278) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758931139) (lf 15234973722) (lf 13758931139) (lf 13758931139)) (node (lf 909387) (lf 7674692293861860409366) (lf 909387) (lf 909387)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 117659824472116) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 140754333990944) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 6789122479731647971354) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349391) (lf 1026922977138868282) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 1022431477910601798) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056403) (lf 6936804522011184791584) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1117010364392734806) (lf 3825410071) (lf 3825410071)) (node (lf 11363716799950764785700) (lf 9298086866831360507980) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12618104419557713788998) (lf 7674674273965792755724) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 114852565098911132447113276) (lf 114360350015526) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014031999119) (lf 11543461932) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 1022425976460066828) (lf 8389107757) (lf 8389107757)) (node (lf 130307766132933) (lf 8117414147233648443406) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522851) (lf 114361960628286) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 9371981916323250487348) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1022421580158320678) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 6936804518712649908250) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 1144008871808172039) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904807) (lf 125358150811726) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416623758) (lf 15235514460) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549861) (lf 104464342564896) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959676955) (lf 6862999530218191224862) (lf 3959676955) (lf 3959676955)) (node (lf 31339772698647) (lf 9150611993433217990732) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769369) (lf 8117504218126684389388) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884832141374) (lf 104465416306736) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805821592) (lf 1135001672419770412) (lf 10805821592) (lf 10805821592)) (node (lf 69823216705583) (lf 1022438071222370318) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044962122311188646) (lf 17181032462) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457327) (lf 17181491270) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3457387) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 112156629106742) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1044959919931719728) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 104463939911706) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688749) (lf 15435874394) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 6493947545257412608012) (lf 114912858316945) (lf 114912858316945)) (node (lf 2039929) (lf 127554087092256) (lf 2039929) (lf 2039929))) (node (node (lf 6241394715) (lf 112160789856286) (lf 6241394715) (lf 6241394715)) (node (lf 136351858458776) (lf 125351842578522) (lf 136351858458776) (lf 136351858458776)) (node (lf 12765696388194831515674) (lf 82472901722126) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 108863999754296) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 112161863598126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1022408385213284378) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659657) (lf 1153009475603660822) (lf 128108608659657) (lf 128108608659657)) (lf 3227961))) (node (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 103915728511141) (lf 12483166266) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1022435875286089788) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 7674584212968361459744) (lf 974965) (lf 974965))) (node (node (lf 1482905) (lf 16643981317) (lf 1482905) (lf 1482905)) (node (lf 1466419) (lf 15435956326) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 8117288045344570212364) (lf 14832787653) (lf 14832787653)) (node (lf 1153058410180837560) (lf 120957285662756) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 34636831121431) (lf 1144001175227203614) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911211163) (lf 9298276032309361573990) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 87970459942926) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 8117450201319434911804) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 963865984212058158) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 1022407286104293408) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 1153025968278323222) (lf 614443) (lf 614443)) (lf 3260743))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 1035923578652721198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217785703672605851654) (lf 1130506871300915232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 114359276273686) (lf 1941707) (lf 1941707))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 918836585008037946) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 16845865020) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7010510433512864399392) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 17046683655) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 16912449648) (lf 3691405347) (lf 3691405347)) (node (lf 1777861) (lf 7674584201973245181964) (lf 1777861) (lf 1777861)) (node (lf 1007707) (lf 96768163708966) (lf 1007707) (lf 1007707))) (node (node (lf 34636696838159) (lf 95669054717996) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1022401787203895308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 7969741115451901263886) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 118759872987196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 873787397950750854) (lf 3342681) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11342766245) (lf 12080513076) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1022420480512458788) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 8117288053041151606810) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 9060614149) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 13690945612) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 140752723689542) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126034062429536434) (lf 101165807632416) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1253527) (lf 126451354222599) (lf 1253527) (lf 1253527)) (node (lf 103915996995749) (lf 1026932871938129996) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 7674692288364302270476) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 17181229094) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900802154638) (lf 136350985551916) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916332548268) (lf 1044959917515800588) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 1153025967741452302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326245) (lf 1153042463637340222) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598023) (lf 3424613) (lf 598023) (lf 598023)) (node (lf 3959775243) (lf 13690830902) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 15235072038) (lf 15638077641) (lf 15638077641)) (node (lf 8523751535) (lf 1153022670011826202) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 1144013269854748677) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 139651802185806) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 15571116136) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 8117450185926272122912) (lf 2007221) (lf 2007221))) (node (node (lf 50031738740763) (lf 810734801861902366) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 963883577471844430) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1153040261258608652) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118554302) (lf 118759067680816) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87650737709102135901454371) (lf 7600869301964008489006) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216607263) (lf 1022418280549646358) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498697) (lf 7010456384819777716246) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309873) (lf 1153042464845299792) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 7516930102) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140421) (lf 1022424879901212728) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856913457) (lf 8560226083593100328986) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 1106010) (lf 1237139) (lf 1237139)) (node (lf 11215841098488869093392) (lf 15301640288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791167120) (lf 7969687071156861091852) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956283625) (lf 7674638258362913259556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241394701) (lf 125354929586206) (lf 6241394701) (lf 6241394701)) (node (lf 94905178124558541550665754) (lf 1035953265466703968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 7010456380421731205134) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 8117540271112959230008) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 125356003328046) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 1022421579353014298) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 6936768487716607623190) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 9372080992216517935150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151171) (lf 1022431475360464928) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 120956346138646) (lf 1958091) (lf 1958091))) (node (node (lf 112161729937549) (lf 3506557) (lf 112161729937549) (lf 112161729937549)) (node (lf 6936768500368374268044) (lf 927843785336537146) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1044959920871243838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 6789194540624220913696) (lf 679987) (lf 679987))) (node (node (lf 711652314142883974) (lf 112157702848519) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 139654889193596) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691524) (lf 8560036924712169029644) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056379) (lf 1153024869840420902) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282395) (lf 11543167020) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 1022413881831981068) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892579) (lf 6936768483318561112078) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 1153042463503122492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 927840486801653812) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 15235055652) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1153011674895384602) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 1026907585519583262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 13691125836) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 15235416144) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566565) (lf 7674692299359418548256) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319065) (lf 6641611579735509680158) (lf 1319065) (lf 1319065)) (node (lf 12685090997) (lf 1135019264605634636) (lf 12685090997) (lf 12685090997)) (node (lf 118761685827734) (lf 1153024868095590412) (lf 118761685827734) (lf 118761685827734)) (node (lf 9445872513900345131196) (lf 8560118009296671146032) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214846481) (lf 9298077842039919706156) (lf 2214846481) (lf 2214846481)) (node (lf 1135011022429913260) (lf 1022405085873045518) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 8560226076996030562318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 8560226106682844512324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 786486) (lf 11611234443) (lf 11611234443)) (node (lf 5167996995) (lf 1022418282294476848) (lf 5167996995) (lf 5167996995)) (node (lf 7449927759) (lf 7969840201240773361690) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 7516635143) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 126458199326806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 140754334580840) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 8560226086891635212320) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871821664394) (lf 86867861487646) (lf 86871821664394) (lf 86871821664394)) (node (lf 94300641405253634983526424) (lf 113257214591054) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 17181016076) (lf 16711885001) (lf 16711885001)) (node (lf 141304359002361) (lf 17181311024) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11476983971) (lf 11677384750) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 1022435872735952918) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243881) (lf 6125039690877872898070) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473717) (lf 120960775323736) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 112162668904506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1044959920468590648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 120956614574106) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 16912449632) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761491) (lf 1153006176397639692) (lf 1761491) (lf 1761491)) (node (lf 136905641238713) (lf 8117414159328276348964) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020239933452) (lf 138549069316126) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 105016045559987) (lf 138546787516512) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 1153006176531857422) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 1153042463234687032) (lf 3211529) (lf 3211529))) (node (node (lf 810742502202319010) (lf 138550143057966) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953832472922519257092) (lf 1022431474957811738) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 7969822184643240591382) (lf 909421) (lf 909421)) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 837768494254080052) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 16845635616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 1153049058022850582) (lf 2056395) (lf 2056395))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 1135009369000984634) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1044959921273897028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 96767761055776) (lf 2007251) (lf 2007251))) (node (node (lf 963857191810515078) (lf 117656804655190) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286629) (lf 8412643151291691417676) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 96766418878476) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 1153025969352065062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87421577519247) (lf 112161729380396) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094074925) (lf 1130506869958737932) (lf 4094074925) (lf 4094074925)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359007) (lf 108864402407486) (lf 3359007) (lf 3359007)))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 9150611980239078457396) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 1022418281623388198) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 8117360110635189665818) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 1026915279751708679) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 117661569302606) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 15235481688) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712114405) (lf 8560136014899087638560) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563942553) (lf 9150368773764572102686) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759972) (lf 1135019264605683788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 7674728317161321299980) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 103365904662576) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884619280) (lf 94565516918828) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576148511) (lf 1022425976594284558) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143297191) (lf 120955809267726) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 17181474884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646737) (lf 3342697) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 16643981366) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1022431476434206768) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 1153024869035114522) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 102262098051079) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 7674521151578461880332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 120957017227296) (lf 7986798679) (lf 7986798679))) (node (node (lf 837756402512576650) (lf 7527109338470707314718) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136901614280857) (lf 7516979290) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765696388745191374874) (lf 6124994650483552600078) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249059068) (lf 7674701319752812838968) (lf 17249059068) (lf 17249059068))) (node (node (lf 1351717) (lf 837765194242801710) (lf 1351717) (lf 1351717)) (node (lf 139650796044446) (lf 1044959918186889238) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500738601) (lf 7969714098252183502870) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473719) (lf 17181671516) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13624369291) (lf 3375481) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059301) (lf 12483035194) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 1130511271226540092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510795824) (lf 17181130778) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 917509) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 136354743648356) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 7231844329804901122060) (lf 14430134419) (lf 14430134419)) (node (lf 136904835801273) (lf 7969876235535350530084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18144022454287) (lf 963857188119035934) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648923) (lf 9298276031209849946212) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 7674566188674247294990) (lf 16913244364) (lf 16913244364)) (node (lf 3326217) (lf 104466221613116) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631073957) (lf 927837187193028654) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907840311491) (lf 16845586458) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 103364159832086) (lf 909355) (lf 909355)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 12080332852) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1022408385884373028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 6936696432321592819738) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 3539327) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994343) (lf 9150611983537613340730) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 1022435875957178438) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 126452897726554) (lf 5972893719) (lf 5972893719)) (node (lf 11363716799950966136868) (lf 8412679180088710447180) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12618104419557713788950) (lf 7969822179145682452492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224719085) (lf 8560226090190170095654) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7010483411371519295630) (lf 11543511084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 1022431474018287628) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 103363622961166) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178789) (lf 8560226103384309628990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1135006070466281524) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1022425978204897318) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 7674674281662374150170) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 810743599498428462) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 126457662455886) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071970524325265550) (lf 16846127196) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072821) (lf 8560145022098342395936) (lf 2072821) (lf 2072821))) (node (node (lf 6107160603) (lf 98966650126366) (lf 6107160603) (lf 6107160603)) (node (lf 34638307581975) (lf 9298185946023162839116) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 114358605185036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832075838) (lf 1153025970023153712) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805821584) (lf 810743594062610478) (lf 10805821584) (lf 10805821584)) (node (lf 69823216705567) (lf 15234875406) (lf 69823216705567) (lf 69823216705567)) (node (lf 1071983720075411622) (lf 1153049057485979662) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522863) (lf 118761215164496) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294652559494) (lf 3539307) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 33538393350181) (lf 963883575726948406) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 140752723509296) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 7674728324857902694426) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 14362001415) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 917594) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912791199944) (lf 6789095450437302304780) (lf 114912791199944) (lf 114912791199944)) (node (lf 66527500640313) (lf 17181179936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093861901) (lf 113260301500446) (lf 4093861901) (lf 4093861901)) (node (lf 136351858360472) (lf 1117018059967332442) (lf 136351858360472) (lf 136351858360472)) (node (lf 1810525) (lf 1153003977508569102) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8117504242315940200504) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 113261375242286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570601027) (lf 1022413882771505178) (lf 5570601027) (lf 5570601027)) (node (lf 136904835899593) (lf 90170020102166) (lf 136904835899593) (lf 136904835899593)) (lf 3277113))) (node (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 136351925076026) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 1130522266342981692) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 8117306070738196004896) (lf 958563) (lf 958563))) (node (node (lf 12080840850) (lf 16912449541) (lf 12080840850) (lf 12080840850)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 87970325725196) (lf 1810643) (lf 1810643)) (node (lf 1121530463204868280) (lf 1153042461892509732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 34636831121423) (lf 8486529181489698734110) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 9372063008604333998182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287299617) (lf 8560009904213916385294) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 8117504244514963456060) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 9150548926545760272430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649893058) (lf 1022408385615937568) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 109412288176133264657432618) (lf 107762206408726) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p34602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c4c4512987260e64509512780921dc443a87c505d11e163e388350f0929b6096810e941f106c25f49d193a229b450747d590fa1f52892c6b310e321f443886908f970c6444487ca8eff22043bf512390a21fa2536c3b514d91de6441877893a30ee41de89d0a243037c02f47a18f421dba88fc8510f9d1f4e7f787d2a23b037c0e1511b8a8a1dce02487731045445e88b8770a23310c4091857f0a8a1364410c821222f21d4409511580720b523d1c8750f45444e06a805e906304e402f47418a9214aa0a9c6d309da155c41888410fd622741b485f70e8105460a9801b02a144461b4910b0ab9443e06f81c100b6139a886c311061e429285bc70d0cc242da885c7ed0fe620ca3a3c70d0cb21d1a884c70907724342804c585201220a287cc6db21f1423606e81c0903321f440c48598bfe19c4846885890b7192426285ff10b6127a408c8411021406e38481450ad2406a835c7f30fd92146435885091271c241dc906a8e77224c3f187050e761a241b25107a01e2212882c2d70599440e2768554a203038427490ff80ba0bea87ec8891071202644a8808a0e3162c83850fb8da2193439c50f982060d1287bc4030b5943d61fa8026a1e715bc319807d200d43c622d848ca1df110c02f50ed8ee601223eec8750fb943ae11985ea90b7216c444880a904b20943f0c8350fc1147e276851e8ed71dac3d750e9a0da1ce2873c6470e71217642e85fea1cb01f46a747658eca221a836c56b0e0e224c44b876b0eca2214415906d0be21c6a843c70708a218bc84350e38ed6221438b50e184a6187286fc0ad097543661fe848ca1ab1c1c41f90d921a94376277852aa1b71c3c1e686610e99436641487390ed619f44428714a1af225441450d58e0e15642ab85f521351cfe382873ea1a720e42c250d18daa1cf241fc7031126225c3b58765110a20ac86847678ece20fa82bc04920ae0d4a868c5590aae17c43408714a19f03bc0a750cd81de045a865c6470daa1ce2864cf27067a3852863c15f1a6942e631890b90e71431627884f3004d0bde38783cf0e990bce17b805505e5430e32a87050daa0f0c39d50c188c6118401350bf8e0a1b44326873a8b63162c2d850bd8b1e196c20a85bea177116c84550b98f7e1c6a85bc3cd0e8d42d611682270b4542ce2c78593041142c63b588590bfd42be2ff8885112a21623d9c80710821eca856c767106142ae38290a90e2a3ff6442876b1052224c7fe50a988a6194c382867d0d021ce42728554a14f222441550a588be117401344e589ca20aa851c023029d0fa6353807707d203dc01350a1874618f4148509f8b8616ba84ed0771131426e3438738a13316442c98026a12f1b4c39c480590d6201284ac627098a113403e8472a12719cc848c88711122192847cfe110c51ede31390730ce61edc846c89510c5422e31f9042a11311443829087912e1d9441588930ed622142b387150d021552842c64721071c1439d50818c6e187283fc58d0d7a18d42d1507d815a094c1e582d0a0f7094c16850798b1a18e482147bfa0c2224a3b4c7690f7d1eee3dd907790fa213a83ac245055141ce11f82dd05510d761ae85fea0e3100c2d8506f81b20be282fc74120be0aa2800d0010e81400e0a29002a0db1c1c2b585550d021c62835c30506c90a762f985fd0cee0a742505069848a0c141b647398e0a1ce2832c55508e6419441450679126419644a8800a0c720a4830c89511091ef643587bca0bf1ef4435889aa0bb081c32e820aa0b700f4103865d2041416607680fe86a30d4402490578fbe1dce4308772a0ab0f8c20c5053844e07240f9505181ba070a159c03d04520acc103504f85060222076c0ed01d61a9a826c30906fd412e098805ea06f16d421e90368b6f163c2db861ca09307240f85047807e0f9422d8416a08b08a411382909d873b0c21284231d893b0e764842b1d85410e387824d0c39410632d845b0c3940de01e9036a07f00f4115805ea07b03a407f503b87a619841eb503981d2409609880fe8003086c004800104be077481282e6a06f082c012841aa06b00fc21e805ea0673b843378ed0a063163c817c70d0d4d40b61448088a0570cb41ac50298112022c31f8290a04f0dcc0a650258f861e8644187a0a043089c8105023826a0702810c03d0392082a80fc2b3007a08a4106501d8e061f8c3f5876b0ece221441885570ab21a042f8871ca0370dac347855aa0331c2c31a86bd0e5d405e38286d5078a1d0280ac44700bd404e438887d0fcd404633184bea01f22543f1500d8e0a0c1436a836d1fe21cea805cffb0b01402644a883689cb1d9444b44df89be015c2725007898611342395005881e009a3f2c7050fca1fac3b28767112e20c439c85f50ab109b6319826ca0071c141de8655048a1cfc800cff106d13ffe0d182b7034116862c685a09ffb1c1432984530e721a1c2aa4ffb9fc220da7fcc3f7004d3fde0f68ff58b1a0ff42d34ff38d6218c41cc87169fe3225c7f7c8890fc909b603e826c9fdb0c041b24feb86b63aaa7f4c4c30b013f9e22185ea9fcb1c14414882b0ed61d9444288970e2a17bc39c435d9112216a1adc35d00b20d6a7f1c30506d53f8644a88929fbf1afc39a41bf80fa05ba0dec1bd00a606fa20fc3e5083d3f762268403093d1796029805905f5178e2f1805d0bc9) (ReplayFast.packedGroup 6 0x8d41ac481188a613b44268853214e204440e855d094a060429051b185a20b4c128820a8f53147440c882c8edf1ea43b751afa34a15628d6c30106cd46ae03780b6a32318dc8c851a98b1a41628d3c1ed066d417e82f8fdaa34b418c38e51a38d8616828d0c6bd0b41436631b90d8a33f18ec396519d8ac21144434519b8cc21d128bcc56122f14666330874a837f06c40df51978ada46563178714a32718dc361919187fa16828c7c4c310e94636317856722f6462e8318714a313441c1b4518781aa02d28c2c80f105d460e31d872ea30314dc7e9517f8c7615d4396517d82ee16128bdc4ed0ace45e62288554a2ef36040be8d5ea2e708bc0fb515f8d6a1bea89bc2370bcd44662298554a22303bc08751038ede1ea417550f781a2017a868c5370dc142e6122836ca11308dc2f550738cbe1d12406c80d20d3206428e506581a602d225bc60f096d417e7b886df1fa540ae1f1841aa04f0d74426435182420d4280dc7092221216e226885a853b195c14e500d8e0a417a7f6c70720c93f8e01c91729fbb16348af4a0f8026283a7bcc70321712256228901a82a71c240a947b785ba1eda444c12f20b1220e065911891031b5c87b487d8c46422243dc3b9201921d63278fdc90e71c3c89b486f8e123fb2435c7051ef121a6383910290c3192c839485f876a41a242ec70521a1215e118902a909701a481343698e120da22ccc5890b3116b62c585ac83bf00ac0ef41e1805607820eec02b03b90fbe01683ee87e300b41f8407f805201fa083c033020d04260198108820b00cc08240958062025204cc0310131025e0188096813700c404d4201806a08020ffc03503fd0fce01683f283c700ac0f148458e123f8a203c037080d102601b8408880b00dc202473d8e0a1cf22d7c58b0b5d200e4448802908322244224775912a1dd240bc89510951ff644a88168f2f22543cb401190c200423d6c8610f591e0e43087828fef21843fe47f390ea1fda3d5c8750f551e2e43a878a838f1fcc0e347d98fe61f623e8c7f30fa11ed63f987b48f2b1fcc3ca481d90822072403c841100d1e4e4208792908f21ac42e483590d621a2413c87d10f51f3643e87cc8ff321f442347f18fe21fe240ac7f110ad1ffe3f888268feb1fc440a47c78fe21ffa3d4c8350f8d1e9641a87a48ebf220c3af479d91061fd23aec8810eb91dde44087a88d2321cc348477590de1a422ffc85f0bfd071e3ce81c680931ddc024476f8eea01223b6c76f00911d863b6804880231d8400847638ec600423afc75f002140061de86550e0a051412290008fdb1fb43f9889f2105427e322858b213d20ae1df814706ce1a3c38283690bfa1a242fb9083112e2224415855c86cb1c241b2436d8e120db21b3c70906cd0dae384836a8e2b1c0c38a471d8e061c7238dc7030e35156638385588abb1c1c2ae45558e0e15522abc7070aad156e383855a8b3716242cd5169807e45a28b2c03922c929b601d8a6ca0b7089c82d505d807a4172827c0d9209d3f7e3858fdea16b163485a5055807e4152850c24d214141f6331907ca19b00ec86651758ca6425a826c70f209941261139048a06f08b481b4207807a081a104c03d0411082e01e820a841f00f4107441b807e106a20cc03f0831105e01f8416883b00fc20e441f807e107a3a4c70d0e911d2e386874a8e8b1c343a2474d8e1a1d32106c03d04190e1e38783868e631c2c39841d58b2607521f5c59107d502ce01c80b2816f00e405b45bf8b1e16fa088c03b0221044e01d8112822f00ec08b41158076045205ac039016902be01c80ae816300e4058410f8076043a2d1c58d0b4516962c685a48b7b163c2de45bb8b1e16ea2dcc58f0b710dfe387837e87031c3c1c043838e1e0e0a1c2c70f07093fce3818ff28b4f16342d347358e161cd2399c70b0e651cbe385872e8e5b1c2c396516b807245aa54bc703152d42ce01e90b29a17098c12f8d0a8ebb1d740085173815e01c48b8c0730c3945be58389ef05ba26a21f3c41b0b220f9c3534f8989ea13dc0134f859d723e142bf8f88a2db18543098079213145ae06a84a922c945a61f28418a2cf1a5437c516580e602c28b1c039007a0b3a54bc7070e122a5a8b0c62d03b609a28afc5930c2a07cc149515d9b4e0a8478b515b9faa3bf42cb8fb2a2b31ae48abc5490df939fe76385971cfd283e00f8463141d455623180a900f1454e09b81c2a2a304b409586fca29f1a6437c86fb02720d628a6c6b909fa1a9a8a5c45b09754526580840315a9451e0098015029d44f64b781b115dd43f63f687f32279438e38190e28fc7162c32886d90fc5221e87e88868fc707f42d7473b8e061cea3b5c76b0fc51eee3dd82a8a28b1abc31487178e061c5a3d8c86b0f6141862018ca28e331c0c38c4fed848a3fb27bcc4ed0aad1cee38b90610e753dce7b98f78901f21ac4074f738b2e3dca871d0e30fc5450e29186a6a2830c4c353513f8e1209141da8364a27b227c85f484986321f3e424886b0f9d44ee3de87e8a027404c34851398426312289bc2b1056e0e1a414c829112a20dc2c0484f909e21f440651358a9214a2899c86b109142e62b190b8a2632554897c3c514851dc643a87710091135e26b9117a22e01223d0c0490f420772896c84710fa222a40fc81f0f1322043c4512b90a220ba894d1291322)) (q (ReplayFast.packedGroup 6 0x27060a289c0917f188c32386b91fee4d241c485710e2a19f435786b11396271445f91f907fa464431b85e1139a169c4e485c12156435439c89c70276226c22d933710a220d40f785ad0ce2093483c840109820e1424b86a50622021494b534f8b8616629a6c8350ce53fde31193490d72188c2b8839d0e2a1abc4ee89e71fee261a9a5c6b1071e1c5a9a4c5710e354d1e84787389fef18fc7fb52478c72491a9a2d08f0ce14d0e3f181fd268321543ec8344a67f137c27480d5097d4cf608980f381e603c4353533b80ce033c044808b25ae02bc986c45b0cc64c32007c00f000e127404b84050f8e1e1a99cc2050cba0b3299ad3350ec1125e300860f0921123e24b8607091d11f6245847d0c394cde1878257070908062d58200a66b1e243bb810503fe05cc14d80aea667182430d8492a663111c27444bd8d8a169a25bc4b709794cbe01b80331c054cb632c874ca65715fc7e953298bd64c9e02c8552a64b0384274532380a6154a990c0db09cd4a2e02c928a801b041400681fea63f0be411a82370e014c7609a81c2a63708d417c5319887a107298bc1950975452e32f914aa62b04dc985931380ae070a988c66107a21d2a987c6010c1e124a986c63f24bd4c2e09b8552a61319bc7ed530780ba0154273530585f208bc14b530381ba0be402c81c2a603035c8a952cf8c464b3a97fc0e109ce4bf602e82f8a5f7181c30d8290a5f318f43608734a5ef11ec244861ca5eb08740158033023a43b2979c4ad01654bc607a806906ee0552977c0f50d4d4bb625684e6a5d707340f952e9865603fa973c227040d1dee3bd807ea5cb01542f352e38b6a179a970c4ad25bf035427152dd80d2022a96dc075029d4b665788ab50ada2c3a96bc067019e02c296ad08325a73fc41b250059f124adc294810d20094b4611781f2a59f424c38a5299a1824a62966c17b02364b0407287810f16041a965ca2b13520e2c54052c9904e1b8a963c6cd0a6e1472773c21504263b9a962c0bf017a3a4a961c131065e0d82960c065012d4afe06580c11ae54af62188cb09887327c62185ab19713ebe216843508623eba95dd23301354ae602d805d06bd4ad602a92b4a56f3e2429552b580a60d7a155c24505554ace02d835ea05710dc81552b1904e2262957c1c503b94ab613f81f0a5570e341cb8990a553034c17852a78e7e3fec2c252a5955e130c5605117870a445c1c046bb8e1e0c2435d83850c2a1a9a951c24d253e4a0a950c24d07054a7e34c8384a53b1efc38d529b81ae023a94cc65b0c394a5e1f58026a52b01a40a75293819e023a6bac1811ae94a4636083a106121cbc304838490eb130c5914801898643cc43a880910014a3e10f90eca51b1aa438c528b80a60be2944c253070d11d62288474a50b43b494252878caa28223c8d0d70f214a164118540a50718f41d1872ea5031a1c2fa855495132a3c2618a88a4ff0efc53e527d8c7a1cba92ac6c924a949ee36386a6a4f31b5452a485da15a227442e8a54a01b195480652778cb610542dc5275889217b2939c1db0d66166a42ec3c510b949c62fe836ca4db0f1c936526f871e21ba936c6550e7d49ae37385b8a4d31b043975227a44e499e914872ea4cb1ad437e526384920a52930c24905a1497e124861ca48b18bc922525d845e0be292dc3770d4d49662728558a4af1f143ee8352a34f1b148d352558e2a1efc39e50c9a1923dc2929c6c50b4142d635b90b4a4a3019c013524f8c621c52505c6551415054e0a281528e3b1ac438e524d87da11d2925c62f23494926093810ea48f07b42d152458c6226b2921d09d0fc549062c586d910e148fe2e085baa47b1b0c7fb523b83da169a91cc39b0d621c6291bc117219a03c41c052358eea2212919c7710f0148c630d8294a45f0c141b3522d836238b2550c0d7092128fe9168a3f071a2a82916c39b072a285a915c22b041948a6300874aa44f1a643a5861106fd26f6913839b072e26f2913ca3f073a2632912c5651dad0fa63a183e92085070602b81c0a44704d41af522180a613a290fc13d06cd48761b9815090a7214c3a6428b8516187290dc1ed0c72169a90cc3a10e69485e180836aa42b09041b452138cc61872908c24d06fd483e18486a6a22f094c1ec44d58866089488b84d4a41b42b444e873ca4171b243548fe4a413225c3b28714a40f18a43578714a40b01c405b5203849a4132900c25723ff096486251fd80d602228fdc5690ab105be3c9816ea3f3176c8c851f78cb21d127f2cfe50aaa17c42fa87150f7e1ce28facfe10aaa17d439c51f3803a0c4a0dfc561027e06fa8f8c5c1080216e285ac5db216947a68568556a16b16e42de86010cba42d48f48206a3df1efc38b51ed8cba16e28f5c1cd03dd47a60e485a2a3cf0f8c20b51e58e2e441c1b351e38cb210ec22485b8a3c319642df85b9045a17b28efc3ed23bb13bc287409d84aa027416851db821e006c05b51d9845a081a8ebc13106b14756076832501fd474e85385548e3b0e6c38e51d183623b7a8e7c3ef0fe201228e6c6350d7a1cb28e5c8810dc2472640b8876a38f170437043fb8c6e0fec2d051c584a60b528e1c347066d468631a91a0a38301bc05751bf8d6a457c22486fca37b1d9443c51bba36a1be28dcc0ef236f04ac08751b58472179a8d9c8271059214e3088382903b) (q (ReplayFast.packedGroup 6 0x331a5e5c03700662f2a9fec0c922054fee2ba84e8a7f316342c785e2a7ef006c07f53f58e5233329f9c12b19754fc6601857b18d532ee350852a98e3333465d86df18e14fbe9f7858d0b1e2bf42e28af4a7df16342c793ed8b96174c579408180be020484c53eb814612ea9f4c1b112d54f9e2c7859304154f969f2857f0afa32d29f2ccad0af632aa9f1c5fd0ab54efe28286fca1fb16342c9823303e542fe11c904a9fbb0514477c4ed0aad05060a087c38e5233223afccbb196615fc60d45c988fe050e21f83fe828318f41d2814102864f0c9e24587888a4c8c27341438b1e16342f18aff15ee2c142e1859882831a5431e872d0e9e050c1d183a5028107ee02487f107e505060fd858d0b1e05044848afb16062c242e185991fba1bc42c3856515c9161e3508695182632d42bf8cad088e036c27484830a1d05060fd858d0b1e050457e88f911ee2bd43af85990b8e17242c387c291d7225c7f783668f87097460981b3036a440c62c82830f864fa23afc8f711f223ec0fd825d0b821bc47ee82890506161c6098cb5185a31640d981b50afe086c8818cad084210b406d84e90906324a2c3c56515bd05060fd858d0b1e050453c8a7b0c42170c2cc86f10b0e17362b28a748b0f191c6098cb50afe4d1487d414183f60e2412e85cd0de232f49e485870b1a163c2b288eb0bce084481e875f143e239456d88e3149a0ee40a048eb8d421a549f348e98b1a163c028804f0bcd173634a85990b9a4f7c37f87c30aca23a42e190390ebd23a62c68ada8f87304c5d1815920722fca2e6c3890b1a163c12e82830f8623bc4788a2315e617342e788e9182631640d981b50ee21f1417383bd21fa21ba474c58d0aca2b6a3e1c58f0b8623d49e6875f8b1e2b740a2856517e516666608c1902ba4f445fc804d2079050e1d183a5071216342c7863d04ba2bb49df8cc90e5223b45738ae914ee2bac2e181fb1fba0a0c0a181d9a7a230620a1caeb14421a842c6858f0d2a1bc40a193e70bcd050e2c78ae90b1a2b9c47588e90c1618542c38211045a05041d983bd059a27920a0c5c30c42193436886b306021c1485f889b1132225c899883510e23fbc2cc859b0ce219cc1ef886f06ce076406682e7028605043af87c29fbb18549f293d10de64fa414982331fb907ee0fd93e2a7d31a842c6858f0d2a4f7c37f913727cf110c28753e38d2a4f0c9f153e5982630645c493c902c240f45ec53e3a7c6070c9e486fe98cf30942cb8c66a7c74f0c8a953dfa7be304c5d18159271e2fca9efd3df171205749c78b86a7bf059c0b0938f17b14f46660815d27a14e963b893a48edf1dbc17350618b1e2ba430586130d4214a425a8acb20c22aea09cc13900be08d49ef53e187460f5a9efc23105254f7606d84e0a7b710e425f53d98c16184c350858f007600e401f89210a6212fc48b906112254f5e11881f2a7ab121c181c0db09d1090e6518cb70a2e2f4a0fdd3c32639071e12181fb03b20c0c0e353d384720d629e8cbf91982059c9e7cba7279b03a49e5c06921314f262c6858f278f016c02c85e6a78b04bc0e153c380aa037406b8fdca78301540e153bf95e22bb4305874f0e894ef6419906b06cd4eee2298558a773111c9dbc0e109cd4ed635e8734a767191c3649082a48f1b1492353b18ee614fa9d7c6010c120b429d6c1d106254eae31c85a0a753039c07f53a78a4e1a9a9d2c799036d4e8e115820aa743039c0938112a73f07240f7517f8d7e45fa9cec0d901114e6e1538f00a58f13b49635399861e095c1bf5397825e03fa9cac5bf23b216e29c9c5a7046616824f9c4cd099227ca9c8c63f052d4e3e099903c938f1aac4e3526ba4d61a9a9c6c0d901c212429c5c6eb0d4d2a8606f8aa0a713035c2495387807600e40d4538581ba454a9c1c6d521054e0611881f6a6ff1ad4941537d8b1e49ea9bcc3a124d149ee277927aa4971b4c2769378a2f745ec2b3924aa6f747bc39c537589da4dd29bcc5631fc922062c58880a6ef418c2ad53758ac64dce38a906322314dc632f82f6a6df1b342b18537237b1c548de86e08eeb0bfc36d8774a2fb132422986490c46158c38a888d110a223c40790d70ece12848be8558a6db105493b93650a6216fc536822d0042081a9b5c1031bb1472e324858b0b96472a9b4c81711094d9e44688350ce14d9620a8528a6c718e414a536189824d7e2e08670a6bb174c370535b862e166a9acc5751fbd41062c790409feb1b0c7fa47798ef21f0a4e2c9c50dc14d5e84185f706c94d563719353904e219a9a8c23303ed4d3617f8774a593176c37f5297901e127a91ec563223242b4447871aa477075c2d34807900e21b28ffc6470c4a133433851c38b82464a8cbc23906bd4646352933723fe0e1286ac63f247942ae44d889920f344cc413859b0dc6075c8e148bf917e27927fbd34d113527661fe8637066a169a4ebc1ed0c720a4245fc623117e15c438a86a913d927564208864939b4b2444c49cb8ba6166c4e286e2939313bc2a949c78ba616624e2c84110f122fe45f91970cfa278c323887d0e71261631b848d092a168406d85e10bbe017a45fc8bf0c4626144eb89c18ae20e5438d49858d7222fc31186470ac6435438d87150d5e1ac44c2814513a926164e08395073a26124e0c9c1138e0ff44e249c78c7e48ec4e2c14513b1) (ReplayFast.packedGroup 6 0x3fde644815b17f1325e34a8b22981714146054c91a84e4f2a100c6150401302e30a86950ef61bfc81c93cd06620a5a5dcc58d0b1e1bcc3788bb90466179c21e8447283641825dcc6a30d2a0cdc37f93c901fd2c965928a8314b60edc4b84b25a2620ee41df894a963f29dc1dc8a4e8ef7014402584e928364f623bbc3bf127d0fce05e8bb883c718f40a086152872078a100c29728860a520f1c63d0d2a050439a81e30a16302a0f1c77b17fa09740a0863d0d2a1cbc30a8a3705220a5c06c8b1f1832087c3a787350d46163c2c98597085e2c9411a82f90536324418a81e3285a082c3cf87a7070a2ffc3bf87770fe207141008c0d27aa303c64b808b08ca0fca64bc29b0c1618540308067175e0b54060809502e60f5a648d44720492c9660c8bfd0b2e3014351858d0d2a300c19b831714452c7e5fe802b180a1b74351858d0b1e1a5437991370de24f2411b903518060cdc21084471822303418b821d181e049401b8353144e28843ef84d121d91dee0a0863d0d2a1cbc51b86dd0e6a16342c7877b04fe300458f8c0b005a2c9460c86f321fa08cc60183151922179c1108353084210f422387df181a303c01b80cd21d92c960a0863d0d2a28dc39a85c1284a2c8e28286fe964319bc6074b1f8ef609fc600863d0d2a050439a858d0b1e1644a1e8443087e10dc60c8c0f181a40843378bff0b562bf23bdc1410c7a185414a9443066218f430a8141052a0b5c5c486950e5e28dc3a787350c261a842c6858f04ba141460886ff0b8244dc474843d0886111c2108c0d1816303c24883dd08d2031c58f8bc501ce42641f780610fe61dea58fc1010a2e14b45908b25163e2c8c3228ff721f532461988c03024a14146084c758b1a163c57b8af5183f172c5794be9906a20ba5a0c5c316812e6e6488c97085632c254fcc1f227230c251bcbe9289628dc54f4b5f819e019c0574a9f8c7a18540a08291153e07ac040c63d02824d6407e80fb284e020254fc1410b1a164c31e81f300aa0164a244a37a8961a8c30a814117360e142c8858d0c7a1a5439a8be9287a4fe4a08942304fe511451b850519122f8c6138c7518fa165c36f8a9f028a2d7aa25cb9b27f25044a11863d0d2a050439a8615052a28dc881cbe302b22e525cdc1410c2a18f45cd9103052e08bc14a51038c7a05045cd80550d2a50b439a4b9b8c7a1a540a087351736012ca16804b002a004c31e81410c2a1a8c14a914702aa0dfc1e582f8973716442c6863d0d2a050439a8be9287a4fe4a0894230c2a164c881944b01a6036414b81f3062a1414a2681211736322463e8435289d512e31e81410d2a1cd45f4805f285a046431e8141284616442c686950e6a2fa4a1e93f9282218542c78593052e07cc18a80e9024e04cc84c806100de51345cd8c8918ea2e5463e8bb5179210d4112802d01861b7c018817b0ec243b43bf87df012a0d3c14d833d041230e25cdc165174e2e6c5d08b83086a0894a25544d98c205945c94be9a7f25044a11863d0d2a050439a805100ba10845f4944d191231849e6944f8242089430a858d0b260a5c5ca81f301d200a40618315213214140378c7d176a1b7c0189056a89b18542c6859302ca4f3414b8ba7172607cc074822502420c5484c850b0a0a01bc5cd8ba11706512e01686df006202f482b51038c2a4f3414a4be98842017402b93f92822508c31e869502821cd430a858d0b260974a22812128960a54148850b03e60c54881815b17f22f7c5f48225019200b42ba808b00ce2eb42828031289a2fc2881c1210842015c0288c8918a231d411280c9005a513c0459099090e039c63d8bc90cde00cc881544f844a10840338bb50a0a00c463e944da1da1b7c3ef8352a8970504a08805b00ae4fe4a11863d0d2a1cd43518a3717c605645ca827f066e512607f944780364d640454a37a88a1a8c2c6869502ca056c5c38bf904fe142c19b8bdb17d2141418b859717e21b7c51b544598c2056c5f04c7998f2056c5f554438b1a164c96854118c7a1a540a087350a0a5042a20c05b262550fe31e8695028215d439a543d8aea0ffaa08d4230c7a1a540a094110e5d50e6a1a812f20a20a52a08c615282250e4a1a8294a823163c2c685e31806304460c86df282150ee06e93c4a873182c98181bd0eb250de1e8874ca86b04bc06b81c2a8671b7c582543198f615fc63e52b38b1e163411c92b30bd150be243808a983f087c10c8c1e992310cc2178c908f43309c63d8c3918fa00ac10f80cb086600d40e281230f4150b62ba92dca85704c41af542981a60adc17c54278026012c04554238c7a050430a9423052250961989404a84704c411a835ea7e716340ad8be917b6165c57353d5807e18542c785910872106c9ea8297052a08c4070813927e6017aa10c03500622ec2a0fc06701653176822820a9893507c62e82151891507e11182191869507660a941b995e15fc65b5419995a505e3378c58a82b32f40ae8bf4a827046ca058bce903f041c40f853ea8232c1457b940f8b862bfaa06c8230a89502e09393a8a8131dfc04a54078f1204127fbc6211fed2da62c6858f16d150162c6859327ad2dae63586df19692da65b48b670ba62daa5b4c5c50b962da2a01c6a10d2a143aa00c34d149d4fbe00d808a8283050436e858d0b1e178c9f753ff8b2e302a9f7c14127de)))) (q (q (ReplayFast.packedGroup 6 0x3fe42d15469a8d23a42851c01f2145547e1e594f8aa3b386c0af8cf0a8d351a46884413807e104c013510583f24412a8dc0db28f5542682482cd05aa08bca845519902e218aa8bc23705f52dce2e58b72aa2b01dc0348492aa2700ec01c81a6aa23038417d550f861e53841c3550da72617ac2d051c98d9619142e585af23921b8aa85d0a509253f9e2d18fe70b4d542606982fa9ff307a47fc55078b4e4e4c0f7550590a216c286fc66321bd540e12983cb070d17fe22885ff108e41ac4178894a3a7425c27691d3112d54068568558a9ff01a404654fd887a17b2a7dc7bd0fad53e6129904ca9ef028c25b54f5a35602dc0388384a027049c08a4147860a051c2769013245d53ce31486af0b3553c631f8494a85750ac19b54ef804e00fca6354ed83ca0752a75d4e1266d1eee0fe87bb29b953a611c85eca9cf08fc8b054e58c5616240ed823f072e42c43d7826ca037051c39f873d0bee17d4343901aa9c710f420b54e1803a00840a751af88a2159c8d754df8e0a195412283bd108e1fa4417836d0d1e156a9aad3550ce54d2e00e824b146d47be8f79082a4df4d2c883926ea9bb170c3f154db869a1b3c3714825824a20924c2c6b713094a662c79298a3531b0c8d452098c464822a1ec42328791e3e08e878ea4d7163c93551cb8dae472a1f3c03f07cd216e312885a9fdb11447f654d78daa535a3f9c4350fe54dee364937a801f0304007524981ce49224ecc6c513b14ca62249328a6871b649a147b78c961edaa6ac30529a9531e32c9394a707191c9c143ef886a0fba890c03b224144e6062913880ff030403f54138246504a0e3c589038d52ce06c94c6a93310f4a595487887a5262a31c3a1290d502609b9444a55f08b4a31421384264aba9e1c6032785271e31089c69103193c44052a387464a8a956c22f25594b1606092c4a57f033495f52458c4649128fcc6b723f1217e384885e85d302fc17487c1a8121f029f9c06727e5302e0698c0aa83f033ca0f521b8d8a486a9acc63b26b1479e21b91e6a0b7072482d5055886e4152a6cc663015a0b52a6bc3b90fda224aa6ac24107720d926ccc17b1b3148269049382a92f0c34a4b54d3a0d6224438c54d1828a1562934c3a524d1533e885836aa99b1564a65c4e5210553262f785f325a920c611a8830a98f08bc13f82faa98b08dc2f654c381b6023aa60c6c30b4952fe280850d0d4d52f6019811f0ee1494e0f7925303e152ee02e805705f5077e10c8597038a077aa5cc6b70b4552de06980b3181645c2a5ac255058e45c2a59c5b5083152c630384baa95f198c25c47f3844a04943b843ef824a1b7c2a24005805a1fcc3b8800507dd52b606c947aa957034c8e054a98c22186c25f54a782ee0802a52c6010c220a42a51c0df22a5528606a80b297af08dc5eb549f80ee01d430e549d81c208dc17a549b81be13a2a4cc5b309561062a4bc30b004d138607084e0a5cf07249735121825244823e9c305068a1f4c1b2520f8e1e483aa4ac30b061a4302a49c44d08dd52468488676a91f1c7417f9234a91b1a5c37e548b8b22163c3508529291310e420c5323825e06e2169c05726450b2e169861105954ed631a93b4a90f413436094858c121cd2a41c89f0e7d520644b8fef245d51dea3b848ca69f18849a7547f871a0d9aa3ec0d728f701a4044537b8d524deaa3cc24f00f121ee122887a9f7736d47df849d1f7551de31f8089091d51d67f09174a8e74df407f4543a1da208c2a1478f869e1e3c0825471882e50e420d52ef81ee4bbaa37c5e31feb18dc7fa53c180b24f02a36c2790c3951ae016842b21d951a60ac8e32a8cf10ec02f4f299e620cec79441bb82e606eaa17c0db285d519637480f285331b741ad428f851e182414c54638b6a082aa30c43d0835517e2248552a8bb07bc9d581f2a8b7035c04547e18472017a3c7c7e10f1d516630384bea8af02ec04b545581e60442a29c43b082d51460778112a89f019c067808aa89708cc81a544981ce044aa23c65f0e9551162228552a05301a48144015802a017a189c1cd06250cce009805e86470ccc19186a69393014c02b89c8a87f03fc35c80eca87b00dc1ee91cea873196c2dd5431865e40929cfc32f207101ae035806d0c3920962a2882506a5089e113939ea85b0a8404a542383024b02a0dc19b238101fe031846900fd504635f8730a7e7033c04453d989de14c29eac0d700bd4e9625484af0c394be622284e8a59b108c1ee84050ff70fbc3ce87faa51f197c3a644b387a2081a258c3a525f10aee25884b30c390ac615882bb0c3944e6130807e84df016402d85b50bd5099e13385f304dd440e21e85b522d14186015811f006610d49475015803e02ca0e0c13703824c2a0f0c213038a078264bc0c92749302e03882b101652f5e07090148403019404a41418d821af40f940818c7a0504040801b287e03ec1004bb9a20605940ad8b86946f0a4414b80d90115080630a858d0b260804045805501b207cc14847a18a2e2f5a3bdcae70b862ba20f1d06102b650c2040c63d0d2a050439a85750c7a1a540a087350a16078c31e869502821cbc51b86150e6a182c309858f0b2609745dc8c0b192e1bd43bd9099204a0c541aa833104160a5c04080670f424f6c26f5131817a4b323d0d41b0f4141865f8857f17dd1e867fb93f30f41) (ReplayFast.packedGroup 6 0x1f2c43c563b8b8a2dd2b1cd59d01a6069ab1bc241130d448e89f91232ba5579618295e5227d58d61a68a2ca33f20b4419887120d617ec1b546c18d82467ab19c1cf041d58c60d880931af958be0569010ac5b18849a9c5d326ba4d4cb12562b83623b02b14c8390b01589e883913ea43f0c141db921eac4b19242648670ac471914338562181e6043ab0fc3ed0b824682af4ca2713860b744c45549869a270a89fc305227d442657d85d3161123ae12283649127192426495488fcb442444986cf112e3fbc1dc83052bd226743f2899e912723ac449863d0dba1cdcb0ec6bf0eb21cba449c89315c60c1436783b90fca2bbab0dc3e307fd49c67f790a724e14eae36193aaac330d3451556178d1645e2b0ac4c90ced584e26686250ced207e31289ae8ef31de41734763823e207a265c4cb093d0786015876303c158463e38406ac0f1b1c28783f92c0d51fe0a2947ea4e349c42ae560fa3861f8a449c395112558363078494ac171b0439854db8d5a536ab04c1e526955336285921a8fcb05142b287e5299925ee09e897aabe3271c9ae83ed0a66143a9aec6ab26b92c5e26484cd162d568e38595f09d3b568c74e54cd86da17dc2fe94ccac0f03f402f52698d5618ac2cd522f8c7a49a2475c3890772224c4759109112e3fbcad0922ea037130c80d56058cc64982affc5370b01406e2b795ff200d20ae4158ff1203556860a28ae2913f41ac44f87eb215a13b484194d58bea1572449c6cf0d52224a475d4d52b421ab41dc830511d558062e58880ab430e241dc83050d9e56843e696012c070d3418d560187720c14a6a88eb871258041d289a511d62672b00c389144e23ac50f55ff82b21612a6ac38929aa41ac44f910891d7051447593b2abfb1a2c2ad5543aa86156aafdc1452a5b15a4a9654d7882a14c28f7c24129ad3a76329908291270c141dc94c90e2e224c8f74d1b9a363a740ac8e3ca9af191ca6b416f82de1faaafcc65d0b7509c613882810c3957de0af8d0290f7195443d55f58802127aadecf89214a56f40135363849a4d8aaf9c397047e0b74a9b51efa99247ba449c8850bee403c44947b783fa1edaaf8c66324bd25e60a2897893ab174c4ea553f8cb254faaf7c6230e2957b630a86110e1e0bdc97792daa46b162491a9206abd7103c1f555e987225352af3c24129ad57960fe87e70faa0d02af1c5cb0d9e41dc41385af06721b8a8f8c44d0ce247c424f55e180aa02848d855df911a222c42888272bbd541607981169037541440d55dfaaae0ce42d755dd8fda0db2aedc5cb2bb3217c89187e2abaf191c90455c1848a57029f1c14527c60db2aead10706c927162e989c5138d574e0fe85aeaba31b2487355cf90d657362729096ab97191c84b55c9a93e0552a9dc3910482189ca9d55c78b1e178c666545b80d2516a3e7c1db24e61f3c18e52d5877a195412292d4ab8b13942ab55c3815a198c86f861b05a1570632b844d2161559e2299566a0d341a444c55bf8c220a52adec41307ee0faaaddc64d0b6156e64479238a313462438c55b7848a0daa5b3c5d316cd534e1c794d2ab6b188442355b3877649ba0e6c1cd0d4d56c63a4903b0e890c660eb8318ab5f0c9c35355ad8eb61d22ad5cfe10f5d096e12d861cab53105432d9394ab4f1d6439855a583fa16c2ad1c4e5223156863f3889926ad567e885855cab3b069c0d1806f0165534ea69886eab3714ac29784f508315666a0f81a085e308a417850e18e1a1984870559787563d5297ec05725f956561bc861cab27116c248559187a24a3aac1c3a12b055536a4f954cab1f4ad498e558d88264e523dad5370f6a20ca9a6c6cf269916e632c85b8a4bf18f4040925eab17130425b40118022041aac4c8351079561e35e95858c6a169aac1c3cd29f150de3309436ab03162c3278453108d1f463e88890aaff418c903557d886a150aa9dd53b06d555ee1c3838306120ec2abcc637092155de35b9506aaeb1a5c37f55738cc612eaab8c3d9240555be12983cb070555b636c85acaad70c24a8155698d321bfaab3c657108d5596330874caac7075c1345561807a00fc2df47ad8c360a4a0ffc1ff0f5a1e32aafc05d0411557605684b69c7f0c2471f555b83fa21822d7c6450b961b2c2d755598bea11caaabc5cb0d961b8a9f7c05327dd450601180252281524e2629492aaab2144440401180221e32aa9c58b0c9e211aaa8c02507ee541aaa7c06902a906e60c781b8aa9b4bbc0aa554b8c4e076c2e989cb0b361a2442455498c42174c3385547898a19c24eac9c713aa19c2a7ec5bb29fa16fa882c673220a16ba91fc7bd106a0aa433987a583f248fa3b1c7a50ec553b618594ecaa8b19642dd55438e1220b4419887120d617ec1b648118806204444054ed849653b2aa0c6070c360a5aa9fc1f90b752cfe3128621167d54f622d8492aa771a344235539a7e60692a9bc07d0c6609aaa9ac05900a60bc2a99cdf72a6305ec6cf4d999d4e36646f85289849a0c241cf8384a4070e7c90151c988a615727fcc1fd23911b163628ff896fb174c5be4ea58c221d3271fc3cd2511347671f8d1d02b23a82690ce431d4a0564690552fa51642324e5c621139554b6228855aaa5701ac0455529946e01a414b552781b2023aa92c3ed138d5216a428384aa47192c33955218bb616ea7fcc6370b42)) (q (ReplayFast.packedGroup 6 0x58440244c478b26083c6235341a68216c2154c651055119f632a867ca53f18f41d1824d253e1cd28cac56723294636358918ca4e305dc6d2489f89da227c938836d112e5ab62fb9082a39313b48e4557388b655cab55c43908355aa63418716a0e31b5c83855e58db257929d6c58f082a196ca6b86a70b7e03cc9d656a788c602a425f5217828a485aadac5892b695a9635f872ca15f162431490af22894b4e442871aa1c7438c1b5473ba0d6224438d43bb848a0eea23bc0db266111c623b85f108e117a62c7858d0bd119f639d867d0d064b4a33ed0830cfa1ceab51c3b927055a863118716a6af1b549ab513b8b7e16ec1f294e285530ed489f81fd22760aa2b4fc6c725ce081c1158336ad3b08cc0f8569b80d6413ab4ccdf902f63682b4bd0b705e55a56a7081f4a9ab3f8486b84ed29aa425a838c64f20e13f9627686d31fc95a4e2b9862f0e3948369068558ad231a3c34383bd0fda42e2b47d5bb109e12929f5c1a300de069a967c4dd27d517b62df85ed0b752c662668b1890c3441c47547a58c96188c38a888d0f7a0b7443087a5259d5a363ad91f6a38f471c2dc568ba08a0832b3ac5d30b8a2bf2001c21b05ce1f143d1877100060772aaac8472aa957068fb9674aa8f1624ae088632a8d434636690d0aa8f1924aa35689887a1062ae0c7092b810c6618c8a5aad0f170420085b8ad070ef4b415685878a2932b41c3c3148559ae2af9206aa8f174caa351f5a1ae47d2272c4e52cd55a0620784b4acff18fc24652b18d925744958935cacfb195439c43bb87760da2b3dc3bd0e7d59e60a892dd049a0a52b3bc2452acd55feabf85569ee73dcc775481b903614824c1c5c3130559d62f18fdaace71b5452b56718c8e1cfab37c5c31101204636b8810aaab22349035395aaaa20ba208c411272917b621e82330bd94db632d936ca9fb4b9c0f594fca37b1b2c31185cb237959b631185af26d21c52b35c6530e71532ea65886aacb3114cb2c49cd8d922734ae84b778b96170c5bb56698d721bf2b33d5d1099a402ab32c65f0969598e21d841aacc301bc0a6565f8c8e4d14873518b8c5e1584343867d231645e28bec6b122f9597606e82fa8fc3111c3f0565b9b7a05ec70a4fed8ad23fb2b2cc65323a5595e32391d29fdb18cc03e8fecab171604200958aacab1d3c83956538992188c2c088870e2959262b59596ac8f1b2439c56358ac6481aaf1d30f0a06125aaacc38926b11d062778740a6f31a0438a47ab803a00840aa478b901e1292006c78b0f5600329b7c06301294b3614194aca523034c17c51fb8d6a1cb283cc3a310f110ae228863300fa11cc21584748dc704bc81e45a381b20bea18ccae506322c3c2fd8a830dba168c57d86350dc628b43ac93788f970234a7f825907091b8e2d18afb06322c3c36782ff069a1ab483c935923263fd41c485c103ae1f2c3715079a0f22bc2884c01b00a603fa83cc6dd062a0d6c1a68319161e1afc2fd8a83156a1b745848759099a4a0c7b289ab298601f4691484983fa2c0a2d1c319161e17ec54185a32c6a28b417f8848938f15d455a48498d56165435f86dd221221244d58759250521261cb88488b4717ec5418319161e1b742d1813b0eb24a422d1c6cf06322c3c35f85fb15060e841849359156a18ac2ca91090b461d4e22891fa8b471aac417907910590c6635487110bf62a0c38786dd16121d4c31185a3138e26ac126863f24d21c5418c888d158e21448208b030b96574cae3930d13e149a62b88af086332c2431186a90e2a222c3e6888d106a2c244e389ab0c460c64b128af0938f0e744e3521384a6484a4e3cb090c461aa438b888b104e223441a88512266168c23285fb15061c3c367926929b61b8451685330612556457d89c715e22b94b12936f15ae4b349be8b030c8a16b2aaccaf115ca1b1c1fe863727263fd48c992691612188c3548717111a20d438886dd0ea658949b78ac715ae4df42f580fd066a015c26d81c31f0949a62e091932211168e58486230d522ad42b99195111a20143d8883515e213342d189ab073a01f42398477234e17f41f685c1221209b40eb94c08b47168c55a51a7aab219c22d1c6a90ae6465444588270f9a223489985fb15061b3c18c94db0dc628b41a383090d8e0e7c19b91a703ae49a457d43198d52170488496490c721b0cb1a8a2d0b460bfc1cd8318ab2f13b488c512da9e644b49034871811a4fcca61806d097517ee3f28af10bf61b74b2387550fca2c3c1ca83632c6a565a2fdc7e52c961f94b238b0f1612188c1ca86a90ae21c64442900f1116209c4468835060a1c24367884506ce17ec12095e310e226ac58184eb2c921b84b1285330a6e2b1c9b28ad6ac9317049239108ac8f1f9457896470fd642b4b298ab515ca15bcb2456538dba59463ac917eac9f0514b26c5652775591e3f29647135609041c888452c9705145725649828a11442ac56478fca1b74b22835b2c6a1b743ac8f70ac8b1d6491744758ad211d2acbc35b2b2d590e228884690570efc41555c78b1a571aaa8c6372aa1543e12b950e801f109400755bb8da256ea92fc70b24bd2cfe3118b3ea4e718b49395335806a4cd21f4c70f07d142ae35590aaa91f1ac4a47564180aa13a2403c8072c7958fe02a85ecac7b11442b08472909318b493981db109121e631e8fde8f97) (q (ReplayFast.packedGroup 6 0x1ca42c6858f0bc64f24b6f86f118d2070c9f88af0940b0bec51c834b140928e617d8c6f16ea457c5b94a058102182c30a858d0b1e164cb4e85e3237e44dcb728c2493b75b7ca8b48c785d20e2451688498102163417f8afb13561acc3168b0916fe1f3a1a5c58f0b2608b410542e980225c341a582e918e5171e51696e115f50ba617d8c611092185435182e9070a5bfc2e38ca71809171e3518615070a0bec63088492dfe06f2174c2fb18c2212430586150d46163c34a85c717920ba419b9021249206640ce8be3118e0b3c4ed814514090ba61748a2c918f1a8c2c685930d2a0cdc95696dc8b8f0ba417d8c610d4616342c785930d2a00cc19e811d1872082c10782c3203e4084108822d176a314419b8c89017e231c51c8a3d0b8e449a174c2fb18c2163c2c9831506922de461c820b041e0b0c80f8059045a2ed46288c8927522f24174903d17c50ba6032818116fe0ba25bcc2fb18c20c5419e940b1791212601d803d16f10d2e1a5851b010228b41cb89aa8a3728b41cd8b0e86975c3400882fb0c2a1a8c2c686030b261a5419b81d7121227c457d834b0b825a740408b0f0c525bd4a7982950ff20b5c584886707c31914339434b86320bec34a86ff0a0e184c30a86a30c060d2c541837f070a0f2c9e6850512e21cd424a8af125b206f40d88ed686970d8c1c897072565071e5ee8bc3067a2f82008c58f0b260a6c107801107aa5bf461e401185361854351834b070e0f640e383850b1e164c107884917ba0f845ff80dd032a2ec403280112a6a070a1f0c159171a0a0c179434b8b1e164c14d820f12122124b7f83d91879071e14d858f2dfa30c2008c58f16061b643288905120e163457d85930536083c5ee8c3d07b205cc5c082fb186e02049448c43161e28b4446888b11221abc17f81c7069621443ea8345248216c4072851b07c20042618c58f16061b6432883190b1a2bec2c9829b041e30f41ec8c3106e62e0417d8695186a02049448c43161e28b4446888b0d5e0bfc42887d5068a49043f185b10a36170456b92698a921bfa61ac58f0536164c10783e71869310e2c68afb01024a245878a2d0c5249a438e4c318c2a1a8c2c98591070a052c0a48909004d2dee9e6804b28f52de65e4833d18711d7eb1d8ccc8883016c02e835887cf2de458442fb98620f9c04082fb2dc616342c8843716f50bee61896f70ebe163c17d9709087e11045818c41188615fc578570987ce0204b718c3107ce16342c88b7b87fe0cbc9ac42fb87ce30c4b7b875f0b1a164417d83ff26b25c345b6832f026a0d6402a931c85f70f9c0408c312dee1d7c2c7805700ba10fc17d931d16da2c845bd4c41988232725b6d70918190f9e5878c312e1e110428196f70ebe1a8c34d858f0d2a1d5c6668cc32c7615241f38c4b0ae22db2b87c75f0eae33348b3963b96e616342c78b052c762dea95ed2bd086a10cc65552bda57a32e2b86c58f160517262c685910b91310665885ab18815c2e09a9050ae132ffc2d58c189897312c66656c982625b22b7bc58f0b264e8a653d6f715e1312e62585ab194d5c16b7f950298635094618570196fe2c2264cc2352a2130c65848b7f0ebe30c4b8086a319323224b82808126b25c1c1c8826515061f2c5d35707810226aab82c7572e01326664c87290ead326635086950a1e0cbc37a835a9867333464c859718655c0e9ff8c18ae031d7c2c68ccd193230cc2cb8afaadc75b8c58456ff8292052c84c431986322c32b7ec84913e14ace5418395161d21264248a5aa36b2a0c1da8a5a8ebf2bc4b7d92b30dee1bcc2c6858f0ebe111c8da56fb8b1a163c8da805726395be61998088adaf16342c996d6adef06c44b856e792124e1460c96e727a21ca464456f59212185435193cd070a0e5454156f3971230041308bfcade307c4196829483130a840c456ef97862eb40bd8bd8984b313c61282611725087610e822118415bb614983acadd7120c1ff56e98b1e1644292841aa7ff4ffc5fe4a3d8b1a163c51c85c314795b9e0b4850519815b969f982ceadc728b4a028b7f0b1a2bec2c789ab03b630c42f186f31865505ea0b8cc0adc3076c4d556df8b1a163c972c05725c95a262c785912d112dce2c78b7296ff16342c78afb0b862c0a5bcc9f105ba26aa5b9cb730ba6170c5bf4b738b1a163c5b98b7898bf19bc62f56dd81ce45b2b6dc58d0b2609f4b6bc22f03e15066a0c8cc0964330645908c0096eb16345ba858f16f61a54b6b4c93985a165c64956d98dfa112489b56d78df62c142e28cccadab111427356d3ada238b40b08d02ada305740b38ceead9f11442298aa2a227111488955bba1f64274add4e839d06340c1308e9aad9b278c16e899ca9733b6c7e8857f1f8d52c630094b09f8318e42ed94b89d7715f42bd8fc09d5b3aec3948eacad97152437c56c9865e0d62905c4ed24155b1e03e8990a8b31804a2c51bd8d5246f2b62cfcb1f7a12746de56298cbe116c25f51798ac658a4853876522f21a048ca56c38ca6591ab60c6592ac15afe22991d2ad7b10ec22284b4ad770e6cb5056b9873648e43e8831cad6f18e40f3934aad6b00ec01f8530ad67548431c85db25ce52e2b58d2490a555abe28b8e14a8cf00fca3352158c7a1cd20b7c39100fa05bc90a53fd84424ff2a7dd0f929f60ab2a3fc30128fd48561c89214ac23) (ReplayFast.packedGroup 6 0x1b7c5f04213992a084c28593c50b1a164402b8bb0886703943b143f98466179a109c3f9192a2ebc2c685910426110c1ff80390c26180c2c985070a1630442e48c0f092610c40678067004e038c07380f901f62f1487790fd023e084411c822d046e2ff46018bff180200ac19e81c5019a4cd2109c5c91832328c5fe821f005600e42c78593181e10cc2838c110f0e30045908c8f019a204c3d194bd178a039c84c80672de64e8c5ff8bab0425204e06688130a16304c2838c110af21364232846b289e2e223c3c5071822303c60c86950a16304c2bc87871806276e37f86df15d91e1e01c85910b26303c3c380c71712019c01380e7178a141c60889db01a61a842c78235209610dc6068b6d0a5a145c567478799462ff44ed8bff038a034c2838c11147a30646078433043e00ac01c85930b221e1c5c48067004e038c0738bc5023e4cd419f833d1812300c15b931a8f0f1e1c5ec4c8f9806306434a85330dbe1bfc6474ca38a16304ca128c03183217242c685930d2a141c60886ff0dbe323c95696db171205ac6024c8f96422c122e4cc43171217246098a3d18e705845ec4c6f866a43f25d8c3ff0c26180c06f938896d32da4576491f81be139a2d5c58f007200f45db8bc1177a2ec42d5891e98cb192c4eac62113a93186658849d1949317e3058613097531762c6858f0bcd314e65a851717a1314606b932287f30fe460a478782c2142c60943f9992a1e1c28583f896a3333462f8cb2969b01340e143f987f24c4c30186130b1a16441ff8b7909250fe6350858d0b22016c02c804d00a604dc1fc83fe8f0f024464a860b0c26163c6218787097641523c3cb4d0f0d0fe6b0383f9025e005407f4b1d96a22c742b58b1296a315a42b98b508f0f32545fa8c53190a328c6218caf084a03043508c510b1a1644283850b0a5232dc65e857918c21e1c3fa84d308ca0ffc2218c5c98c30304960942302e6404c5e94c5d998e32bc65b80d70d2a023c04582830036316ca18866f0dfe50cc6364c5382c6142c65e4c519886163c24c90551879310e2c68591087e5baa61eccaf093a328a61cc03b01de4f2a61bc58d0b1e44da61ac6f10bc52d3664a8b4d01d2142c28380310122182c309858d0b1e164465b8cbd182a32bc25d85790862030482a8ca3093a30d41ff8c9108862e94663802908d605ac2698c8510264e7c3f98c6c986b04bc81e80e90c26180c249951516f605540a7818f24052d365bc8c14962b2c542b48b4c986310ecb7449298d4200ec01f852c923f247c49085631251309601c925097cf1ffc2a04bdda0c250325e4c13328892ed60739098966f15ac2b28569166d2eae18a940a970b121ca614b2f8ade15c45974b7f81b6121c04780810aed2de6097911c947b00e451e4b758b1e1644b554b73831e06f24edc229056a42ca463c4470bcd21ce15b941a90931ca41d6475fa97a1e022e3c067209d0f8616a8b7305a10e2e1dc89d285f72b6c0ed899c85d302f40648bb2814f2de40ba817717550046008838b13b5004600883b305d2029c4f8838b14b6182c30a86a3059a25c41db8a8316ea0dfa053c2e9014e00441d989f105f6182c30a858f2042510c16642fb8716029c28d8a5b002218542c686030b1e164c17d833907c2309c61c8c5d0b8d0f8605383e107160eaa17dc38b014e146c1f082fb075631821f0c2e9038e27c2174ca5b00220ecc30a86a305d1029e52d80110766185435180a705d30ed41e0897115062424b7f8386814f27c41c580110766182c30a858f014e408416687570ebd029e34a82fb0d460cdc1c4838b0b1a2c3c57d86290d5e029c16b8b0907c24244b5040a794b600441d982e924062a0c1db89711212182c30a85930b220b4405380fb004d0ba617d86a30d2a0cdc1c580110766182c30a82e9007a2dcc1688a3d070e0eb2174c2fb0d461a5419b838b00220ecc3058615059a0b5401c82e887170e2c439884907422a0a424ca2d071621cc1c4884914b521ce00883b30c2a1a8c1bf8a8287170e2c0088a5b076a02041d982fb0c161854351858d0b1e1a545818afb13e226ac36c862d04822c24a848b7f0c8a0cdc1c4964b108a1fa4428883522090e2e52d8081135628b41c5884885d328f443983ac8023296c00888c705d22dd62c68afb161e18a416b8389228a223441a8b0907c3163c5818b7f07c11d7e17d858d0b1e2dd42f1875e96eb16342c786952db21bea5b9c58f0b2608a410541c7976a00f43058615079644545da40118022231c3058615038e0b3c4edc34b16e9071e0088b7305f62a0c5c289db07ae18543059163033a592c0e34b7385d2004430a860b22c62ed44b88b8513b60dcc57881bd03622dcc5ec4bb58d465c125c2c8c70b822dd63ab8b74970303449914b79978a06045d74b7585f61a5437d875e96e725c409f8ae4838f28f45f382c3038d28f62c9859100de03a40134a3986e65982502c3730755276e3058615059a0d2c6474011802227c2463c2e90102231c1d089db07aa0f9c1798c5293b70c6450282e9118e0e84040838905f616342c7869516062bec4d58a8316121b642e18241060a0d943f48851213e07e419e8a3913b6457cb7386fe94730bec3058615059a0b3c1eb93f3033606740ca8b85038e05645e24a0585f62814b808c6e940b0ba446383a105f631941ea9707140a))))) (q (q (q (ReplayFast.packedGroup 6 0x16d47098bd500623574101840d095a381c1148de90cde23e220fd32f006a378c1018bd5006235742068bd32c660aea206c0b3003e007403880730b6e557c20c42038062357401a8de3265e2f545e982bf056a0b0c16394b5057637a46fd861d0162440c7098787265e0f94225802f122a080c206841f040a4cb4467802712560ee446b879b82920c44a81440d806200d401b840d286e249c495864f2d1d080e1f2802f22d2105c1018205265a017c95b8413119e24ac09b83b90346052446b478780623574997866f1c0e1de621c92ec8baf00d46f180311aba0ad411492908ba310e425684e28b8f035421c84ad202a10622a2c2a105cd150602a805927ee022229fc70b0e1e0eaa26cc4fb0a121a9a221c27523f910fe2e986470c521b24873889b26f62734899935a87df01841f69402844b08941f743f38b26164461243ef83fe3052112c12f0172070a0ffc1ff01862e920ffc1ff07e600e49e680cb03fe08941f985c718f6056c5f741ff817a2efc0ff803927990d2e36a8305113d0ba62c7859129110a662238c3683ff019ca179414820b07fc08242258192032c1748c0118ae019c112942f18b108960648c0105d200e40ae93cd17bd02661088223044a087c04c8c4e843b16342c78c3480c332542838060842716342c98c49255a2a7a04cc6150b1a180c2c98c212de25012031c0d310e5018664a850b04260a640308bff02ce05640b28bf319024e7c04c821300c206cc0da81b1192a163c014816702b232d46608c6b17e610d436f8225147a2ef401880630fe6012487687810ffe1f7ca2b854106a6126418a905528162ec2030c21300c200a4061816702b2059465a8bf31902048c51e939f177a31ac0188099198210d436f8225223502661098167192a0fbc21f815917e628f45de806302ca32049cf8c6b018616342c883ff08ca30dc1a58c6f18b2311410e8c2d054209843bc913880c332541f7843f0b220a64109858f0b262e845d1812302ba05a45c38b95147a03a49cf8b83172600c405e8443186e0d2c6378c5d171e2e34409821d009e01641508027207a018418a93f90dba446c1a984270fb62e743bf905509320262221cb9317421a544ed8ba687df0a6410983ef196a059c5d043ef842632bc0658c950b1a164430182990c26124c1ff84370886108402d93e502460fbc29f882309b215140b3815d02d22e745c38b95006e40f419a8c688a8b2e8c650802902b2059401b8bf3190243b49cf822518d513661098c950b1a1644301861309260ffc221805127a10fbe1098caf192a16342c886030532184c24983ff086e110c210805d00b601449e883ef044a087c26c854502ce31aa2a2c58f0b2650941058a9e89b32e2ca128b9287df144426c93e50b1a164c1f78029102650940f98b93062a1b7c41244d9a8922f2a1f7c12301964f9487688230a8a1b741f78bb925861f3a1f7ca3d07dd134e650816717390fbe301861309264f94309860b09722efc61e8b1519790a661098c9518860a6406580c907e632b462b8067209e05a463d42998f36325462182130c16184c14c8a3d18724f3401f8929284e12e423283ef17821e84630891087df00fc61c8bcf257a4f941f784d30ba21fd43ff84d9195632745e685170a7d1746017858d0bae17142e888a30091175e017858d0b1e248c45285d70091134e2c6858f0ba6172c49143ef807e30e45e792bd27ca0fbc3fa87ff0a8a32ac5dd8c9f093a134a1f7c6130c1600fc25c803d005e30e45e792bd27ca163c1f78c490092228445388a5176631021f7cc39179e16342c992ad259a2a7c410804902d200ac6134299992a310c3cd83ef284a1e1ca05821328264af49f281ab192a1664474815d05322082474c58f17e22f6c5e1802b043e00cc9d885110a2e40ac5f5478787de084c197877397a205740ad8c808b9300ec5da43ef91d2084c5d58c9518861e6c95e83ef02ba056c6568cc118d632043c38225066a413c1418c2d00ce0bcc0158bbd053600c491994a687df23a41098bab0f361a5437f8c9518864af49f28bf917e22fbc5f98be10b9205a41128b0517c619bc19a8bdf17b6413c0158067175a00c43b983ee91d3084c5d5879b192a310c95e93e50b1a164ca0588e916d607d41448bd197e605a45f14b6b84262eac64a8c430f364af49f2858d0b2623a40ae815b03ea0a2464048e9842606ac2cc87cf104205745f88bdb17ba2f0a410ccb5185a2f745e847cf8b9205745b546b38d661f3a3cdc58d0b22325422183ff08ca084c62193e50b1e23a4091879b007e415481593cd093214444108cad02ba2fba410c43109a6208429f479b84263254221879b1942317402793cd02ba2faa3cdc8e9192a110c1098c4327ca1e6c62e8427006e048c0278211046608dc9e68bdf17b600ac64b93b102e6144428b901317851e6e4748427006e084c0918c950886310c9f2815d02b632046378c2d0056317410890ed27621e6c2888c53036e05cc80948e991d24f345f8821302ba32d2634c813174e2e845d18b8b024615ec10f93b0980303240618b8e97ff2e842bd8ba2979f048c08d8bce976719bc5d9849d18a92ec66298ca09757048c0908c68902700ac0148b8a8f4708448598a9e87e7032c1f947a199721e8465247878d2a1bfc5b59417160917265f885c917f11d8e06881c28b93) (ReplayFast.packedGroup 6 0x32e62c095890ce132d68ce8145299d32ce16e952299571c1cb214ca781fe00840f74ca3804a328686283ea993f18dc387861d21160964aa88026993b1ac4b5c4c978c464a74ae54c9588a2474a647c06902993206440909d22e90eee1ca83ba98df1a3c1b54c6b8ad61c6c831959698d318e4126839f251207b486a952898c30834107805d004a1062406c6d70806193c22984ed101a127a5accb37165e2d6262ec70f02a1310632a8c4098b30a54127824d0299315e69782611de12f0ea6d8bc310ed314e16992f8989f1a8434e86972a0931263308659041105060a0872e988f45dc0c3817f1bb9151605f854498871c0c8574c418da6532a5eac7072ced078601a81e08d671abc5ea462d8c5a1aca467c561119d30de3879212986b111c62e4b2f8aca2cba616c60f2275309e35896ba984b163c6234c218caa5a42600c45b259d20463278810885715a42154bff8d5259b25fcc3b52bc902c606a80b091930c2446440ab88c602aa5f7c0bd294d13d627a95ea97d702ec9b74be38d8e483a19bc6c7066d2f8627796b4800700cc00141478e12051a5efc6c721552f76384953a97b71c0ca4741e1838a07825eac70324692f46356954a8f7719143dd44cb8c92132a4e2c6ab13892f3e35894d2979b1c1cab34bc38d5a4d324e5c6ab13952f06016943c977b1b1c0764bbb8c4a524a5dac18b24912ece13f94ac97632ec44b74bad975a3b7a5d8c955072624b25d6cfa902fe36f25d5c39d073626225cec39523112e561ca921e97273fd40eb831c971f0e8c9da4b8d87fa13cc86290a5010a12521ddc13d07752e0e35a873496d738440c08db896c733f476584691d8d2d0e09181210dc92cb68e686f123412c5628b8fba951b380c24e8e06914b05fc0be8d5c8fef15e47664783a33a46148c744059a46354436f8d46812f025c5b185691685025e2b988a480171e0c3fb8097001610124edc3dd08460fc2058c4ad0161212e077819910952736277913492fb1c3c184937c929f015c02a85ea909f1b3432484030b9616b4427849e925717945eb4929815a198c1e591c4924f198c20a85bf2c5e5a9c10290c11f12043608685308dd71bac9774925888a4c9248ac6210d9a14dc9a948f392c22574479897122ea225c85389630ad2565a479c96b12c224544798964922b25844178965233a258a479c625101e23cc8c789689223192441a880f098a47c2487c8270faa1b3c1a694db06821704a9f48f3899a203c41a96252d0e1134324849e91e301bc50748e985460a8478948d99b26362414f8da291af1ae4b6548cf899a467486b88372bfd008e00f802302a92326363839f066d22f606a92f2917718fc1278085052522e64be894f0772256245bc1992371041e08f8106815709540558078916b13342628a8c91671fac83590ad1122156c2f8871a9063017c41882370df5229e0708bd710621bea452c56b1659228e3008611052d228611f83912a6e1dac89f489f8c361242439c2dd29cd209635895ee9047188cad9482189da156a409cf391a32099477447ff8e5a18f41d347f58c42551a154c24505511fce3538321229d17fe38385fe8f9f0c0496a467d877a091433e459f85fe167a3dfd0e70f7e57ba3d0c647078a48223c3c6470ce51de6168905d059518be7f48ffb2d8518ae8ce91b321a1175e31586470ba613349a295d08ba31a1c8734043808612522cfc58922491676804919c890313b4311923c886f06c409f8e28883f188c38d440d8c5e46ba178c1811bb1080e7108d751ba502869de8556808f18fc14940459cfe3b62021c45b09cd010605694a929b1000e01a8031265e378c6ae80a10006010c66c8047008218dc82480451bbe384c1018de904c222ec45b85d70b2e381c2408dfe8407034c17840418062357499780411c0e03542e840418082384c2eb820280830104023804319b2000c05080311aba00d46f1822d0b3a167c6ff8ddf08d222d413092a91bd1080e023804319b222ec03e890e8083011c0218cd9006a378c9979049008a377c70985d7124a243c2cb80412c3637fa023c04319b2028401a8de3265e18fc31c80451c26011c21c80411c0e175c4874047814218e431f80311aba4cbcb0d8dff008e4b847034047a65e00d46f180a10c720114709863f008633642eb8469121d010e00180a10062357401a8de3265e507c2568e07008618fc14686391bbe011470985d7081a2492022c22d087a4b8a021c03127e63572020c439086e381c2348dfe8007107c050863d0c7218fc12e80351bc6080c8108ddf0062357415a8de9053601040218045008e232447c800311e223cc48088d90db25a4c9b4909e883f00d46f182032042377c0188d5d056a37a420f826127e6336220fc2030062357401a8de30586028430088b9083e1d3445e441f806a00dcadd440d8b2e37fc163c4372c35080e99780351bc616d470980311aba0ad46f488f90cde381c06a8778814300c46ae80351bc64cbc5ea8bd30406015c06a8e07081a0afc16182c7014202946fd861d220645a4709932d0bae295449583c5116510360188d5d0406035470380cf19b2034c6f48055006a378c9978207041a4b9c0e785b51bbe0a4c70982610bae22ea101c0311aba00d46f1932f17aa2f4c101840d0576073c20f82068baf175c3378de8883f4cbc01a8de3083e)) (q (ReplayFast.packedGroup 6 0x2fc6c052198e1a51940895213933e0b744f2520fa7da0d4a904d465022147ce0968112a3e3066486651e98dfe15442a48112a3c30e2c4f851c58c7246fe35b85a0a3771c343858757199546e6301861309213ed619484d89c4b06649244cfb99f6057c7124fb199fe38a40af8eb49b8f1b1c19586a69ae300d40188d70839307241594c4fa74e313a58dcb05099a132458d4d67a4b2591a6accdc71c4205ec6b34d559ab206140bc81831aa93566101817702ea3562003c2a1000d0bc669d82f102ea357269dce2905e235f2685c93f036228823f9c7f31a1635342338d3a9a1711a42358fb4826b1d3c35a813518ad1fce7d88d4308da3f1a09acd0b026a1d3c35a870b0a161d14300860b0cb21cbc8dc81c325ca015437c84f90fe5342e3a786b52376315e6c4872c9027204c6858c56a3771d3c35a93bea373168409a85a7065a4f4a414c5371052565a8d9c29b07a51e2e0fe84030f1546be318823f0e06114c32b91af108e20bc44691190d02493a8d7c68b0cfe4dca8cac5e3087a4154a86518f8d52594a8c4d0a5092146161929038a2ef3ad467f816b1dad45ae76d816b1a051ea627687a92b2d457e1c982410c625aa41b2514f838e30da8a2c625106a2014237961f0ce144ee540885f14b1422e852908aa273403c7f0830507724d5a621c4530c92310a89ac6c72b5d449e32e925ea24b490c86147d781d24a521aec707099a114433b8865214e585c1ae478b8126195c87c94fb0fae17f43c551138072444a0e9c4ef200a074c35341cb839607ba219c43108651f1e34c86a50a1d1df6037807505a1101e22384e680ff108c1ee849d00fe101c3e3877ca22b1b1c90c5105a5ce08b42ca51038cba5482178c17705e1358e6b18e1b02f6370a87ec14506d6442c43550f783a2082a877cec508da33e2868cd771d120a8474950b38c061cb24adc14512b542be70a833b1ee142ae8d895e100ba13a265ac245196942762668fec9277133449d509192f239da830c0d300bd3c4e9778f1295274fac0aa4979952625e44ac4a93827a04fc549504f848232d2403c625099a201c8ff502ba70e06a487b81a2a03720dc2c14bdd905e20cc40287b120d611cca9b866917b93fc67f89670a02b00f4116805ea01731bc44b90fa9ff704acb104689828a0e34a8086888a7b201485387670a793fa680596709f774bbc3538f13a3e605524fcc64b0c9219144fc4a09882a102c8dd49f78c0e180401c803f097d26c69958fca908b282426289f68ed71dac422493b898a26c245cc8b9077e24ea544c2650b2e2682542c8b515122a6245ac8b5150e13245424e3b9c7639a43378e789d8f02b49d74a6b87223b1a4dfc647192924ee53583b7153524be49789bf078e24ea497c3c3078a24ba682c02d005600a46824ef1828a573a199c14500190056199801502a93ba66e5817b1ad53b1e12086330bfd0b06160916b0c3931be7f790a7028a14ec2ab85fd18dd39feb4e83369c071b1c18483a129091c4e2f886810e2615526ffc38d0f9d2d0e2b58fe48a7b114431284cd0a7a15623fcc56f0ff1282e36383a12b4d221e2c288870e352716353850f07da0182436c403252e20ba42dd4812d4520ee02983589013170c93948038ca256923fec0e9029d1fe622884cd0f8304fc0d890090ab11cf61a686cf0dc91b2e3138707047e192c16e867710ca429cafe835c8d23016c91046738c4a1334b1144d58a6e43442e584d48c57152457645d78c9a191c505425f865e502a000c25f017e086c15182e700021f022cdc23504620a3a2cac3370616081a29ec58502b258f229dc56529a110fe2c5840310b50f7e4f285d30d56165436e83df13de1d6c29d89f10d924ac421f90e70a6e270c44d8899112e27843639133104e1d94277966b2be114ee36e95c087bf0f7c39e89de87bf27942e986210d5616542c486dd1186230435f89e30e0e175c3ac862b0a6614f429b853b13c213bc9b2852913d2178c20086cb0c8a331c2d6902f109a41dc42882fd1082219c348934f0b3619c433983df019a133410d91ce8e7b2794449886d0ece219440190a710ce209c3fc891513c2188435f84ef0e7a2d0caf8473d8abe15d44ee89e308a2380a315c9e50ba618842ca86dd1cfe1d6c35f862b13be114c32484c90e7a224c48a962d13aa157c43189e10d960fb440484ef13d2127c28791e308024782315c6dd13ca39fc3ad85d30c421aac2ca883b13c21b3431590d1138a277443f887707da15d431d845b106a1ff424692c70982136c200867123c219144f4483b8dba279473f875b0aca27942e985950dba37fc4ee84cd0b0220ec4138b4326b937fe32f870d0aea18ec22d8cbd1faa18746ff85e29cff1aac2eb89ef0ac6594c73f45d78b2a175c8bf89dc8baf15a42eb89e69cff41cc4ef45d793ca114431085d713e241cc4ef889310ca21b485388030ece380e80d85589bff42f420a81cf298d2d0e36789ce89ab032c37286e11686135239ec649099232e21c5d6830716273a082caaf05ba2772006d1e91bbd00266ef873d0e7e42b49404007842a00343c08095000e00240824de3845e0cda6efc89d0e7a2274b3892789b470c140a2836c8d13051444e87eb06ce1a3c3444d9388021be4299851c8d1302841b486892d5936263008744973b05142b58b9c9aeb11448ca856726ed) (q (ReplayFast.packedGroup 6 0xa2c1f582850c1208640618b17116a34042e18665036e525c03c8091056e211415587b91fde42e40a28adc836f242c49040c386160acc18a93b70dba551412e8d1d093635040b981b701863abc0efccf902be388a061c0c303bd126e6688065236206da10cc30b0566551454b82fd091e2cfc1d982d70276018c0a88cd102e60f444fc8219108a2c5c45a8d01048a16242e190b90fd21ef442382ab09362c645aa4219862a1b740dbcd611a0208647d581b71d5e33e40b58eca836f123c6828ded0ee243b43cc87df036e2cbc1a98f5e850b1874ae48249181606841e9427da76e4e14386932d0e9a1804308860f0c1619842468d2d2c7254a49604273a70a4b8c3a785510dea1bc4386827d050a09cc14183e50516141ca248ed90c26182c5e584950e9a407c26f8a9f16b61e7c63385ab121630f4489479f8f3e32c2633c4df044a4f443cf8b1718ce324c0908d068f3f08945cf8c2b1bda1e7a76ccfb5287d3ace97783732b913a16361858d0a0e34b42d34e679cce3e0c0b18fc496a703fca05801b01660682012d545082e00941034b17962e2d4c58b84c5166123ce4798e849a97180c30a82949a5b04cc07692e909b133d667a8e1f02c23aca680cd011db234b40b48d4a9db305940b38f8c9a03340475b816b1db14caea3b808aa6373a443378eaea463181c91853138c0256fa97ac3cf034d2cee2e985cb16751076258875a87cb478c1f2428b8876107213bc27705153a4e0d88a029bab031c6ea8e92a5e734ec49b8edca2e31d0c38681a107a202cc1279170a5db34ec49b92cea5c71d6c25880810d7e1c34970c13320b14b666bf8964a5ab4a2c97e855296e306844794b5b96da5c0c6098b710ad62d6a967cd011db205847154d0780c2059c2338d0680ff01845b68baf181e303403f8b8887cb1c34aa285b907ca16da479cb6711e54b163378ceca583350410188f2a57f51440d35273a4e6269a95ec3df13cd44be1df912ea4e7263c2fd89909f3f49cc4d34c4384820e4c6214e099c123e7a7b1c661059d38267b1833b1c114ac63378f8ca55b291c2668a4e9e533ca46f352a991b61324476428d851a51b23d6c6070f594a7650d84c914414a5e311862115f1496653d92358b8629e2919c9df05ba266287fcaf3159a2af44068ada994332840134fab885e10a47d550eb8de2517a829d4171d8a15f42b34ecf8de23a82764c12d28a13b0e2be8f8a903f188c313881e96fb188c9b38ec296ef2ddc5be8b709d8b2acc2668aee9d871ac4b504ea1889243aa700d1a108923b923f7c6352a0d03364678996818f031c06643c98066088419d90530fde0f226eace011d863b247628ecb19f23a846ea83dd08da088408e91ce9c0300dc0198e00983f48d460f8af69d134c1ca884e758bca39d26ddd2331b7535060698d5305da02bc05a801f00e6106cb324d0783f62e2a66bc58f0bc62c820efccd71a0e077c6a04e859a7623ca063c0c9018d033606380cd018a33e273ac2d321fe154a6bfcd7f1f91384e49882dd125935b673a81751c252d9e1788b671ada39f633791b09aff15f47ea4d37888a010a4c5d7032de626824c1c06f0975260669b8e9692ff27844ee88cf13d924ee26484cd15450c5e6bf83171bb524de49d89810b9625fa18bc1871d7d078619d833f1d0901967628d771baa3a847118eaf1d9e39f47648e8900ca039418b859707ba0782101c937040524ee2e989828cdb19b445a884505ba24ec4d795b3131537b608d81211bd945062c89140a46b174ca074d6da46635b2067c0cf00ce48d496b51b19cca05d470350619d2a19bc76c5053823a51ac97a8e7a9f43089c9d590529aaf00cc6ab4ee58bd6178c119958492e725cc4b24de18cbe370625d84b708c2106a6b0c0331bc128360648a0c9aab4cb433091b08407080c6aa8d61030e37026e7c3391b9d3aa66868a0c9bd705d40be8e5c9a6f3e846f44d0d819a4962058c06f016132b6747866f1d510f961f284168f3f0184656846d03f5077e0908d3719ca34340ef817501ca0cf4a03879e83f700ac2cb842f03f5378601b80351bc1355e01a80311aad0736a21822f039a51726b9c03d0452017a6adc0311ab5356674d8d9702f637aa485c4cd0992242a10fc57f1e8d086610f82191dc9055e037819b02ad27fe4ff8a0394062bb26a9c03920c1335605c8cd10072017a49bcd551ab205fc0be8d52869f4a3c3ab40cb867a0d3a063c0c70186032c68940c799e2031c74940bb926e35cc05d8cf099a33354668929692e71334264897299a3031c0608cd0a52f33e405d8d7699ab030c06580bd19a936067168d81030237727d0c17b1b2936466d8817b1c15358e7a4857d1e85334e01c80cf00bd2d9e1788d6296373e9c2be8fa0941b4b1495f8d909407172c5b349ff9636174c58b49fb92aa0ee44b84937818602f466948f391e6257a33dc96d0ba6259a0a3c6db028d19e633d85ef0cf120464fd89ff140624dc4088a0c8acf2aa42b38ad8a503158c4434043808613a293cc105132d49ce16e89eca4af1c3432c949f29dd27d62628aba93e7088492b82e6908b27cc42289f4a4b302fc6bb5251a4a224ec4cb525185ba041426289dea49f40bc305874ca48709844d05241817e03146685235a86e02ca910c0c92441385e4d082dd13cd36fe70b817b1b7d48ce0bd8e12a443) (ReplayFast.packedGroup 6 0xf26099800105a6242ca3390eb0b72020c28285070d8e4c543ad8e01062f307c68040c781061b1c09990eb0a0e0cd42d2832f00020b4c8a983290aa60144485946701f6141427d8c5300ca1c3473a80c707a2044c35387a316422f2c63340c780ca000473a80830d8e04cc8758507066a169419782d322a6154c210890b28ce16e42828c5302e61cdca24959d0536031c6828c1f062e35fc75f8dd5195a376c1e48e98862f293c55d8aa9098a3822041c5090a0a020c0de870d27be4b82041d40b026640f400082d30106068c1e88b528107000498a40259b760c5a000c0650e1a1ae4378854f0dea15443a780012326141c282802526424fcc9808c431db234b426c92e101da0c2490c808300aa0224a3d801f0342514c2dc83db17622d9c7268eaf02ba3dfa1edcd3b0ef635b2041c30927e61194b7c85a3009602e4041949702aa0f6c0d08b2f17622d9c5b88f831ea637d47768f7b1e6637b41108033005610bc8e74c438c06184c24640258a0a141c378800123261d3c2a886b900ca1c34299848f09825b545bc93072226012c5ca8ed909b24b84076830b214a12543008c7906121d340a883d1004a340487f85c314f6268c55f8b0118862b7263cc5070a0a1ae43868b9501da1364970830b214a125430f85511db2123c5bc84fb0e9e51240d086bb1816248489e81a1072a31e417895311b8931e64b0895f18d6258a605c1a11a762ec467a4b958c06184c24a4b738a064c3a5b8d31b1d6d2d9e5d889651d863ad254bd0a521ea32823cfc6a31e25000637880650002023400d952725364fcca7f84df0aa2044c142400189be1d3c37880650a0a1e7c0008b7311d22a5c1398b5b9d963dfc0b28d3c952f23a428284df1a0219bc474827316b62a5c79a8b5582ca3452474c373075900062a8903d062a03a427d850509be1ae4386874d0c16198476c8d2d17c60bcc0a8815502e601bc13988e91f363be47bf8dab00023d02474c2f316a91e7e2a884fb0a0a137c3a786f50de21ae40328b670f3e2dc413988e900ca06f49c283d1079e2d523cfc0650d721bc437a85510e9e13ec2828b672892137c38683ad0762030c11d90db079e0cd414582f30f4606f45e58b210f3e2cdc4b94b67a892137c386874d0c16198476c82f316ce2dc61398e631efe057c69e4b6784e6505c97086bb150a3b14956839525623ca21f0c61507c11cee39d8b9496b70bcc86d83d102a12d661538f0496ab49447628a85072a3cd2422c70d25de55341e7814e90473b144228a8510464a7259fc33d000d2cde6b68e7d163100968f180250b712cbe5b38d3a963337a40ba8e38962f34dc2474a97a0c23b2a4a9c5750eb525464aa839512dd24864aa81b114ed1dee0d8877a92271bc4994490b80ba4c9a032c50500c923ce0908bc08f331804308860b226a0a4a2ccce93126d0ace0b3815d19c1030e06184d884eb18e4a86423b8e1a163c81880c386524b82032c0650cbe030c11d81331792154c21d96bd096e116ca27423b81860194159865f0e1a1ae4378854f0dea15443a7874d0a0e51248e28799010a116c13a88f30b26163c1128b752c52334c1f98a3d042203ec11d846500c2163c2cc877b093631e40d98bc084770a0c14483ab0476436c10748f38c7e116c28385510d7250fc26c80ed21764c3418595c907a6068401c84ad19411e6632f870d0606513c2d584bb1db234b4303861b08c628da061c0650cbe04cc06185532d7a184c284870d083a4b820abcc1f259d030e032850705de1424159854f0dea04cc38681570b5634b49708ed901860a3a2d5c5910b1e184c20d85aa82af197c3a6874f026643ac386879909b203b469692e11db20a3caa08309124a12ec0ab827311d31f7c457815b1163059467448af9a56056472847df99ea33f40af8e268f33164430994710b57197c2d54665966e258a2d5d33f2cc9159e5dc849b982630140b18bd8882f34b414b43e591d22362177c45b29e10ace98a81bd026e43ac9c2865f0a9e1d348a994a32b22065406b8de1097650e497387ac85570e341cd8a8080cb4b8c37880650a0e471213ac085010e51da032c06525c615442a786b90e1a141c155827522a6035c13e8ed90c0618549e1833505250aae26f93210c7e09f424a86131db109d6283806525c61d3c37882750c06184c590848d20a632ba13ad2e30e1a1ae4032827504fa033c2a894490a0e153c378943f09b203b4696830906164becb3f94270556105c0118284855732840348285834223ca13ec28f1a9634b213ad2e30aa2512428380650de21c3476c86030c262c842468275019e509c9e68b7084eb18543018293066a4f7a139cb590ae2159a10cc12120ad07364a985c312a1030e1148d7305de165203fc22921ed01969c292e30aa21bd42a786f10d72097413984fb0a0e019427d94490a0e4edc386822f1a5a52cc0e68d5319aa4f9c2c8858f00c22e6c24783151aae105c016807f195e2c5c680944d0baa048487687df241d0196a24827d0e864edc9c2874f0dea1bc406180d904ea0a1c6b983e5051601943518613066e4fdc9954065819e1d0c37a86f10e1a50fc26c80ed00d618745f1830b011605548529171255201948d888af1162170c73340c3818606de3018615052d030eaa093b7091e0ecca2482d70e1a50fc26c80ed17c60c2c17e82b32a8a)))) (q (q (ReplayFast.packedGroup 6 0xea2597c1331db2031a0abc1571406059c4a945e180021d1446c93130c1618048fb870d165e1bb428384fb0d4e17849729152965f00043a2860b02661c3459780010d721bea6f4c4492111379635a872e9bb75b144af4dd5890e137a5bbc95f12c625a44068960800f2ddc0034935a6220f3c49a92f49b9b1ae45d84d5783ce169a49cc77b1fad001e6ab8006926b511ca0f48118cca096c4088939237a24d2270c44509c136fe5ac919920c936ee5d689369b634b5473a9199056e24ce9d589329b23307c7ec4d818ffe1afc1d54d7f85a656723ffc7ff075535b603e899899ab066c8d540bb99aa02ea6b0c137211919b626f866c9047208c4b94b1996323a5a6afcbe302a133de235846719ed35661c883951351355e7058f21067a3d926a9d6991d7117862f085a7065647aa6a0c1331db10d66284870d0df64e7c1ac9425036d0d662cd84fb0a1204cc353832506b127fe0e5861c926724cc6a0893713fe34aa6a0cdbf12e63f3269ecc1f1b7e3b82499cee113fe3b4240fcd031db611ac768466d903e1fcc499866d1a5534de26484cf2c211e66308860105261e64189466d8cda35623c5c3c10f1534ae6c88ed09a3b01541ac4d199d56377419e8e8c9a0f341c7ec4d11a3262c8449b8d079cf205747704cfd889217ac119946e839f073c1034cf588b652ba670c507091d029e05396ee99ab03249204cad8c7e0a5263cc6012c1928365068ea898cf013c54b4b738c1e180406f80d716e5001e7a28f211eca382c0038db0913f3d0444f80bf1b55001e05f811d000d302e19f833d1eb50ce66fe8de5067237ca5b9cb7315412d9e016802b1de927d64fa8aa896432d9c5904bb181b241bc02788308e631ad43984b779b6239a40c08e0a96d704cca2f4b6796d639ca5acc2b720c92d5667c816b1d5d031e063916b1d712d4e76d8f8f02b639ca44fc89f1e812cbea1f832509b12c8649b8fd8833f4e840cf4b178a12030a501cd191aa219bc6a1497580a201342a9495784e6254a499c9751282255c937893293ef09dc8f549838d8e0cbc37d49539f8e3d2c3378fd891b304cc38687450c163b6235dc2832a4d0f966c083e51ade05ec6e645ab8cc2497a2cac23323d50f960bb81751abd096e1f288d916b23cea0abd0331d35019673781751c1d000612d81330002197c28484fb02ae111403280e9207a05440a78309206223c2032c70d02ae2f2428481330e9e1114000850504b606f427d85072026197c032874d0b2a16ac26e89830d76254c24493f323fa02248208a0e92a703ec26e870d0a0a141c58b8b9513ee13641e9830b01562a5c2568952930703fca1f801b01122e522d5d0130e1a13a418185ab01aa50fc35d8953818e302a2cac4450cbe1c341d680c321b6184c5ba85ab172a2d7c25f415782ae000427d85090266096c32f80e9207a05448a394e12146053c18490c100de40c4b3184b882af04cc87585050a0e096c809806512a61d6c73a85532342478c0ab8c1f166e4b620abc0010266254c2a985050eb6096c87591e30a0e46840328595037a055a4a9c5070a0a01940008595091e096c0de85090e1a153c2d580c3056522c660f93d0915f2f8c9704641829e43044c143db88b6436212dc25b0002197c032870d0c8222bc45884450266141c2848505179203a487596550e9a50dc17b83db11d2066c0aa8a0f0b1e34b41798913242645bc70b857122b5244e489895302d22d524a9ccf102d63a52489cf351d22059c688490ba20e2702458c0010cbe096c4578ec902661414074903d12164fac458946302a9242e32f819b079e12ec231815491630194000825b0c82141c282848f11621d6c2a785aa9163197c386875b069e1ae40cd83cf25de12ec30395c8915f063c3a6425b84b6000403286408ef7484c8b785632d9919069f985952946036c3bd4595a7e6197c25d914b08c6023212dc0010cbe1c3412d875b0d7e04cc28285532d7a181c30980c30e690fae22d863b0925096e282825b0aa2153c2ca80010cbe1c3428384fb2892068401c84ad095202a499f83eb172a1364a4b943e84b71414000865f05ee50dcb2a85510a9e1ae4378859500ca1c34283944907b6123c0d085ab0c8200e405484d9287e5254185825a8b2b000409b90eb0cbe1c340e194a3262a1ae427d805700aa034460086f51bc216aca1b8d2d2a8a08ec2ca943e8ef751ec044801b0ef5227e7028f5f1e3636ac2c3c11d167d0a16304889e8107117c03c400180ca020c9f9813328920004a3e806901d2053c97a8154800304cc000828523c6154a142c1332892019404193f300024c040d085870a0a0a14457919325e6307c7c8815b02d239c22c3c5050a0e142400085870e1a22c462180c2916313ec284823b050b04cca24806501064fcc0008587011e4a6ca93894f050922be767946e8fbf0c243e547a3822606a23bdd1f30341020e000808312a6000404183c98a0e1dea041c08307910ace3d180c7818e0acc45747a399ea1f7c0b1816b19b5031e0ad81691161020e27d80830d8e08ec145832f066a031c80981330a0a141c0008c53037a0194386890b1226154c73a85a500a2030c5908bcb27ce2a7c63340c78002031c28385050ef72f24247457382d2059c6934097812e15ac2b985cb1651031e06383c88843280c2b88b7687b7141c2c68d2d2981) (ReplayFast.packedGroup 6 0x119409994a316422d6c256809b22252c8600989570a0e528c5ca850909de0684590940a92af1c2c2848507172a030a479c8f3095a1d644a9d28f033a4f62479c1a10a4a58a43ac4211a1be0f52009c01300de00e4074850902aa13bc5a0409b842223ca009c01300d24bc42a5809b01d240f40aa8b2f0e1e317c93d409b802601a42a3854b264203a4283903d0a1205541cf848d0119004e009809b08d71afc173c72d0c061c2c061409b8a96004c0b982e7093240f419a846b031e254c1398db91ede3d2c6a68fa71dfe088415182610135254e4a9915288d714242a5903d09de255c28481a706e611ac5bbc273198a330c061446b8a1211aa173c0130a0e0b9ca51848f167b09cc7eb42e78a12152c81e84ef00260b9c4abc03b168211ac59088e984e6330a173c54b207a0ca419a850701d2152400981a706e6055403a88e924360a4c59e860509be51cc2f18956813702fc04d878505cd2dce2a4875896b70354b6a40138026063c09b8b63207a13bc2a4832916e5107625b8c5f2285004e099903d0d8e0ca4277854916e604cc81e8549083a23a41b98547066a1b1c28380e916b605542c7858d16f63b9400988b113152dce927875896c71c8c374875a96b715243ac875b0e1a1d0c39187271d652d56387925a96831c3c1bb96ff0d4d2cf631f87ad09292cee76f81671a9d23ce76f8f711e9e3edc7de80c911e52cbe034951b073e0552590c33501862f8c30286192dd92c767e593091e9d27d634f86a3018507567fa901524ea0754633495396e63002235c0e90a0e2e540aa80c300ee181424a446988d63f0c6a484691f6524ee2c78ee5195e316c3378cc681172cec0454939a5ae2d7ca2793f308b6568a49ad085211e1e1a46cc8d916c5169633685730b4a4cea235c46b1a72119c69f446b88d611b47d649339dba3a5c3378ecc91b333dc877481182ba059c4088ce49063386c715866f1c4515ce2b9883102ba059c67548319c52058467f4811a58a3372376c6ed102238a40b48e6e9023056c0b18ed68ddb3ad4729815d1f1519b6a0a8c148b4b305c65f815d17ed123662180c30c0a185c24645739a9239bc0ac8ed689c74d6490a929289c34b9c107830b066d105e5ad857316a90ea61bd83d686b3265c4cd899f233a267218bc93b13e908061008beb19c90a2e2b2900a84eb4d1c33b41c18c42189c4d0406580ca3b5a063c0c71dbd055e06a91c0818f39dc0ba8e14804b5b4c76d8d4d02b239ca000c025000241ca04bd1292595022e5a08b3c804b031c00093a1004a025c04581570fae47dc1ac8de923264b5c28281c082af031c00093a1004a025c04592d70a0e47dc1ac8de909c2055a045c9350f32022a063c1332892025c2828507000247dc1ac80251bd22f241e480c71b61055e4998e74818f4c4496a4097a70a0092045d3112b31009606380250fae022c0128359000247dc67e8505012e031c96b901302ad070668383e5126d055e1f28d10811700042828359004a0b4c09991f70116023c994801b01fe48bc4ab844527b9031e01280012622507c9d0809703424bd43cc4097a602009628283590792031c282850906b200048fb81c1265200948e694110e5a18043a5921d183e341a012c001004a1804282874b0c12070406390130a12141c1ac813323ee14cc4ab84450cda025c1d4921d062d025e4ab84e300aa130480991f704ea16946538335204234044898f6316ee45bc8bb8d53012e05946a640258382031c80985050a12141c1ac800123ee14cc41191a302ae111433684e300aa0ea40a890b7041a47dc80983a901d2054485b8025243a316414540259b76009440843a9a5da5b4459041c1818e0d640e0428b9a02244c7cf85d31c2d031e0008d890a0a141c00091f706b2142441191a3018e0a2c1e7818f082e0c5a145c00106b24e849888d7f018e1414418850718f200048fb83590a12208c396828b281206344a996c51639031e06385050a0e00048fb83590a12208c9d0931103521bb41d4483180021d2c1e784170a0e47dc1ac85091046468c28280c7031e0c5a063c505079e105c00080c7000247dc1ac85070a12208c28294090751208e224950d0bc5105e000835923ee0a2c20b46ed81aa19b4059845f092919b622292de882f1414284872d0a0e0eac1d680fb066a486c14987ad0bc6093c125849502aa3284028804b09c60ea64a98a0302c238ea1acc00123360ea41ac81330a12153c5d843598a0a00041ac83a91ac2404c8fb828b23364bf43a2860123f636fc30587490e1a141c28484fb18f21a9c9db8ddb07ca357c1bd88231a550ea600083a906b2404c8fb828b0e8a1c343058c51019e14242a780ed2642376c94a83e4875314141ac901300020ea420b87450c221804386860b1a820a543a4919b19aa47ec1d985070a1213ec63c86a71abe0dec336441780021d141d4860b0e1a2cba1d4c1bd06b300041d4919b25fa04cc6e6919b05e61d1430586110c021c341ac86ed1a82105a1acd19b05e60d648cd87450c02184446c92fd274204cc0d0803901a61ae441848d985e6236406e93048753141400093a10e920f3c1d480cf260206843ccc0690bc303a40aa43a980021d141d4850718f10ea626f85e100021d1430091fb0e920f3c305919b0e1a055c37680ed09f61a9c1d493131272244a1d4c3290f32)) (q (ReplayFast.packedGroup 6 0x1f2e6868a27215a2274ae5426590f24d646578d5904ca0c243e584e31dae05946a444e38ade1594553426590f232bc9da8d3919ae138c6a4826304ca3d248b98efc9a7321e465793b50fee138c69c857b19fe098c1328e9722e63a0269ccd391a89138e7ef935909be181c30084e327b60c0a69cc26304ca3d1c8b98efa937f333c69c8a7514e62a0c9ac8a6f137e29f269cd35910f234e4688cad715ca2ad44d58d11161134e643c93591a7232ba6b0c6472b9d35664ce8d59132d34ee8f78a4a9a7334e469d8391133a35664d289bf8ac226fa6a0d2ab0722262269dc391133534e61c889969a570e3450d4caf995e3e2a688c4ed2139343650f919d1431341e97293308e671ccc5c1875899a7334ca5c4cb399663f5a23dcaef073628821abc35708f52eae5d589a9072e28aa67ecd5913220e745404cd799ae3b5a67bc9d3072a27ba670c24b004d335e7e1857f1f9d334e75d8ed50af23b423fbccd30fee3b4a669c57b0afa3efa667ccbf0eae3f5a666d28b1039330e577839d133d3306854924a997f30c463ac57118e932ce76f857b1fa532be75a857b1f0d31d62b28ae298cf1b545254c2998ce2bb20c3cd7d030e37620fdc06103f62f046144c67949e17ec53b45258a4a125caa64b3f9b5a3d0c7b08f1d167e381a62cc5050ae530ce53e814515bd30c656c856b15dd305e5828a55069a289a5d8c085152d1f9618c8a75149a1f945704ba79cee3f5c0ae8ede96c315c42b28b6097473d0c78e829f1f392dde2b2856f1655119e030846d08ce2e7a5b6c75b2d2d2d8e6b18e9496830184217842319492cee53e85fb14a92cbe524834d14352c8601e858f115a23d40d88b6c963f41aca414949807200fc25b41779b6e05dc7374937a18212ea491c74f216d23661dc8a548e3b0f3c3a447138ae248e22a6c71b0e261c6223dc35500bd11ae8548ffd0e310fce8fa8836813f18d491d408b8be61c72009c01307e6163c2c680612db60fb404f93850a9237a4235847b0a9a1ca462186bb1246306446c808a924716342c78c1f0b432d04660454d8a0a2cba23dc60b0eb61d12235c06107da1d64ae38c3318e9027e1f9806107da1634301858f002611140708299276e528c23d9073251e11ac04096550e520bcc0219437259a027c49b8cc688d7004c22293b708f611ac839447b8026111499283f32db6153414c806107da1d5c6668c3318ea0a642c6858f0d2a168423d803f1896248a2ffc2450bfd0fce1f98b20927b2c7c578477792921ddc49e4b378a0a25ca590c013270a15243ad8b37259a2cec5904b3780264e142a4875b1dbe39dc0ae8b218a0a3f5a4fac45f016519f6311867c92e73f5c7e5857d1dbd22f63119093083d15365b9917e855f0abc15c861c88f7153423d48b19dae383c0bd8db69047188ca48841e8c0b0adc80845a18d2a5bdc37d4599a2ba0a7c1518d8c8a4b181430b8490891b104c9ec4489871646d48f0442181aa4be2178c2f11dd234ea053c45b22c9004e2828013014e3322061d65b1dbd004e009924901850f9607792948187004c28483e518ba030a1f2c013014e06f4210848907e61444012944f04e60f9476d8e111f8e39cc6dc8973093244c2244c4210a0e14242464421814e0fcc2108273198a2c5a210c5490a0e004c05381bd084253848518151271e48748a387d701d2009c1cf89d912fa31e4037877d0a4a2eb46dd8e131ea110862a48445026614242838013014e0fcc0de88b109ba009424488230b4249dc683859908423b6a411c823202a42f2458c4450026029c0de9321004914962f19275260e08b485e43f38e162c5a053c9f50c1615243ac874d13ea151c2a4875b01021d6400981bd0b1e16342f1860b0c261a8490e96b5164222c404f8cd7096a149459b409f8d425ad42a58547117a03ec84c80a725f20c0c04f916c814f01841f68b9507e6029c6189628917b0e9ca0580ff079a4f64053801b117922c635096b50b1e16342f186150b22106429885c916c622c466b4b6396b64c8404184de9643163c2c685e3126e07624fac5490eb22d8c38680c2930b54cc75a44e38d7e138a270d22b09c10bc609d82f092771c1cac048f38c4e32ca453c6232c49151610a854487c3182c1f040c98192343227ac46109e92046325923e87d30dec1f444ad83da53f223dc445114d0d9e31291a685cf33bc1308e2e81370efc04d41d582ba05645d1410da25e296a073cb5502a1005e4c280172a0d026e7f883668027004c197854906b5004e04d93010136043400980e70a12141c086848d05ce2dda073c5090a0e15242a3854b09de036c181847b26421224479806719a612b49f9902d272609ec4fa853101ce17240ea881124ee307c66748f38a120684292940b13ea255c25f860b24f520469f9827b27490436086846b8a921d6a086c70b0e4604342a385490a0e24ec061410d81364c04009844526420c0c2a488f28137004c04d8b21021a2cf4009809b08d604362a4810d0eb508ee30580c2821b1524284854709de1c2c40891530eb2012c068823b13ea030c20e859122da106408648118e4e1c2c2a485070a12151c74280c30b1e335c772881128312d060b38ba6965f1a548594b2199c2026e00984450136526c97c84df009603540d080e70a4a45b428480c312af183430b84be8137141c4ab85490eb6) (q (ReplayFast.packedGroup 6 0x1574761884f2b062b643838aeb15962ba451084ed0b16172c5e18a4e909f3b0c4918aed10421574427907915b21c1c5758abb15962ba44f2899f140e114c2c59601047e189c813484f95da15d456c8aeb15762b2c57496cf062e213a783d6c10b1e1c3431d8c2d21c13b0e1a5855d079e4cb2491c34b104215741e7874f124641cc9bf87470e9618048fd855f15b21c1c5758abb15d227944cf8f0708a6189c11f9553105d29768bf8a5c8abb29dc2ae8ec306962084b2a8aed15b22bac5278ae9028a576cac889e49e27408451b455d959629dc1a588211d862b647898aed15d605142768ae91576114c2ae4f138e9e4c44789455d8aba44acb004ec395960d2c4108f1b2caa4cb4ac88aed076619645758a7715b2293c4f284ed028a217c12287e90fce1fac76190ad2a5a2aa49ac89d9074a3b140e088109e370d2c78d83d11e253c6e996834a985b1afc2c78c2d040a03b48524f1394ee2b6455d8a4f13ca051427684532b3e217a488c911105d3c1e565959715753b0e5278a21121f0bfc4874eb7828a15ac50085f10ab13a462768eb72231335eae9951911e529963ad9446926b18dc49a482195d62bbc410834b079e299423d920319852996410862306964dc4761482190422bba500c717110a435c0a2856b0ab2155c2fe868f21c5208653b8e9110422bac1a595911e0d20861a58e9115d629941d98c310c46335c38d888521ae403c4108a010d024f8a532caeb0e920d3c78349fdaa3219c2410ca010ad6051478990e313fa17f44104a01940244fc5324f13848a44fc871814514c90a3631f828d09213c1e3118ec395962b646358aba940f192c3228a069d7724a4102929897b71b6c5ed4eb7a15a56e21a5c34b15e13a6e2c58bda881b1ac42064e9987424d62531c3a326b124d61fe86c32a0d0d2e575834b14c63a6c1d0951f1d323aec7628eb70c7644542af8acb2a3e0c243698ec3070a0e0499b86112d3e0ecc842889b0f7a2b648e985f1126a17042dd89e5133e293c782d55b15d13b0e09d95cf15b13ade1a58e9b14c60e84a8f8eb69d770d2c5318e9b0742547c74c9289096204ec2af8ad92b9e2b2a74dcacb15d63a6c1a58a631e0a1c3c761935922fe0e243ac8ebb038e0f2ca05943f025e068a75dc6d31d8a267c4f28a4f1d76189c1e191930b8224d274dca630c8e3a6c09d834b14c6191c3698f071d8618ec39c8897214e2b64276855d0896114c8a78aba9e0f0e2409d8f051d863b1456c899f13ca3aeca6a8627047e3fd43d795629e0b0d2c53183a30c8e3a6e9ac8e9a94c72b2c5758a6319861b4c3238ad921d22bba77fc56b0d623f92531c34b1dfe480c63483b307963a645319083112e1d945738aef1862481a77fca6308f62bbc56c8aeb1dfb41b487349118c4a244277dd13f149d0d2e1a58a769df3051487e85f72b9d3bd618086ad1ddb1c248cf4eeb828a472249ec4ed2bf51ffe3ff873086972bc449e8acb149e0d2c56c4ee98d5e2b9a772d2e50bce40d422384b69db31adc9644ecf869e511a764c79b01fd22be38788ae9d8b484c5754ec38c8e3a6a75fca770722267a75dce9915d62b2c4f29213133e28845739097047e56ac8b04eb79d323a6a754c3a325413a6e56c8acb155232562b48c949d33191c9434e9387464852748caef072a29da1f5c57507d5256669789591f1d3a168358891083d1bb63768e518cda2c5a636d2bf0349316e7ac8e851bf530963528e5097a731b45df8c5b17a6161c6124e85867a3c522c3c0bf0b0d39f615182a71e0d027682e809c967b15dc59e46178d7e49f2306c60d0c2e12ea6f6cded1e61369e79f8dfd1b4e3d6c2c38f169cf70c5c5754e75a1823282522c56b148939c635f872e9aaf2d5c2b48b348307060c6ab8ebc9ccf0c5c952426f887a09bc80a4e6380c20fb48dc4e51a4020e1a03cc25900f138be60f8af52cea2c126a5cd4b1b8e0a3a702cad11c0a2c1a4e2c6950d461a844e24e2395662b8c8ce8ad49bd7017402c8dea9a3b11043488d1d09d1382e02d805309cd3826a888c99046e1bfa702caaf144e463456f4e0195aa29cc1c78a1c9beb163436192ee936326c476f4def8d2a1bfa6f6cf731dd6490c6924deba07e51c20c1cd57030506066d28e5d030237ea6e6cdcd1e91372e735857b1cdd35ae8dd847c82f335ac0bc92709ad739740bf8d6a9aaf355c6f58dca9bd3038499846ef8dde1a9a6abc17902ea37ea0becfa902fa38520bdcda51bf605ec75e40178d720ff431b801697bf1d447c94a9b8ba62f7a522c6af2bad0d2e0a2834a8c7318e46ab495982ce3ae245cc8b9153625641e28a449bb70c743e8c7d10e2d375e08f8dd69b57036c6d594c29baf04946e84db3805a00ac73d4cf58242046c6f742f5846e40d467a82f49af735ec6d94daba3fa4bda0c1ce29030637626bdcdab0afe35ea6e6cf470af63a5a6dfcf6d1faa1b7c7e74d4da2d605940b48d4c9b771b9c3534db181b64b726c6c0572c7d0e664ca8399142d362608e8dd69aff08141674d598456073a69cc6a924a9333e30482ce94c71b4c36a8a6284cb333c132935915962b645788aa915d6344622885692cad343632395cd0ab9335e1828a4e8fef1fdc66b49bf89da0032132c9bf199e4d6443c8d1126b2138c7ef861f10f209945648aa513362b445258451099a01f4865906708e5) (ReplayFast.packedGroup 6 0x18fc22d839b072a287c5138a132496572c387824d229e1abc44d90411386288c4288a252c1e28423b5c34b0eae022c369809f0fe20eac6468c8b261a091c2b284ed23ea22143c3876b15011fc631f86d308b61c3c126914f2082175c39c889b112e21443b2878713de2c0452c960f1e891e1e2b88c971e523b0a123ca75048e278a326c2ab14260e54515453d9a9e05949cb8ede88eb3d3c238cf271ee236f42c38e14813f022c1a584e3013e2b245528ad107e3054c8658a4a82a7226c44b853d1139027e045834b0f96027c0a992ab04da29f456f89a51ea22aba136c4e30c8e22547788e4882a7138c12e826714fa2b7c1c6815284cf1b4c27186472b96225444d889d1bfe3bc441a876711c6239455391ff2c26133411185810b0a14d429c81b50edd027e045834b1c461f2c35a83f104d22b7c4d28aaf072e4674319807d08a220bc40287b108ea0fb404f89eb20fa24a416b822704ce076cac28af4813f0e5c3828655047e5394136809f15e909a61a584e30c8e572c44d88970f6220d485383590c4e0e5c22787872c26170455391d30bfa09a48b081d720fe2aaa227c2d720fa34521f8c70b049a18f41f888fb135a195432689eb15fa1e6c75d43f18746020431e834b0da6138c32395cb1132225c3ea90a707e2573c8e9919d027617f42258a471d5255bc82182ff0766344432d8aad03fa4494add8345201a145c3378fe887e3572c44e8767113620d442888050c8e0e8c126863d04ba1b4c27188e311ca2a9c52684cd0c4a47fcb0985810b0a170416b82230a6a14e40da907d21420a543b7804925ce01ec3f8943908e611c456e844f03fa427c1f84f63871a400a7a8c301209d388e1a5808b1c4621f65648ad5154a2b4443e918b21cd388e1a5808b1c0b1f2c70295cb112e429c3b28c271c453c861d584cb8996284c51583951f25132e1d582ab1f25022e1a58ad70116132a1bad04106ea48043534a0193562c243138565145a0e5c1d88b0f0eae107c3588f21110a280486b8a8311de04ecab744cb93562b942768b09213a2ad422d8565145a0e5c265863b15f63a6e8a78b65874e4d6257dc9ab145a0e5c26582f307ce19d62ba8f4889970ec43ab8f9281431adc2ef83fa8117132c0458a83145a0c041c6870915ae1c2c008834b16122b942b284ed028a028463788ef07662194417882d10662014835836b2b6e17cc2fb85fd13e202b49869605156a0b5c266846f0cea0fb42e091c51dfd022e265808a938f3bb447749098d622802045c34b25662c3c5418a2d15ae15c41808ae5028a23bc80e90ad06d6223c04544cb8696132c35a83a315ae4854584855f14b62b94484956f13e2192c4e384ed0e0e1b6c22884cd233a20bc416914515f524261d1890915ca13b43838a5b0db618f4008813b029223bc417882d15f64d6455a96b708a2133486091450c86410a265c51b06962d94126870f161e28b456b8ae50d6213b48bd8ab50c7e410458484cb0c463a6c52d4b658ae215945b24d0d89da343274ac98f0786261a71ccf371d2e056c71c4e1b811a44240474b93ab962e4a68acf511a2133c600e893499bb33c468a816702ba337268ace3702b23452678ce1b1d2a05846784f518caa3d42690cd211ec6059c0ae8cde9ec738740b08cf29ea754740ad816519b93d464d696cd05ba3d424d6cad11ea62b7a082c10513593d6e7d28e5d02c234d27a9cc95155d34464f889eb13c2278c68889dc9ea326ac4cd8c95132d335e2e58cd69e8b2c1c52c8af9160253744f74f418b1619446554229879602b483e89290bca08a4b2e8c6c9e77287c79aca4d069a2b825a1cb4314393c861d882f307ce3ce25a1c56b0d6248e45a18f209e672b7c794cf2915a13a6e5818e9b14593bd62b58fe524163bd2794c56b1fca1ac45134f21910a3f8452590c313c13c6e36d859e9dff296c36d8afb945a167c57d4c6b873a31aa77ac6b114513bae52c859f15f13a464f783c314b12eee35495ee89cb13949dd48bf87362872262c6490ad213145dd8625117e19c2491c56b12462b1c5168e9115ad248e4918a1b1dfe2ada761d239083e28ca5eec65d05a1225653e8a751a2229ba3d7c2412a6e1ebc86b900f112924f63138241028a24f42b4845100fa2f72535c45114d60e442634eb99a5e27aa72bc391133939264ce83912bce29326bfc2dd13c134be95e89ec84d7189c16e823f04d5144e1c685129727574456947ff8d6a1ffa59dcb3b16092b365c98acc97af13148a247b3abe61ecc84a4b8d93c6277c5c689e08a271b3428944c78cfe131a5eac1611c912f0e75c8d2f02b2395a128c2511afd274601181a08b5f1b1c2d7493ba5162f5a3b5c9d1161e568456a89ef18822b8a370c625195519ae558893d15c1173e35486e08b5f0d5c37e455b84821daca9b412b82564cf2290d20714f1010642886450b9616bc2d681f908020102265c6d30dae2c0a263c68b0d0a1a34776855a894b117c86242479bfe400450f40958806193c36b858b09da114c775882f105a203c4288819094a127c26588810a3a148433584c70b9e52f45ea893b0f02091c04a4b8dab9a3baa503d2471425054e46c8152924715ac23548bf87da17048e2484f83da3f02410c8970eca22fa289c4ed028a3bd477543438a260d0a2aec63f17190d2e1a5855d26e2248c576834b1042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3cb018a4a836b012456a80410696237c46e8ab70dba2b441cd86b10ae2192431184c92ca6208c5be8887086a088c0da81b3250911562dc92170b8217ccb124343848a485a024c049069617e463a8ae304d620bc41690d7101e20dc1a18b0b10521324583434395c6114c2768707160e1924264849f0b0210048a48515216a3baa024c5f906961c4c44290d72c9208a456f87131116221486b964911ca238c44787670faa223441a839b0d6215c40b980010c92188c26488a72ca657fc44388230b8210d429c8ae1036a088c35c80490ec21bfc40a877f068e11541a186db14991156428880f080641c424f84a308aa50b21a1c4350b822b742ec86590b76162452681f917b60bfc1a145f980822b14020834b0e26221486b8571157213b443485f10bf22f6c52447b589be3e02114c229143a08a4515822900820d2c2b88a2d1436330450f462f8ade18ba33ac3bd163e23aa28dc56518dd13562b296be85db176c85a910323ce3e84a60426d85ba208a135c5652b2d08a61a58c75008208a41358ac915aa22fc491426b84d62b14b2c8ae284d71ac491c8fe5110a51d455c422995ca146c4918b0e81173a4458740418696010450f856501160d2c136804109aa28745148537144e000450f88cf1f9e15d450c4041811613541a58041045215941358ae08083292c56986cf069a1ab417689e107a24cb45678ad10082555a176c6ad14960d341768a73079e4cb45678ff915a10bb61a6838d227e0ed45fc87e7121e2b3a114c08b09aa09b4135822885572bf40fe89ea84d7022c9b886ad0d9a13541a582ed0556000453e826b15bd0bb65268a4304d70e3413542ab8a6e0d6c1a68f688453295c17f82ed134e0e5c1148a7f04820aac1b283b3251d08a61a582ed134e2b842768b05045242741798f9f0cea2ac2176ca570e1a18f4040937114fe0e34155913f13da0f4405693112b4609249869605265a118ca6c82ed15c240841058145146e1eac3c3c7291cdd0aae3f590ad1fba2b82136c34b055609b404584d5055628a45158a1126e2564450989c3072a44fc883928c8083010443f42ab8f0e0aac1d584d50eb63e4a39ec5370d5a1cf23c3c08b09aa0f3c53244d5811659541a593712b2213545158a13144e28444e185ff8ae20e542ebce85227d1356045865f0e9a0ecc9b89655075656441a582ab0bfe175c1798c7509aa3cdc8b786b12472221486b8eb71322274c16e8a7c8bff2b5453989e10ae22f3a2ebc08b26e25954155865f0e9a0ecc1d5959106961c3435c8c7509aa13b47c58c83190a15dc31f954d1ca630cc0a28a811486188c5ed44d594ea2b8c5e789e284d7159413541538aca054a227c6c90d521efa1bac5371f0e3f4c3948fce84db15c42b28a3484d713b41808145138d027e9558d411425022e045875904d645fc04f4269ad9a2b7a04fc08b069617fc2718b650696138c04585ff04d6027c3e58269255622541808ef904da2b7a134c34b04d2113c4d28aaf135a2b7c1cb919d0bee1ed2135c34b013e09ac3e7887284d72b5c5008ae4813f21f404f808b2ca1027e04f826b10fa022c1a5837509aa0aac3c38b0715022b8cad0876a813f09ac43e863f08b6022c1a584990e1e09348a79041013e0dd6564837515a1027e2eb84650da61ce444c889d104e1d9c63a8aab0a6e160c26a809f0b01135650f8ef51455027e63a86d3013e1ab448088ff09aa2c02555cb0b1dea2b8243ec25d01160d2c1358aab10fa18f4271961d07122d0c5b2cad1154a2b240a98b929687138c44a87cb04ce0c0477c8ade90fb0d2c43e826a955721f431e89098746587243ece0510f917fe5868ad715ca2ad44678b088787192c2ff426b81160c6204fc6d324721ac4442924b1fc259f44f1408b84d6027c22d808b06962b445648a1d06ea266c1cb83c310e618ec8a78d3b14e521ce568899b143a0e5c564864715aa319c7bc43c384d62874045809f15a22b241a5837513360e5c2b282f313c20b7433a875707623ce21baca1d08b618fc1ba95a3229e2b545398e010c4624221baca1d13c22d0c56a8a631ec629ca1a4c6b90e1e0dd2135c3490696022c04f87cf0c76116c74d8b650da61c141358adf144e27ac27686550e72226c44c885126b22aac52a8afd0b3e1f8c8e18af484d7191cae5889b0f6220d41e189891386189c16e8677098221ccaac826a90e701ec1f543c3ab96225c8538899113620d43de87b122661b4c494856509da21a42f893590c8e0e242ba8aab07b60f0c4f38987101227a21e1c3c3131e21cc52843c38e0a0f0c2cf8c8a87b7464c9b083da99172684aad8af2955718ec35a870b06eb163c32d956106e924a64ce89e3072e21cc47987f1a3862b6a3e7c75717560ec43c38ae3160e1dac09d87cf028a55bc54047cf85e645bc79c47878ae2325c799476b8aca35821a4c34b0116027c1a48a632ab2116cad186d3048e1dac51389eb0f9e29f23b5c5650da613b438286472b963bc444c8a130aea4d641778a790b3e290a177c3fd1fea0a241774349813e18fc1a5808b0da6116c23287570ed60e243c38ae314562c1c48088ff0aca13b415586472b9635848fa870f049a453c8e9889b113204ec0ad8837208227bc22b88510faa4cdc1c285850b062c047488a591e8a083c17e84d1099e14e40fe834106920ff48e78f188f0f) (ReplayFast.packedGroup 6 0x4a3c0c9819508761c3427786bf0a56528c62f8888898b4e643d544c3802e502c1454137826e0f3c0c9843b2882005c38684ef0d7e4f648a08419094b163c444445596ee355a21dc01705171d043ad4137851604dc22a940b002e4cb4a20874d0c16566c8a989c90d7e22ba09bc455002e4f04a0586bf0e9a182c38684ef27b214ac7dd8137087640aa22ad5ad05171d34305870d05151136126863d262648c430e4443a736363a21fc12903510fc606c844308f90d86a05812f0ec606a21acc05510750d0e094933c85db4d44119863713fd0a2e097943e84d72cac2618b4e84cf3b2c3948eae848f10e4a4d422980962d320fcc4cd0b3906d6348911c80933604a084041a3ea406a00bc34b0092005c0fc8ad30d6a2b440208ab7159228742b282290e9e4c444f081b513361ecc8bf8aa4836b4a0c93e8a7307120c040da42298082005c5648ad70452159455b8ad10992192402493590aea3f0c70582470746266c7448f4905ba3b244f04247a6b20e2456488e1143a29cc1d383010cea0a2c5c682ed159d08a6568856507e22a920fcc34b002e2b4402080490dba2b2455b84c90aca07e40008229260e382c26f836126b215d412383cf265a36fc4a78406848f0e2450e86ad14e60c04b27851b105a21943e68893159908a600b8ad100821b7455b84c9143a0d6c525834d1ec107e63ac8fcb038f45fc26f4095812a2c442668b46812b132443a40178696005c02481c7012a287c2b2845304d620bc41690d7101e1f5441b82290d6a1d3c98889c30cae289c2648001093e1bf42008403068e289432c87470b7e0ecc1e78a1103f2284c36d8305068108a65148247144d02560e3834b002e012402080950e9e45fc3a786b504ce0f3c941874b0e8e399c321835909da114c135886d0451099e3a793110d6a399c133870709da09ac417882d10662144835843f0a661be42e0888106861d1c2ed83b328fe290c78d8a78887f20348fb834394f62ab44f4838d060232d2133ca7515be2a9c4f18709071a1924000844d048a1be421f8add0bb61d1c56d83b32b6a1fa44374247899257fa04ac1c70696005c0248041012a399c1238ab1160a2b843c1826b06862bfa123c53709c6099c2c04229955a268c2618fec812b02540e3834b002e01249ac83a304522c1457089a70c921324229826b0c4e20bc4078835093e589420084030b8216e457f4229838e012404a834b002e010429b86cd0d5a08a4123856504d620a43d4882d0992100441391c715f9091e9ac83a315be2b740008f0706b63cd413482f31e5502560e3834b002e01240208173048e399c271809504ce160429b8a7f15622c1457f866b06871964488426789c620f441c90a704d62b8456f8aa7122a19242268bd715b5091e35f870b26b215d41c483a701020254123856508a609ac417883321ae203c41a906b106e099c32484c92bfe127c53f8aff08021152133ca7d0a262c12123cae111ce2b7c56e89150002196456d8ff507fa09dc0f384a50a1d0256114853714fe23f4582809515c108a620186d7045215943d4422995c22b7c35691ca838f0d2c00b81c7045228b432984d5143d071e1a580170092071c5168a290a6e18bcb288a18838f071c00b824715ca2c342898a82848f071c1a580170ca61b4c39c8897214e09ac3f24229838e0d2c024804104520e9c95593591cce1ed2114c173008201241a58017038e08a4369826726b20e248ba889b112e2144853826b11ce2b7c12382ed15ba59bc3f88c8085db1c2c616912684cf097400b817300820d2c0e3822909c61b4c1338adf14fa13b446c8e9c84532a0c57289050e120c041c684ed04d60514416883320d656dc4f8822916060254584422985da3bfa0e3c0170696071c18c91751132225c41390a704d62b8439e8a4c838f005c1a580490e1601041148653068618ec2ba907922ea226c44b87b110a220d4853826b11ce2b7c4ce89290992189c0e383cb04a61e6c33b962505ae17048c98adb2cde2b7432e9339214a18721accaa7133a200456e434389c6399c26f8fc306863f2c8ba8729112e3e04853839706b10d0e271865307463e048ba89ad1136225c44e8805214e1d9c1358585154e0594312900684532b942b2826b08a620bc4078229156a15d483c8b0915f6192426483cb04a6127c2508fc3080602447448bdd160508a6135882f106a201441684ed0e0e43cc4d58eff098a2c2200bc0490696010455c85650452005c5618537158200044678aa30aea0d6c5978f668453005c0208a1b069601243a7931113be2ae4276917f15464674419906b045229c4695834284531d3c9bf8999213a2b0200bc04114360d2c56386d315721594276801715861ab429b91f510ee2cbc372401780822ae4563834b009213b42b286d30e0a286c56086472b961dac7788c9523a6226409d8a711546112c2ba8a49253e167c55e90d91c16005a024c049143a01241148a2a8947132441442298082128c0248229144a100c3278a1f2c92114c417880f093e4a7451345159f0215fc75a42298696128c2b880490452287cb24882f215a203c4478453240e288c28a8a290d5257bc51345158bb6289c2dc8649099257d2251c0410092286a0dac1452c9e442cadb40498082012455b834b15aa15c4358839b036a2b4c946888b110a1f3486b8ac92232)) (q (ReplayFast.packedGroup 6 0x306212fc6030de637946618c8483ff23ac033c60b0c261a8434d8067147a4f3461c8051007e5ad412184bf138a245c335941c80cf1a6c0ff8def00ce11dc4e240678d425074033834b0a5214acb4485c90152317a033c6a104be172480980670a52317cb44425fa83a182c30986a10b1e16442959461096a090c96b82f112ed07fe1f78b7f04ce097c36e86a10b1e164ca0e87e10696144429593a30b92084c03381ff11ba30523f0c6150d460e144bc8bf484cf0fbc09886950d4216342c785910de61f84a0e8267069614a421e8a090831099e92488fc84bf0fbc350859104be0cbc2958267002e50bca0e88fd22ce1ca43ab83ab0aee0ec486d80872d922d7c6f582f1048625da47ec6a10a56182c309858f0b22518425a824325ae237e46f8b4491b32364608411f80c200b49428123023d11de24384768fc3121c06d94270fc123ae60a8bf502b22e92473c32d0525237e61e8bbe91bb048c5f8815b18f907fea10806107da2e6c01681ff182230646078baf018255f20ffd42100c200b40ff93b1196d047e08f8bc491b32e840b28c7c8bf32ee42fc8b8902be2f620eac1d5171231cc60947af87221eba46bc051009613a244ac8951ca9136e26e84db002922fe72f842d1cc1225667681651c5517a6028804f0bd107560ea8bf302ce2e1a090c121180604745e24121823604845e348898f56542a3c6c13f027a29d2083c78d020d221e228920c867f29242648a54805700b40158b671b6615fc77b4031806a00c46b88d850afe361a19cc33906760cfa434c8691da9001e289800690fb3f1c76881671a8503d634f80f52b9121de9ac8e1a90eb384c4b5483f9ea651a2265c4cb1c811f3e3e78d1a901b24fc4b6834d129520066a6895883f72f040fd8ca48ff74f7c4e247cb8dbe3f623dfc48508f21efa3bfce9f067a3a1a39cc14512c51c1678b8c0b1bf902de05b9109016919ae24393dc8bb31c1467a8d891d45167e0748c8e8a7f004c000453d81ba4c8a272cd511dc2056473c44d58bb233ec0b2815b19cd132e75181591a3d10ce2198bc2894b016c65344438c7e1374a9e850b2b250d860e5908103ed099e00d9024826f099c2214017802e04dc00483610e82235c08593d289171424457436186b60022105c77f06310026245813700124f043858173281604bc1b086bf01fe41440ca84a50042082c23a448b802e122c400940b0345122e24581990ff6005a245c137002e122c004883b0b3a00921b0c6e306c1122e004863d026e122c1d18e7089871ad48ab448b802e04dc004859d00910cfe19f8f0a886710ccafb8e2c8867056c0b28cee8813135450c43799d56391c0ac8d2280130024a1d801700120de41d882830b3a04dc00b880100490de600b874b026e167c1bc84091fad0de67558f5502d23dba0aec2cb0911002600b8009026e4562004c13700121c74790400980121b8c0ae80170a7e002409b83611992064c406415d80121b8c5ef864d175609343878009070a1a64045c6a31111002609b815d00121d2438e8a05099500260ae813708660e2429f83ab07620de443a907d1ee20c643bf8c171e76022c004443397be05742198149026e04ec7b8847b18ea2eac12683190efe1c3c09b8c171e761394323907d0e7214f459e8fd70f36226c41f848b2082214443e44338c9a2f7a0aec137002e0574839871d07561674261415d826e21dc1c4853f07560ec40ae8319049a3cec335907d0012305c3bf808b9dfa022a0aec137002e14440b98eab1c8e05640ae8d231ede1f2ca0585051eca37cc4d884331ed5002643a8f3b08120c64004889b167a41b44288c170f3618fc820887d96162c04ae98a5890ef04dc00b887708f631d42ce8b5290ef04dc7c948759ee219ae18c843b08123cec2358b0b2c3219aa439ce0b01fd21be5b08b6f0ad62d5a39ed3af0e7916666fc8da11eaa161c78742a78b323cfc78482a71b2d156e1c8855a90db38447928f6f1e96161c6dc48699cda05646a3483ba2fe386a40ac0d907e254aa406cb1721b92006a0587fba71e4372204cf3b0aca1fc21eec3dd08461fec20447a98f52390a3f8caed280228823e7c7f10f9e33ca3f8c15b02ca337a3f2d25f20860f523e7c15f1c3914b6277852c84cf0a7c133421b9e1a3cc41508d9a842b086c11082151dc51f2e24385768a2b14547c347bf8e1e56523d9cf9f16091ec6297803f256d1ea66e48d691c6e161c718479b939e55244f6473d84921cf4149477f8d9259ca272cf3b0632139421d4137826e005c3ac874ba8161d021f1c3e329311d1e0af8cfe8b6b376474b8ea71d16161c6be426f84de16d44a7473da4c2416c16546e5a0aa1b94248805722d11c160918dd68bb33ac42ec8e4e8dcb564c4fa84908d9b39640af8d308bf729c456185fb149119d62ed91be8cd729645268a4908d6296a329ca21071a29da317cdcf1ba117e65dc8c048bb3056469442a381aa101a133c2a31b05077e13381df02b6059467242679a4e39340ac82668a4b3a544d5444d81021132174c023083210e482a852505d2398a2b3c24b1f11130e00b84ef0e1a502c0d0852b019e14242b392e0826f130c00b81370e1a13bc35f859f281614ac9c792e1034202049f993de8b3f005c2cec4ef2816146e282852a8a27399c73d44d595620d34523443b965e2b0a09bc017026e) (q (ReplayFast.packedGroup 6 0x110e002870f0d7245647fd8740886b0f0452d44239586335c4ef43ef98d226921f0c39514e90e2e1e38c4086bb572c4b043558cbe24da199c14514d50206347808085a74e54acb42998f1a0a1e39c8954822353fc0884267886a1d7a088d44f011a023c178801b00a6044212fc92d073a25ba128d4e10c81090e08190cd1bb10896002813123aa1bba10ec0050e1e2f8c82c409d811e549c02a809c8427088c3b741ff872a29f20c2cd7f13350276a27808d011e0b2c00e809c82f307fc0bc8e29030a35f20ffc1791d7907ee34c86fc83f325bc1cd893e83c70a1ca9341d9878a273a08bd44f05e204549f78116836f0f5c10141918ac207e20a3c3911279006600f80188243021c2214061823a018208fc65d04a1032e2688d36813318941ae40958d7247a200cc0191945020636b881a80cf0edc0a34061842e032a021c565066500262b287c0800b02540ec80430012001403083ed0c26180c34a81b70e6a4c0498a849503f5010e033800900c20fb40408b95279a026403083ed023e064460c800901022e5402193ff000a02546218bc9002604840ec858d0aca2d72090c11f0322048460c4191823e025410e8c1a823f0204004806107da2e549e680092829020600481d9032201841f6869b0b1a02040f181ff171211b408f85650ff605ac602833527fe2c9a0ffc1d90102078c0b38ba4810306440ec80950102119c08f8c150afa059c5cf408180120014301869504e6020439a808f05a607ee009845483c7530c04082728323078c0c88c1883c700240c893d083b3002465e4121800a2da208fc00515da16342c78b310b8a2cca04ac69b138a00260048067800a17a401f803b0d4216342c796b512ea090c48e8919123617146634009801250ec0338009000a182c30986a3199206dc04096d7023e048419b859d16ea0bcc3ac8e890c0a1d32033c7c3036d00260db808100ce025400286a30b1a164c9e081bd03e2488c19b8008812b019c28281b70e522de4002809527824b0a0eac05d2c81019e0db8cc90e52020408f8b85032201841f686030b26019c929805d00aa4fea08fc50503220014a0e8b6918320754644811f02ca4f3a0eac00503221414a0e8b6927ea06da033c6150c060a5403341b7800a1d6c6644191800a4fe2090c0811931047e0028ff703c62da2089c19124910256002858d0b1e178c5a88c711609019e64280610b1a331c5d28a89185d010e2c6859305120cd40fa402fa25a259a008c017037900160028b79005e001400893850c16185402191530dea06f402a804b01a205cc00b93e7059e03ec8b6818b17a5010e00880050d2a010c37d96df22a5010e0028011270a15242c785912cc6164c37b93a316a2047a017c00526020042002c01100c20fb430586130d421a8c34d86030b1e164c2c88067088a025400280430bf203a451e85050a92125401786f50de2249419b8d4b24a6013c02a8027141e139a017c011012a00142828800800b0254008850501324f345f080950022019c2828099147a4e3c06d92dd08ca30e41128b7b04ba4f3401e80610d46163c2c89663005e1bd43788121066e2d04109800517822ecc3e28bb7187e151462a402f8022019c2c785912cc6036c04a850501324b742328225279a00f4017806102262ecc14c8213183606dc1a581b303f506de59088ec82270254008850501324f3401e86031706182c30a858f22c6240c46588ed11ea23142b881fd188902663b9849a812b00440998549012a010c07d811300c2163c2c880110a92598c0338505012a06dc2118043066a0cbc1f686130c06125401686150b1a08945e5812103aa1bc449282931316168404c81d90eda1e744ed41d980c20fb4649859702ce2e2a0eac011012a010c2c7806100ce14141f686130c0612542c68d07130506de2698c0c812b00440ff938f16f60e7c3cc40678022152400881b700c20fb43098603092202542c6858f0a0a019c1a58cbd08ce15945948b2b164e24342e181d880cf00440db8603008614140ea8151222a019a0dbc011036e07fe00885050cd906de03083ed01d214146218c90823f312c57e4095802201841f686030de214148fd8c4311d1019e282861300c20fb43018067092209cc65e40678d3614143eb86ec808714149ef401180222de4008806107da184c35086150b1a180c2c785910d2a010c37f9425263a015c06880d701ba2a840de8c5f0526005c20c832f0a524e841a58243012a2e7c6588c2b151231ea021c01100c20fb4309869b0c061a5408f86fd037a005c0218491138a15dc351858d0b26019a08fd6fb0021019e04087291cfd010ea1a801180c20fb430586150d46180c2c785930b221a5403381ff01d228f400886fd1bde047c61a84470532013c02a8059260e08cc0218293004e40f4478833719764924b7f8848823f1a84a0e8c5f2d1214a41a590130486237a008c1ff147a019c36e806107da182c350858d0b1e164c098942520724e7c1aa88d9036e4e8ca10825f04ce2a7c08f803b116e49249d096ff0e9a0f84294948b002210e426d838b264a37b460481651731047e030842d0d4214ac112811f16ea090a133c25f0b1e07fc81c83550b1a231a12fc1ff147a163c2c993a328420184033939f11b210b4a1281b70dba00b42c6941d19a2097c54f911b02462ff46028b891512) (ReplayFast.packedGroup 6 0x273c52892ad002e15c44e0826d111a263c170c83526be491a16fc63f08da093c2b3423f8f661eba071c87911fe3b3c1e883b3104e2a0452189d301c6264411f8a7905be0b8453784cd04d90b868c991f90b821edc53d42df904e15c4540423f85ba08fc4138a431502197c35787bb14f615c43d240e3904e23fc76783d113a6192c54086230e06290c46a88d111a60ecc32f870d0ada29bc22d863f08da08f4127824b07ee5accad494c7082229e453a8a730802009c2c4856309da1b6c07192070d66223444583071022211c40c82df05c2115c22c851d0eba14e429a876087ef116c41389d30c962a043118a4314f60fdc53c92590d5e5374426907710821d94433934f2bde19c41f6855f098259fa1fbc65f0c7e1c3422d846d0496093c41388d5002e1adc90d83f701da009a2b6c82711fe3b3c1e889d30c962a043118a430ada13345008a7b0fc619c42e09259248e005a3f1c86710ca41dc3b294dd0fc6209453c85c1140d2806266856d13a6192c311865f2d6629e4903888d110a20d486b86710b8249dc539919d14e924e636c81fd268123fe4138a7690f31d6c83948498c6e5432415c0e90cd509b61ce826c904f0f3c767434d943a292c1a68ad28ba320bc44d85d10aa91e3692487408d4f4924353852a876f3cec7f5409b827a026a086c78d1c420edc08640ab80d602aa27ac4f5292e206a3e7c06f13091ebe1798f4e8cd34eb485e927706164762333cdf702ea3ad228dca7710562bc2265c5a51091050692482f0822f38a4729816519d602de92484ca80cf02dc4b281bd0282054403384b10aea0e9431e8367022d132e26982f0822f045c809818305e20f4c15b926286cf13bc924851a80cf05044bc8151037a019c71442518652256a033c965028205444bc8367071202dc35f8aed12422b64128857515d6276457385890d56293c367921f00ce1fa43f38acb2266209c27795f084a32b644cf892112f22aa412887ae86cf3afc72942519242267c5548ad915d61d4c03e8569066620bc3338669100a20d41b34141816e1afc1d0958326b20504924825082830e841b8814084a306f44b282f31d8a2c644c091472356055c07d865f04a10dc61d094eb0c7a480c944914707d102de4b286bf127206f405b84cb21b64d643f8835b06e221e447f87cf0b3a045a47fc63d29d6436c8a383e9251e46aca058d98899724e41d187f106b6436c1b8c2f31d8a3cb205bc9390d7e45fc94190b70fe20d6c5008749037a1c2c4b2837306de0dc44ad81171a421cac924850505e2132c05b8df1057623fc5654a01a3ee40641798ec50bc638bc797493992f205444b281bd0ca624e49248e530e52031a49cc15112ca06f435f870b249203b481282f112721fc469049ffa492060a430c54900011c5e4308716866715a419949fd88a234324fdd16f1e9d27de194846693eb0ecc0d2433f867e293a4edc315002d27262c7954e938f05cc924468f951a3572343c57f1ed117f610b92848beb08fc16e88108a77192c2e589fd2ba5010e0a280431bbe1a1c34790ad0a7617f42fa95dc8fdb0ee436a8ddf215a14ec2fe85f50fda368a4e2c1450aca23ba4d6c9fb076f0f141db8a82867b381c7b0833d1e39262e7f78da2930703cc53648159c1604521f8c81507e2078a4bbc4390b711db68a8876c92eb46dcab4495b89de1afc3094959872a41b249ed01924fa268249bc6c915364eca494cead1d8124960c7928892471d3c9bf491d8e9e48ba48dd4c922724b4a42cc6b909de119a2e9c5890ba6216248cd2fd2649245e3a7874884d709ac26684c9162523ae18588ea8f3b0c9427f879c922b0c9423349118c621c5a486c6d3212e13b483449018c9242c2424c173109112760b5816919fd03061278ce08017030424e800a91ff145c7ae48fd8306476c0bc48f58df60682478c6c7285523b68609681004d23ae0f2833684db192c13648e99f12168246fd44f28520a5246ec6250c66269246cc2dd13a5232e1d18141a9d618f412692a32a520504463c055045e59e2462c13f12b522de2778528915f08f42364849a0260bc23dfd18705920b02002c0050f7d03d600280f486c300141b047e5800a1f92176c00505d92116002914287e300141f84815800a2052245c00509150d0e002834282570014095481b800a41623fdc005115d0a36002828c8fc300146b546ef800a1bba3e2c0051b8d1f0e0028dba8f8300146d5479d800a4e2a157c005055d1dce0028b1681cf0014073476f800a2d523b6c00528a91d7e0028d5e8e7300144fb46fb800a4cf237bc00510891bb60028eb284ef001413b46eb800a553236bc0051a591a9e00292e08d47001492b46a1800a313a34dc00521151a5600291348cdb001490442c1800a0b02335c0052b91074e00281d28c83001464f461d800a1baa30ac005186d09c600282708c27001481744d9800a1362305c0052d35181600296208c07001485d45f9800a527a2f4c0052619172600294be8b8b0014a5b45a1800a2f8a035c00500d5164e00293a4856300141584591800a50fa2c7c00525dd0aee00282ba86470014191458d800a4e9a2a2c00524f503ce00280f289b700145de44d3800a4cea23ec00508f9134600292f687d300141f4449b800a3f8a23bc005229903b600280ec88db001430e4467800a1a9a222c39514fd)))) (q (q (ReplayFast.packedGroup 6 0x1bac2d8857283a32a4c0d141cf85d6038c32f895b039e254c0e884be839f033417594371d8a1c344ad865f05ee1afc27786692caa102c0e78247060613a44a7801706521f1483f8e2f1a021c943758c331129073e175895b0cbe4a3c07181cf032a12ec0e8d495002d073e207870d05d6256c07181cf03a2005c2d8830b01f602a41aa41d18fee1dcc7ef41cf8d7e1c9431a94b10fee0b1c054854b09e9033600b86c705d60334a1b81cf0552197c43882f720e64a3cb2a870d03a2063c37587ab0c6a1c9cad485e31c5e34020e8c1cf0552197c43882eb019a4a3c386801703a20ca42a241d18e6a0acc3038566839f0aa432f887105d6033483980e3286e0bcc94782f72caa0d3c38687290e4a1c8437584ef12b619a400b81cf292a3e7c13485670a161f1425e85e31c2e38bc1ef8895028a0fb20e7c017107e52542b340cd8836197c0e781d1019a12ec23184612d8216c2066c2eb08364cb41e882a92caa0d2c06682f309c63d22066c269019a25fa21cc5791e9107460e7841b265a00040ca81d10fee0d2a0e8c41b265a065405481cf05d647dc1e783d12d82000432f870d0e521c841a58515013e13fc2338307061610420e7c41b055210e406a870d05d65954154841b0872073c6c686350cbe037c34886bd0df606842fc86f72659073e17596550552106c8fb843900aa4cb41e8865f0e1a16ec2dc92e7039e081c25385b703a21c9c4788016887313a4998897688370aa432f841b07a202b421c9101215510e605683d12b8652ec6f0441b8ada0004839834b0872118429a87f72882106ca7b93c48a6b181c175834b00020aa432f870d036a1a442548c6d079e14d439186ed11e914d639a8535195d10e694783cf0cbe1c3421c82a90ada159c43880170d8e1bac2b9443985d60aa42b690730696000432f85670fee1a44386871f0e4e1bec1a580010cbe0aa42b387f710e214e421c94590baf066c159456d85d615b439090728adb15b4231846101c616c600b870d09fe0c1a2b6c2a90696197c43882eb05e60004b2a870d05ee41cc94787290e4a159c2b686eb107e135429b81848adb0bcc3d986eb107d159e0da9316819b3e7c0c282dd019a09a229cc4e9267e035420d92f513a10fb64c88cd714f50aa617595910cbe0bdcb2a82a91a5e4d644ec83a6855314e4175865f055218ec386845b08da30048fe801705ba4a3c1d9864b0c4e197c17b865f05d618ec386845b08da08f41a7857526b20fac24a89d909820fb433b89d510ca29e44c58ada8a734a3c1d982eb2b22197c17b82a90c761c3422d846d18020d3c4c389910aea4d641c49123227e268c3f487e72266243c4c489d923fa2684a9284948a6b1b1c04f42a985d659544d382eb2caa56443d9928f0766197c17b82a90c761c3422d846d047a0d3c3138aff14fe27b440887e9072244fa154c2eb2ab20bacb2a865f0c761c3422d846d0b520d3c154801714fe50dc1d082f32c6627b43d981fd1e010aa61759655069e50dc4f687b305510d3eac8834e8a3b14dc8ce8561105a435c40c88372b164b1a1a7c01705d62954363834f2caa197c3868a57139e291c5268625149e233c525928f05ee151427783b314860bf43348245028a294c7a087e921710d3e00b82eb0c7615d432f870d08b611b46009655096247f41f5849509820fb41fe8a5514ae273c6328a5086830c2c2a242eb8132209c53e8a55160e0c141a789eb076a0bac57a86af0c5207fc38b42eb85d647dc04c834f13d62c1c52a882714fa197c1a086a9160a5acc8fc8aeb248a0fda1a0ca7d14aa27ac1da8305160e1d6cb5991f906810bae1759072868349144d283930e2d0bae04c8a5515fa1b641a782ab104e29f44f583b5048a0c14583875b15d6147456882eb03fe1f4a175c49914aa0bac2008651076a091428b834101220ab43dc8adf214e27121a0d629096e2abc260917915bd0bae36c8651076a091418289390b62213442a8fef0eca1da43ec885f22be0ab483a8341017e0884175878528451476328828b139a04042008938869f4c441e8834e88b3194449c435788b61162183c6c7292e119a170c63f049611b2071c039007e2524b1488d68133038c32f88790e9a50dc1d982e114b227bc122830715f2005c04c851d15c656845808da32bb21fa42e087bd248e556c4d4409985c20c1c57c80e310f250dc4f7824515de197c0008ad506ae2acc04c8ae286af296400b86b7286e27bc481865f180202841ab8ed90dfe2c042e095a12bb1147620a90b4813318944f7864b233a0264417916f1e825acc58043078c4216240718879286e0b844f782450c9629644818aef0cbe1d341d990730e121c3400b8ae31b461fa43f58851108e32ac85694dd08962acc4e28b0115aa17d4ad4841513520c2c16f926a85c3197c3a683b3286e038c18382e10d5e14744e78245173a293228ec6af0c4650dc41383050bfe33dc8f2814513c5116631f846c860f50dc0718a4f13ca0e5461885d685c3188c32f874d076650dc07188270e1a0b8422d8307060a17fc4f384590c6e22ba183c65f0c461d341d99437139e09141ca89c1110a403c1b4814514990b8617089cf0c960c1a170c623060a0b842fb864b08b10b8618286230bfe279c4ee8459002e27042668241111a0b844c3445999ee57544e043f7872a589c4e043078c46) (ReplayFast.packedGroup 6 0x185472893588c2b06f43474483837a380c83c868f037a1afc31d845b0c2a0f6428e81830a1e25942b984830fed1a3e70d85728afb0d6c4068e1b1a4106e60dc8da90afa35e2059c1a90346034405944f389e60c4423340f390c203ca343c01707420d3c2d041f3849a54a4a7588c703e519de417889b2136155a13ac4cd04e919ce22d86148cdb04fc2af886b0ea62a92334c13f0ea5190626486d12cbd17361d280168a9b1d3c033438d822a4daa143c5630a9904360868a5b14c60434143801707ae06f45418af1135a04f40d881511c410a1e00b8970821b298c00b810d12aa252c49f83b9071a0a1c42d410d802e298c1eb912f0c821b5484288971fde173400b83d7037a194c0d88151021917360de921f124229dc2e689288c832844521838d01370c0404d462f871a46b213dc27b266516962d281408c5329dc5788a4f10f6279203fc4e120420924148904500fe23c2310c5e3183e3f222ffc24f08c611b210fc21f2b4517de5f482a88beb12643da405180a23a9a2e9c53f0e5237322dec6110e8641322dcc56509924024b2745b78ac2114426691448b631d3c39845af84d21eba1b8c6c7240648bc1e78370804f1054013449b8afe24ca06ac6110c12035424d412d825a19b22c4c6552cf5160e12285890c5255522bdc4ef0d7208948ac430782464a1200ac015060d0b7e00a82de81830054060456d802a23b22b3c01511d1157600a85ae8aa700544444539802a24ea29ac0151ce9147600a8c2489eb00545d844db802a328225fc015152d129e00a869a83a700540e94461802a1902224c0150ab9108e00a8926883700544954411802a42fa1f6c0152b790fa600a949487bf0054a4b4381802a4f5209cc01502710db600a9200869f00548c8433d802a4a62181c01520090b8600a8f88855b00541f44229802a443210fc0152181078600a90a4839f005486241bb802a412a02fc01500bd06e62bd85791aed05263f084d10fed038e07181e10efd038e3178dd28123087c7a140518d0e3d82027cfa30afe3e7201fc0150a1603ec8c4403d8e1a151201cd437002a00f401c82eb13f2005c01f83cf24062b1455f89df157226642b5874d073a0b7441188bd0c220c5c2e085c32af62af40a4814b0d8900fe01c82eb158a29c44ef8a490c460fdc55d403d80720bac996865907660f3c1e8803d19fa2b1453889df1492073c4cc86230bea1fa201ed32d07a20f3c01c82eb002e1d6c4278abb252e2b1453889df07ee292201cc015002e1c343a78039265a19641d983cf07a200fc066863d074a12b426d803c807f196400b86c70e1a29c44ef8a49060a0914325803f06da1fa40268999096218f42ba8ab90dd62a8c26f851317da1b82026c6270be900f6026934b007a4a62026c01508b64104170803d8822030201dd3c1288217aa01cc03b0e9e00e400b870d009a29c453b8a7f019a0d3c258863d074a013c4e983d1007a568a027c5cb2ba641dc43385750ce629ba026c04d069e2922026c03b0e9e005ca1b804d074a1384028804f01c6170404840e38e9e491c60f8091abb2051457040518962533475c404f8b960c14322824503fa0ed4ae995db22464d0c42a813b02be04043b482ad012206849e094410bd650d4687404d819a108c4cc403f828a2ae201ec24929b217a42318f1280771d3c00b803b09620e942af943713d200e453d87090c96091455f834f076a2ba457f9359155a2b74266862508a2368c2e987e9228a2bca01dc0cd157d00e600b86c7079e0e8418483812bda413200ac01517c2238200ac03b007200fc00a84b711b500ee00a803f00725b1447d8be1002a06ec026803f007a00ec02883f30992013c7dc85530dea1bc4201833d0b7a2332027c015007e00e401d84c906061a3a025cb1b1d8100560dd88ad002a013402581c32a250056026804b007e00e40278051045206e427388d708b60f7c00b962f01c652a400a837305f20fb43ab841b088b13fc2d0441b8376012c01e8039007620048148331197e21b21f6c04b009e235c0288229009a00541b9935887bf451c11441b98452013402581b8845308a41ef41bb87da013402581ba87db05cc01d8039228e0bc21efc03900760f7c1f643f3869625921f6c2f111590f7e01d8039034109d6323827486cb0fcc2c043559fa65abc7de4303962a3ee217bc24905220a5c15c83f0858f1bcc8cb42a98c925852116c6d9100503ce3a79264814b3a9c6f881751c89009e93b8449217a08b432d956109de535c096805f004e12dca7b80a526d9009e27794d7025a49dc2a4865b2ac2112485e822d00be13748899275267e255c361846108c6119c0798307004e0c3c9d6425185e60f9c7a74247888a2c2a0ead207072a29e2066c24705d604142ba81d507120d3c0669655160a1b3c32f845b0e1a18ec2368c0123fa0e9c24a83fd04a20d2c53e8ad115be2bd4619830509da27143558eec848f075417583a1002d0756082935905d5041608280cd26e229f2082d591020a033455780cd069e27ac45089a4839f0c1489f963706c90416066865f039e4c44082887121ca26920e7c2d7039e0f440568d5503aa570a0e7c1cf05d6038c0669655160a197c0828ec504d21584568919d0a6e147441690d701524a4c40c8837258e160c2c084010356130425a860708c2197c17b870d0d7e)) (q (ReplayFast.packedGroup 6 0x20ec0da81ab004a11940da81ab0842012c00b903d271e016c029896509d2334a210c04b107606d40d8804b002e47344cf8a2115ce01f40ed8ad90ad204fc684969519d106d6210807d036a012c41d8d02884310842b7899e88433b6c0dac04b0021019e026806680971b1c360870b036a012c27984208097115402586c1037a4fa45bb8eda88ab2bac025c04b2c160e8422a84f7069656c41eb44f7836a1b1c38584f38a9215ec37c4455836a012cb0583a10d821c2c22a83d709e6064c3a0842089e70ca426c8cb288ab06d4b0586c70a7e0cbc37e41b58096582c1d086c1036a0f5c22a84f30a1a0d2a279cc291966004c5bb8fd688ab064c2108fd708aa004c86e44218696138c7eb41b58d8e315a025c6c70e5a181cb05838907421b0425884f308420b5c2f282f322021aec828887d004a04ec025881f0fe6141c6698aeb149e06d42ad84c7137106d645a90df1241012e25884210bca4144b0586c10d76009409d84f307120e840258a5d166a2ce42638a86809712c436384210bca4144b0586c1220213cc1d0870b09ee334c0da804b1306311c4d6894c884313ccb0583a10d8212c47a7842109123b147d3856f24f11086363872d0c121804b0583a10d8212c404e82d1084206f49e0944102261374298c12f20551086012877d0bc106d636081b5196610844b941b5836a06f2286ccb318a625ca27bc1b512e6582c36086c70e5a13cc25883a12202137c763848909c63e9a0dac4b10d8e1cb436084f32c160e849e0965d036a138c7d38fc709123b1c28944f38d8e48a439641819172060226ec18d0379135e78a8f3d054236920c2c18515a1131e1dc885a88c3171c23040ab8bf202aa16fc69d05bd07e600b81f8889b1c3c226448b89f6122a215c4fb0ff50c9e193842a88371a7420d404d809a0d2a25cc70f09e512b61478dec819718ec2a94037806e032a13ec77304f9126634c879e83a718640e94461a83e1b92218d3c71dc910be0f0846088571a7c39c44258e1e1bea20dc6970d410f0e2a7855100bd0ef68ac93a0874f42bc7d4433986721c121b4cf6f0f963f4208ac10f022a13dc078861285830f7c2a240d5895e0b0406a859286a323144bd8a94866704bc3b142db89de184a005c42500150b660f09578856b0cc48eb41cb8a72106c6f485e9277106ee22384dd00bd025e15a85750c6e1b0c1fe939323260b6422384dd090e17ac02f80fd025e24d40dd870f075e1eac04b8c0717ca05645cb41bb9fea464c22386370d860ff49c984dd00be03f41138595039604bc09381bb09fe15d422d82ed0b261f0c331949d07620b6a17acf231b6a38347a385871ed10b6e5d582f51e6d0b6615a850509fe15d431b86c307fa4e4c8c98ff52b260b64653833506620cac16d894f06661c343e186fc86670ff415a85051fea18dc36193932b260b6465391930aea0cd419582db129e1d5c19886fc85eb354c2cc42dba7e6116cb7c91fd28f6512c17a85df070a52bc25c865f0ea23d3c01d8cfd1f0a3b1216cc05301fa33c404442b58c6e1b0c1fe93932326116c24a90f101b6022422396f9003a17ac07e9576835f502c28683290b1a4e820b3c96512c6158c4b740b1830231744b29249037a02c40b341ad885e08620b3c17b09a634d2058c1bd2492060436e89651bf6059c2828ebd005206bc0d681651eee05ec7d1939f1eb202c416c8221042e3cf478a82b5295502c621884271f3a02c47cb42d980660b641a8416785b6059c7d242db837a3af20c0c18112c90b660818542859f49246288202830349240c1932301a20602152caf1048b0f1452740a5809a091403380a52b5905be277852b0a62151c20c40a5809a091427789650e1a05bc2d081bd06b61fc4052837b24921364295416f809a05ba052d249014905be8d9816e848b01343c6416f95d605bc4f290db14ed05be0b783950c461c440268965197e1cec527416f93ca013457781478a9a466a026caeb286e279400b804d14ee13bc2d0404d848a192c00b8147009a0e444cf922f0962247401c855f15da12642ba8a4f0a262aa456c83b50fea11446d18ae7228a1fa2026c0170e1a3bec3f485450f7a50dc52783b5009a1d3c48e91f71e0a267a026ca4f076a0c2c186870d15da448c5748659009a56344cf824f0c7a0e94256806b052d051e5778623072a051c8358891197e1c6a0a3c3951df504169b48910813f05142b488dd08a204141c88987013e0f9ca6f83bd0d1619fc342868d2a85027e0828391134a261c3258363013e1b1c67e838908a20514167893d13423b1426685b7001220bc709964d0071041623283a7066605bc3258647028e192432289f1030a277c4f484ef020a4db20b7c3a70666090403e845111ba15a4232814511f223dc4f5865505b20b6c32b82a507ce2b041b4816f020a1fa49f4896b100a06b4239842b09ad0e9e2b48451028a131c46e89a50786261a167c2450c9611440a287092b6a1fa442f898e859b162461095c4814f45fc2ba83fd165a1d62010d193046615d41fe863503de089c0e583a7003a008407f80530bca022463c8495059a0b3c1e580a68d671c343639203251217e437b44038b420f5a040c78b0206100c04046ab864a1bfa34dc65f0c051a461d0951e87eb0fd4060468f8e0e114c48046158eae0942241c687037a380c83c870b0906) (q (ReplayFast.packedGroup 6 0x53a26dc7430eb1113622b81a70342005ca8f87f708de113494580170d8e126e27f821c8907144c59f446f8abe11bc0cc813b079e0ecc00b951f0eb2120c3a084728907005ca8f82f308ae4d64a7f8f371d2e059468b446f833204ec1e783b3002e547c363922f2c16460c2af82f308de1d047a7847384d20f9c4df818488df0bcc1288f4f047e1b24134888724f1115e0de8457031e1a1a22bc1bd002e4134214c36d0b4110362b281450f0e39da1b3d1dd04c90d96b278be911250d760d88e28863715fc0ad8e64860f14543a38e28853f16d42bf8b3e84db3934a7f8d2684cf051454240c5844600a4062826717d507c680c861703e1097e72e90c71eed06ee22a81bb21b102ae33180aa82d705ac72d8d3302be3dd20b5c16b1a4a058c671416b82d62f5212bc9f12ce227aa0fcc70f10b106fe73e8d8b053e36520dac61b04b2095c26d4167846a378a08dc9b1069503ce1d68f9281e318f494f83a3171e07ca073c13f022d02fe5168ae515e2008409f81b1037a0e2405f80e7156a103458783a302a238a2073caf1004228b41c4813f036215948bf80e7111e1e4c0b640e7961e1c4c57840bf871226ac1d880a722fe2ad2053c6690f2206fa01bc4ff044900864b580210a66258c45480bf12ca039c4b0800109da25c432390970da6243444c88971032429c28f919d12ba15d48bf80a70eb21bc44b385650aaa01041b28fd508ae046c2e185d5006d039e01080bf12ca14cc4b18549002625b49ac895d0c4a11442b084cd2cce16044b8883d100a097c0de847300f6316205fc96f12c615ac05f895f004206d44428fe101ce21842a4835d12e1039e4b7896d0eb6113c8398970817f00842998965017e25842a4896d01ce25bc0b3918e81cf008405f8961002615244b284c912c61924299935912ba18942b08cb90b0219ec2db883c817f25944b180210a2200044b885652cb10086073802112de258c45588a912ca059c0da888d110a223c407883521ae3f843b380bf12be03c40798970817f188c2298649114e132415495970942127c2c08585044602fc2148306836b059c4b7862303f21c6a078c65f0042059c4b2896f12c6435c40b80f112c24674477895d037a0a6486d8603126224b41798e1311e609b47a385c10982126a078c0e712da197c3a2870d004213bc42c828b116e4d94078894b12ea10044b485c10c8a55b2073c1bd00421b743ad8965036a2214073888d106a25bc31189b123ee13044b485cb2c4506d64b786a90c46258c2b5871481cf25c47f095d080430084073857512ba0d9c4b2896312c213b48ce909d106642b4496906b113a572c4b88923122e24744aa8299076618bc49f40e78042039c4b189650aca06d44ae917f26b21d3c4b882ed12c21dacb2c829912be492424142ed8e160ee43a541b592c600844b285650d7e189422881b5099a1d3c4b886470ba23254402896123be11ba010c0e700420a64176895d0aea258c4b281bd0aca0c6a176c0210532039c4b1856905da06f418dce271b962592176c96d0636258a010c96d01ce258c010895d05da0c6e4b288cf06ce2582176c6bf1d26380c0de857c804325b435f870b0aea4d647498e03071224b449f894b101a189c35686cf17a2259c1768ff52326257c01085c10c92384c9aa425f82a21afc38584ef12b6163c3b7837b04be1d3c91340f3a196252a073c13b12c603a4079896d01ce4d644ae84510ad2097c4b886471acd097e4b1935912ba15a4228862512da53840a890a30276436c498894b12ca1334365853b125a25a431e86a281cf03cc4b687d729c205444b1870707120ddc9cf83a1074624fc81e892d0d5a01642f281ef01ce25c44ad89611296203427682ff06361f243ba8c23189a09845c840e781e61afc12f896109de039a12fc7370a2215ba079c0f30e1621644b080e925b6054409d86bf12c6119c27f825f26b20dfc2d8895d076625c42b489be84bf054435f870b08ce13fc749892d0b9253841c4939f074255d449f87ef129617044b382ff0c5903ce0a8896306ee46149ac894b01e625744b886d512ca054c87341f9a40e254412f81f918d2259a2b7c96d12c225943ac91808ab7198c055856c8aa739940b08d3e87ff4d641ff45519756150c326450d8c02333a045c24d0a1a4a241c286990e1e022a286c50d0a86063c3eb450d8a861434950454fa0be2c745824543849a1134656802f0eae2cf229cc5131f951276a8f92e6805f4c4c3a2844d005e1d6a20dc8b1093a2612017c28f005e166c15a402fa6261d341e781bd26c64c4c226824d195a0a3c0eb90db25ce1d341e787450a720e142a185bb0e1e1f0c2df841b0aee1b9c2c785c1005e09cc0a7806f116100be332802f12dd150e989874d079e06f49898745049a0a3c9b1844d195a1d3429c8385079e436c2a186f11a0e4f1c9729111238215dc3fb896504e622c22a1c70f0d72119c27d86fe8a730c4418492eb00b203fa027c04f1d79143637180e928fa01a4901815489ef00cc6ad4455a3260ff431b90d9092a111c99041b9837235ea1dcc32910b1089e1138454860b0ee418286d5123513ce36984ed23ea221438d85ef0be2474a177d1f9012d009e20a80270a5d0bb622d91931fea0bbc176865b012d13a617989fa88ab16fca7185ba88430abc17941b5836a18f4b5241b58096) (ReplayFast.packedGroup 6 0x1364132422b883621d20fbc2f30f6607d63ac8f4e83b70efc50940bf8d8e1cd431d84de814f29c44ef83b51491026ead6875480fb1d3c1154049809201f40538aed062a005c01081bd08dd01f635a8315002e00840de809b036201f405f85a51dae1274a7084e31d2624d417d81f51d0102fe0d88017037a489203ec07d0e52157c0538315002e008404d81b1037a3ad41cb80bf03b6267456f810d0c8e2a9c2669685254d076e18a80a700fa026c00b8021036206f43948eb5072e02fc2ba8111804206c40de849d02220084557885d0cd1044609f835d03621c2c3fc876b148e2a941e2885906f63af205fc01700422b9458489ab0ff2043455a409b814e2bac5788647062a005c56c809b159600845279017112e429c3348aa905da4d6204dc315002e008456c813f014e2bac04d8af10c8e27f46868d6129aa2aa42f884530abe210c431863b021a4d6455d899f06920f6c574880915cd026e5788315002e0084329809b14ed01f603e81db239a157c18a8017037a00840538151053248b418a801715b245fc152407d862a09140ed80bf002e008456c813f26fe267c8e6855f0c6a06f48bf844315520444336845100fa18cc675882f29c220149269576817f406418a8017014e02fa0edc315002e008405383b716122bac0ed937f24fe29f40218ade83b70c5400b81bd076e2bac9f48af5004226940ed8e81270207dc261805914aa0e345684245862a09121dbc315002e0084053917f048a2bc4554864715b219a4856889d202e293a122c017037a089e8e88020814f089c18a80a7002e1d3cad84227814e012418a8aed002e0a6401081bd02a20d72053c9db004201241138b0515d62b7c3a78923134a0e5c053917f155d089e4ed802100921c2c1138aed014a2b2c56c854d0d6a248c85b813f0eda245c4cf8ec505e6293c1cb81031bce48746e1422793b606f40108049044e09141db81b10aca1fe476b857515610ede3a790b71246089c1db965524650ede491874f216e1eba122cab92caa2b82113c9db037a0084024822715c206c43a78923216e0bccb668e96844f276c22984c900120082024c315002e01220d7cff52aa2089a0b8c4ef12b61c2c2ba93590a7e22dc29581af0f8d012626886dd0eb210248bf8245071225941db813f00920e8c554899f0ad2114403e855910661e540b8404988120edc18a917f09a201242af82a592ca2aa45788a77054a114434443b7837a1b7418a8435076d09162048ad90dba102426886bf2b4e157c9ac8965027e2aa457884510d92091490644d18dba102403344b58a6e0612204c021096a06c40de83151dae06c40de86dd081206c40de835b09063a9c3fc8c16881315d41ad84091d4d12d60d881bd0dba0c542b28482893b054414c8e2888df1d648e8446388c629d4237899d002e0e8c22b843509070d6c79d8ea688df2b6c0ed8ae11e76293436789cb15bd118e1b1835b1e76005c21a81bd02a20a6470e444d802e0082209d5f923da0814209443b8532397221ac02103622b621b8c3712c89103e2b5813f234a23ba205c66124ba228a079ccfd01e505f60be8ede87d306847ff85c486d71c6438d86810d0617cc459836a87c717b42f143df8d8e183425d83e908ce118c0e743438d8e044c890860d0686042e25b840f0d8e149c085858d031600541c083e907c5028e2bb91bb086a0f7c6f286010c0e52c425a80a90146102c20780150a4615721efd1bb08762dcc392874110b203ec08583090616156c1ea8489009e0f7c0e1443ba0e61d3c17544358d8e15242bb87290dfa0c86190885887bf034406b94f7081e1d0442c8bb507d20f7c1f1c4bb0c2245521e3c1851e9d08ae02587fe836f0544269929b036d086e18594ed03ca0cdc11588f0826f04dc10d43a9830600820dfc1bf09ad0e0e01c8ac086373cf46ca817f1d2d0aaea7084a6854313446d8429f85562952148c6110c02239c14a42118d8e27da0ecc6c70642119a0cdc427085a3ee41f18fac832f36bc1508f1e8123024474b415d816e005c30887f713621ca43a7815d032e0c24826819b070905764d8874f016e005c3fb870b04224e8427f850b139a15142d087c506160c94ab481d92b0e4abc2d9843d033244dc0ae804e842326c405b801702e61fdc394870b034e06843ce82110612547c2378337093a07ac226906f0bb201441488f471b6a3c8c2c38e0c84231c2c3fb89b1016e069c3a7860f0e4a084414f82af07a908463078210853f02dc0d389b10e9e0a7c16283d4853f1c2c3fb89b1016e005c3ce8a0d136205cc3fb87290bb24d642414291941a0a7a0cbc1d901d202dc0cd819703a107663fb89b10e520c1c0ec9359289d07663fb89b1016e005c390870b034a06841ea82b90cba0764095832510b107663fb89b10e5202dc00b83070c221c84392870b274213bc37f93590a161f14ac3829125ca023a05bc0b703b240ec02741d98e161fdc4d88729016e054418384d3076605e401040b787061fdc4d887290e1600840d881d9009e0c6c05b830683b326c401087f70e520ea40ec86631d9a4d6428943a9878e10d20ecc1d913e10e0e30887f713621ca432f874f0e8616f486d835b070601448d5880d087658c43cd431b8fee26c4390870b13621d0c3fb83a909fe119a183c51509aa0c6c183455587ae445c074851f8bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c118885727ae0a5408d821f01ee1bbca2e83fd1a39087e095824f032e07441d28359088204341e587ab043e139a14ac1d1021a04ac12783cb0f56063c00c834b032e01b438587290c3a1fdc10f8e0a83a304ac12783cb021a01b435a863d0e161bac4e481d0849f04ac0cb810d00da1ad431e870b02a24874941861d029e147c03481d18572498a095c197021a04ac0a89203207104ae2e68197021a01b435a80190c7a1c2c6f2861d03b6553c931970b025607420edd203002d065e00c93a103b6005c0ed8197049e043434880e903a1076e12781db032e043400c8151240648dc17d8ea71bb23af419d82a4849f18f40ed810d016e1c2c127815106f6155408681db049e0ae43eb9312849f01b40ed870b021a1ad41e5824f05722724989424f821a0f2c31e81eb8e1620aa0edc3a3074a04f20e9c01702a1068e1d183a5021a1c2c24c4197832e0e940084197821a06f40c784c509ba4f04124943b0ef10436086943b0c7a04340de8017074a065ca1a9262832f043409781c301a218f40de8017074a4c0ca1a8295049e48c49898b79032e02dc00c84bb07aa4e840594197821a06f41d18ea90796065a086c04902190646076831308cd043605b81a3002e0bec08683a303a6076c75e410d816e00640d1801705f638a43858eb502be33fc269814112ca25144a18947032204344a041d3802e02dc9f041a383464a241d284b1016e006431e870b07aa0f5c9d0824905ee3ffc0d0829503d60b2423e88de8347006407ad3a101e3068c1d440b780da1d3c8cd806d0e9e2474491801707a61d22036c01900da0d2c1f981bd01e2132c05b806d00ce18f4b0e40f1803201b41a580670c7a24240a840b787461ca4848406d816e12c428280b701f601b407a81d301e20064125d3a103a101b607a81d301e201b405b83a5003218f438594412782092c09780fb20a2070c98980d10cd61e8a125d44f28b610fc1c040f5816e12c427f81d301e201b405b824b055a48bc1d284b1003218f438587c527420bdc1ea874301ea0684a2783071232352a156c0b7074a1c2ca1a812f20a2352a125c0b70d8e1c2c23341d386e202da078c0b706e2054405b8299004206f41d2870b022d02de00b81d3016e005c17d81bd00da03c42828ed2816f005c17d81bd016e0d6c00b84831d4e04fc40640b780da005c09e88cb01e21c842af8533049602dc15683b300320bec0de863d06b6433424184db0fca3a9c6ec844b069a0c6428c920c855b0bec0de82ed1d7902de1d194eb119606f431e82ad0e9a197c26f80b684970bec0de8e28827b005c0e9406d80da4d641d283a3002e06f417d8151027a4d641d183a5002e054417d81bd12f238a209ec0170496118c50a8945027a38a2125c5650aea3b5a0e9c2fb037a12720e2c65f06ad01b635e801926b215d47fa83fd0512079c22483c90a1d006600c801700d9065e981808a80db01b400c86990d4a1c2c353406d92b601b2054d4e1029e03bc3d8407f879e4842027c70b009d01b600c80170e16216400c82fb037a1d6476f404f8d6a119a00cc70b0032013c42c9644809f256c00cc019037a0c34185830902a2013c036807f2aca03f447e802080ff006418483a5096218f438583d306560bda036d28f043e0f4a027c01906121a942018b2502a210ea00cc1c50c7a01b438580a908da092c12782e10d8e48bc02787590c260c3425881d3003250bc2b6401980da02a492f863d0e1611b4125824f05c248bc02787590d8e184c0e281d3074a0c34ac6807f058212c4a0f8dd5074a12c4363863d0a160064a669359232a38bc7a68513032e3ae20e9c3a50e16352a0e2c63d00da1c2c054846d049e497c363922f009e1d640e286eb009a0e9425883f1260614149ac81d309be0c1a054c0a900da013c91783a50eb2197c2d5874305624c4ca52941f03d606a40d2812928820e02158c65f26060694a0f80d3081502a60e283a50d8e1c2c4e480a911450716027837080db186c1d2863d0e1601b431e86c70e160e941a0861b0561013e1d286c70c7a1c2c1a0805d009e186c0e282b185820b8422e8467065628da0e2c61b074a18f4385806d80da0a5c054c4ef0f890176944814b0acd013e917804f0de60172027c04f245e1d3c054925f15b229dc0a28628815302a438584b109fe1f12054c70b09620e9405486c70c7a228ca5289c9286a41bc17b82b1034902a636381eb294a08dc591405d8d8e1c2c2a486ab10b1013e91783a5096218f438581c52b46013c37986f1220a42f4a768303015217fca66843100ba0efa027c1c52b460e94363927709c253b4934922f0e9e0714ad183d5091218f438586f5060617fc02784ab1399013e91786f5074a12c438580a3009e0214b8582de8647496453e42dfa6260a3c16f832283bb15d426f41c5876a48bc3a786dd074a12c436385110c7a097438583b709be5824277854910b20f1424483d51f320c9437f91d91e221f147ab8217024a0c54779850b038a07747ca87a7085a2f9a1e2c70b10b2497c8938325096215241d286c7299a1bfc1df843d13990efe89b85e703d652921dbc57509610ed625885750a250e5e1c687291e6d0e3621c8f4683030f5c0c043498e9e499a0edc1db0eed0bb601082ed06310bee0248d0a83b7076c0248a2c85db0f14152c0491421091638583a10612) (ReplayFast.packedGroup 6 0x141c36b850526b2561c04794c31b1a2d8c6b1883102c62dc2086c74f00ce00346e68b850121038e3a785d300cd01ee03d80db801a027653e8391134901ee02c8f4f18662b7c5758e330aca1ca471b405980b229f45758adf001a26941c881a280b3016403d8299028e036c071814514ee50dc5418647013a0ecc39f81530219027600685750139038e006805900f6051c14c93f314ea038c0068e57027a267206dc07b028e0a6402c80db039a29d206dc0490096003402c93f300f60a640a3819f0e9e043c363870b028a2644541862702e21f04a6180db0cc61974990840714e229ec1fd92350c8105c603d8299021e003402c93f3028e067c0a2899105ca0b8c46988d10aca0a6c76b86dd02b606cc0b8878117de367408881b882e3012418a87dd0ee20d4c2678f5f065e3dfa0a3c00d04d20514064c8d9132101ee0a381ef00f6043c2b28e6e80f707bc02c8147001a4fcc03d855f170a39dc087872902e20814a1b829b0e5205cc06489f500850326064800d135624144838202840b157c3948171021e00344c88627286e2a0c3238677040a2014337963d0219081600689910c4e191c403867714de20d4b12957314e105c608780c902e600340b8898713a62304461820385c60e441014171821e003416e899102e20b344d541ef80b2051c0b9800d27e609a44ce88e511c62b6453a8e5705360b8c17281cd170a080c3948e2d1ade07bc73442039c3e39346b281ef8366132426792ba839b003472b899d27e60124025819f0e9e04f20cfc0490096038c3ac4147801a067c0a38e57086a38b470f87290b4a00820a3c021001a07344cf8ec50722051c28d41cd801a06c42b287f91c5a389c3948e1f072215d44cb419f804229dc53a89210aca1fe4713810d8aea29ba071c3d1034901660cf810d00b200340e68c3301c626920e6c1cd028a39da0e6c433071200342d7899d286e04f609e8ae4813f0034134809f24f1067e0868433001a264408680e3033e05646a7419f80920cd474141118e161dca086c059001a043c0888991133a05c408689aa82e300344ce8565134a1d3c06689a713320d9425186492c9e26844cd882f0b6e05c44cb411180b2043c088819f14fa0b74a1b89d2833f0e440d1800d286e09a2088c00d022229d45728adf1cae04f68f78a4c822304f41c88110827b043c02486c70e162a0c53e86470c4e0b744e98a432196226c0a9883514de18ec09e80ed033e1704338962509820fac538419f8cba16ec10281e108da0afc12a82bd0826067a09eca8314fa290c865815314de226c41a88510daa29ec09e86470ce219042d684c114e21004aae413d8b82464c19141118346043e006804d133e29dc5758ad915e20e440a284c7149d01660068059124210d401081b1133e0e44087854d0a35043e0068059004206c44cf829901c70124219833505cd016614c804919b601640718261066a3862071c059053238b43948e27001a038c2b2899c81c700344cf4059801a0a6466d8e1f04c6267c010829906b9012602c8049002e06f410f80e30e5215ca071c049002e06f402c82fb1f61016600b94e1009206f417d800d207a01642f281ef1d2e33fc74082610221012600b87d7009200349f98017037a0d64044801b236e038a024c21f00921d6435a80170e16043c03580530c0a00349f981bd01c70bc4010406b801a1c2c04780890c7601aa024c0e3027a003486d80490485043e071821f001a4fcc00b81bd05f6043c3a786610e8605e440688751d1d043e071821f001a4fcc08781cd058a080c39488768407005c0de82fb0b4a49242da41cd802e0f62024c0492bd1043e071813d001a4fcc00b81bd05f6543c08781cd040e492416785b4839b00342a0410f8c2204f400b950f01c600349f985410ef1038e00693f3002e06f417d870b05e6179403694b32a4e4e7406c8d730b4618ec00d845f00d608d411b810f0842197483f820301c629540e68edc8487005c0de82fb1d2d087e00b81bd05f63b7a0e8c5051361068e0a2840d1ca5010636484ed0a6e01020cbc56506e904e63858321098504ae1d08456822300340248988821b1fb44c740f789be1fda06ac00d0eb2094205bc2f3078d01b600694ba803303543df400d801a00640108017061201b435a870b08ce00640108017001a04340a583a30c7a4d64b0481ce803304ac00683a308ae01b435a8e930abe03dc086813b016e00640b981b10222090c09c8a5513e235844f14111816e0064095806d001a0e8c5648ad726b2044209cc01902e604ac0d8800d0746115c0868243149a04ac0d8806d0d6a0034749855f0746043409d80b711de42b486b889d106e49b42c29359156a1334584412b80da1ad40068e930abe03dc086813b016e00641f98af113ca2b641c58aca801b02dc07b8019021a0034539813b13c22b5c43d8a4a801b02dc07b810d0276003409589e315ca21ec526412b94ea003609e84b10abe043409d84ed01ee02dc244800d14b6043409d813d0962157c276800d11de42b444e80f7016e095c419906b021a04ec05b885f150503de086806d0d6a1c2c095824f07962724095824f032e07441d28359088204340c783cb049201b400c863d0e1604e407b8293055e207414a87ff023611e499240f78256093c0e881a3074a04341e587ab031e065c03686b50032)) (q (ReplayFast.packedGroup 6 0xe02b8041026a01649e0800d2cba51040de8049032a000c1ea86631b82047c1ef400380ae4f04a20812f070206f40c78059009200a428980031cca34fc197815f1f0100a602b8041026a012403b83d505364f04a20812f070206f40ca818f03260d2c02c8173001a5974385857522fe4d6408883290f8600a41c6807b0af239ac0b08d4480f73f3c6db8e0f1a9203147ea40298aa63f0a001c057008204d41ea829b025e070c05c93c128820e040de8193000606540c7834b00b205cc006965d09c6144c7a18e071b5a34fc7b082011f8600a408e82210f0214142858b3f0ee23efc0cd8fae80ef015c9e09441025e0e040de834b00b213fc280848f09c6144c7e1406d80b201b47ce851300b2015c9e09441009204bc07d83810aea032c7ad406d80ae010409a81bd069601649e0800d2cba510402483432b863cf4134856508e604ec298406b81ae01aa020c05728824c2c9e0800d2cba06f403b87590082036c582807b00ae06f41a593c1001a5974036839704d2065c0c2406d80ae06f41a5805927820034b2e8fbf096a3d0a020c04100ee1d6402b81bd069601649e0800d2cba00e42648f4300fa01b42b2826880fb015c9e0800d2cba06f403dc66107a24cb4af093c480ef015ca20930b00b24f04006965d00ee47dc01d958f0a9d01de02080591f965944289404180ae06f41a5805927820034b2e94410356012438580cd03ea0104056866321be52c46e0861b023e03ec19e404180921d64025855f001a07dc06a85af0082061202ccb7900af003402b815100b201dc03e80cd03ba015c02c807702a2013403e874f03a101de024808d009601ec02c86dd00ae008c0a8813b062a0034074879902aa01d4037808f03d6187c31a863b0e4e028c27180770982050c88089130176027c168850d03324124b53874109ee341481b82651a021bd47b68ed71f66088c0d6409f89c6003493c826908a2156441788052c7a027cb63407780ae023c05180e902aa01bc03b84ba81470124046804b00ae023c0f587270c761e6405f8513082d023e02b80e902aa01dc3cc8049011a01ec36386010e6a044404787f700921b1c300873506521c2c26f85c90929023e024808d00b21b1c30087350222190c03d80570276003433182f3011e37341f38269030a1594ae7408f80921b1c30087350652013a046c07b00b2015c011815100921b1c3858505011a023c392879d03d61bfc27f9359015614a42d9843d0832521c05140ab8156015c074824b02a102ae046935900b2023c02b872503d603a40aa850500f61c2c1ea815d0156137a047c50500b213fc02486c70e161be411286fc811b015c282805900921b1c394939f0df901ee02b810f02a1016603d87590092012c2828059009201ec3ac804b0e56015c363800d22fe30a44d884df273e0cd40f5850b0b4e198c32d85e320be07da03dc05900ae05440068067019a01ec394808d038e26c2046c50500f7016402b80490d8e1c2c025872700f608ec0f5407b80b2015c03387990fee054400680cd09be012402587270e160ca40f585c918f101669ac805880db003413487b3030a128c919405980ae054402c80670f3201b406d807a8113137c00684e30a2609a493c818504da20a46b6407b801a033426f85150a26141420b406d80ae05440068059019a137c03687990072144c7668d3f02ca17d2036c05702a2003402c80cd00ce0124363804b2306137c0e8405980ae1e6401187ab02a2012436387592b4e3e4c28280fb02aa01bc02c806d03ea01ec80c8049001a204c1c8826306625a742028a7e80f70034939406d809203f4363872f0c12181c300901923060034179806d264a53146b982d5033216ec86f816f0235016602487590d8e3e4c397861f2306016416b80db001a49cc1058319072229dc13a8a6e80b3015c3d5875900aa07c43cc800d102649ca02bc00d00b20bcc03d80570112198404680d900d5023603d82b30aea01ec02c806d00ae0acc2828089011a019a044c0490d8e1d64397918303c610ca02bc05900f60224047850500ad023e00682b30e6618eca93405780b201ec0448057001a01b49ac9527011b4c94183408980921b1c385874f00fa13fc28289152cd1015e0248089009e152402b832503f5022603d870b06960fcc4bc811680af015c392855f00f6003402c82f300921b1c38584ef009e15243e283252ad24d642858e090302169ca8b952725ca077c211851280af01ec02482b300ae012a03dc05900921c2c03d8089011a0ee41a584cb07e5023602c807b01120034179872923361ca4024818102720d2a044c06d00921b1c006806715da1d648bf804b2a4e1414395850b066a0cbc43485a706f21b7ca6284e480f7016403d800d05e61984024870b0112012c393860b0ae5022600682f30e52466a03dc04900b2003403d8759009614144d88575220101ee024832f0e1601ec39485050e02072c4d8407b801a012403682f30e16012c39381110fee4edc070857301560222027c4ef009d016602c8f4f011e1ca40888dcd00b23d3c047807b03ea1ca40068cdd27e6012438583b9069605041f9405780921b1c0068733276a180431d806b011a015c00f83ff06ce1b74006870b0c560d2c1f9812d036d023e02c8e3880f701647a7807b00921b1c006870b0e9e019c071883f021a) (q (ReplayFast.packedGroup 6 0x152404141b384620ad20d7c0751f9506b62b881a9872a0c120d1c6a90ad6575a027d28f0e9a1ae43eb81a3261e013c63c41a38fae068c0a8404fa51e382c38686b90b1e1404027419f82e605440358c5d033e4a3c06d874d0d72163c0a780690347142c27f84971c1608720cfc07502e62eb40be806f219d015e02b80ba833720cc448828680af168402b416baa5e022a02ec16b00b9066623b8496832f158c853876526f244620c4d06306d505de0bb8ed682871b0c1fe86390892143a007c175028600844f6819714ae0f040c4800f03324e0c44b8765184e55c45144199961a0626007819702ea0934387814305ae06243639289073e31a42d0813b0b1e2bdc275814f0d5e2b840348d75195a2ac20c4ca5713da050c5148c27110a1e5c44587d507360bfc0108aed0362062456981990a7e13bcb58419981963e4a0cbc9ed0286003c0cb8a7e83130f04081818921f1065e3118021032e2bb20a1c9ed001e050c0ba81710c4629fc52b83f715d9050e00b8175028631a490183b314ae0c640078ae1148a2bda0a1ca7f02862c3433e800e832f242c1dd416396a6058c0b48e2c830b102c989418185e20dcc20d4175819608fa0b8c3cf03b505760ae91ab070d05be2e586232ba614ec0fe885117fe21fc2bc85ce816f032c05b416b8e1e0d0206fc6a92bde577caeb408183fa194404040dd81ba4c7a06bc9252405020e9e285050a0e035c06f84690106141c9e280d701be1414247807500022aba041c505278a035c06f8507091e142406e848b0fe6020c0858cc4810709f43b986d71f26204c4c983950105058606a87ae82bb094c90241558176019c28a409b8cce394a001c0030135054e0018bde829b000c2a84147800611ea0a2c0030c29026600180988287000c123413d800621ba09cc003051504d6001864c825b000c63a412b800632fa08fc0031985046e0018cf6822f000c51f411380062db2088c0030ef5043e0019296821b000c4a8410b800609ca083c003227503ce00192b281c7000cb4640db800656b206cc00313790356001916e819b000c89e40cb80061d6a062c0030ea102fe0018af88177000c1d640ad800626a2055c00314b1029e00189ee8147000c5a4409f80062a02047c003158902360018b068113000c1d74083800626ba03eccff19b205d4675407b80060eaa03bc7cf029901d60018756804f009c4b2400b8a2e002a036c17313fd01ae001857680cf000c67e405980062bba007c0031615002e005800f020d015e00183b0809f1d7c07f404b80062b8a024c7d71a99010e2b195ef111a20d4407862309924dcc14e868b1799010636181ae8053000c079401f800629cc1ca8ad4801b000c175400780061d5c27440038092000c1d08309000e10a41c24007801a001c024800306121c2c00f8a0b10b2091200fc003088a0122006c13b0092000c00683a1003e001c18486c721b6256c17980290c120df488a834900ce010406684df008614140484043803e137c0248003001a0e843ef80070f66144c0448ecd02ca34fa020c003005209643fe4029801a000c02483a121b60bcc184801f12b61f7c003870b209a47c41e7802900de01042de85f90e4a08ac489404180060124363804b01fa126a014c003079e1ff2013c8750121007e0248e990005001e024812b000701243858057037a0164001801f031e065401380070e8601ac020863b00524ccc249808308ba0b02020c04300ae007c01380070e8601ac09a81bd2b1e50dc00680cd00ce06540c7819300b205cc9e0965d0052010413582691c6a344c0b0889e8087015c0138135003e06f400194372782012438584b325ce0c2c277821111e1010602b8027026a019c2b28029003e06f4ac7800d019a06540c7819300b205cc9e0965d113e099c3d4402980ae007c0de80030326141486e40078092012c02b8027026a06f400f8193001a03348fb8575286e4f04106958f032a063c02c965d000d009e02b81bd003e064c00190dd0092009c3ac85050095009e02b81bd003e064c027401f8006015c9e0800d2cba00a4013801f0e8207d200fc02900ae06f40068135019a50dc3a4806d003e008c05940278052000c02c805727820034b2e81bd00820334ae180271d8a0f9c134807503521eac10481bf13a6122402140758666015a020c0570666015c0de80290352008c3d593c1001a597402486c70e16010403681350b1e055403a877909123b141f38269040e135c02189d280db00a40018759265a05ba020c0290082013e3a08002808300a402c80572b1e0e9c19f8fca8053000c02c8057278251040de80490e16044c0858029009615d429c40298006015c0de80290eb250dc9e080590e16044ca20804902160104053874d0c024cb436384ef04221f149ac8fe700b2144c2fa862101b5010602b81bd000600a43ac874d0c024f04996803b288204a41c080590e16044c024810b03160034b2e86c709de08443e2935902d63f9c289850b0d9a12b2014c00300ae04d49e0944102520e040de870b022601240c5800d2cba1524277804f139a084418583252ad24abc165848904bd000e9d0800300da015c020813527820034b2e848900ee137401482ca80ef000c02b93c1288214c40de4029800601b402b8041026a12249e0800d2cba0124363870b09ba1eac9d7905d0dd5) (ReplayFast.packedGroup 6 0x2bac53e8af50ac6160a027c041009e04041d9870d00b6032c42c89cd05fa100452a845915f9016ea1b87450c02184414f968b1e4d013e00694370e8204e49ec80e318c20a7c7934041801a1d3499680ef01b61ae42a489cd20aa4774a1a806b16f2125a01ac021002e00d40168021027a01044be8afd018a013c1c4951f053e1384793404f960a023494688851fc243ec5844041967600d6016844d161213bc2d0854915be02342b5803503fe2bf42359365158100d656f808d0ad600d454c81a914d100d656f808d21f6225c4ac90870eca58d401a402d80422b7c046834b0ac60104006804f079e2b445609597215a223cb1a8af5005a4cb40e3404f811a07fc56f834b0ac62b4453e8c3303122712020cb0906962b7c046856315a2492c27986af002e2bd40ff839d07dd00d654e802d14dd00ce0ff808c805b013c7fa919304660ff431b8465006a0104a05805b0dba47e417781e702420f0c208805f023204bc07c802d2b260a2413f827909ea00cc0448117002e0d4470f8e4f11063932044c6dd0c6e119438782bb20420bc450685b505ea220c59f4033802e1f5a016c03500b60bbc7fa9193046604841e1814309fe157c020805f01f210440f391f9009e502c0eb83fd0c6e1b0c01681d3085e19cc34d84ab204214d40a58a550e1e023423382fd06f6327462d892f148100b601a805b05de3fd48c9823302420f0c0a184870082017c07c812f023210440f3804f2816116c1fe80330c06005c1a8802c806712ac25794790a6900b608b807b04ba13547258e1f1b8a38f45f2802d085a00cc13893fd1c65016e01a91931fea08cc02085eb0cb6116c02780890c06005c0a8805a811302341b0870f0e1a0274044815280b7013c01a91931fea08cc02085eb0cb6116c36181210c06017c08b8133002e050c1a884ff00b60c9c729405ba062119c0628bfa808300d402783fd23263fd431b86c300b6111c2ef85dd2b26025c144827901fe40f407583851036045c3868152806b013c8c986c3006a010421e81248083464c7fa8233014217ac01a81e7009e0ff4361810503c203642d980ff094e382c08b82d9051a0a246434035806a02840278ff5232608cc1fe86c308ca5544a71814d0bd616a402080c51f7a3edc1ee93a116d60d52020c659008105367fa91930466013c25240a1806a464c8fc9319009e1b0c050812581b2041607480ed0972005c1a88bf681b33fd40f383fd09ea21cc16c40a1809e03648c991f9006a170404680a1136e26ec4d9810513690286027919323f200d42e0808d014228c45198a3b145e04162b582d28143023431880a11fea464c027859503ae1b0c3588105068e1f4418f4105820a1c3c26c86fc820b023435886310e1e1f0c7f984eb11161f3418e82ff14d2298491e8a66814347e4027803523261704046809d014229ec50b8a91132a2a3c44086b1020902868fc804f006a464c2e08ff503ae023438180a10c6209040928a31146628ec517858b0c9e22042299026824b18c47fa81d70d620c046ed40a1811a26344dd89b3136a1ac4180831d223e220204ec399071e0e4c4c6404f9fea43540278079013a13fc19a8c870f8901e67fa81e9232608cc07d80fd03c206ea027c07923f200d48c990d505de4c64184870f1fea07a41fe86370d8612e42d081e1036a12fc23680a1065a115427c948d00ea1d0c1c3814b009d02867fa81e900f247e401a919321aa0bbc98c86c3097212fc1fe81e10b4218dc1a78069014101e63878035232618dc03c85dd024a411c2d985a106da11b2092c0fb0c6e3fd41fe81e9066a0c240f081b5097e0e1403485a1014313fc24a407986123fd40f4919304660ff42f58447087a028201acff5232608cc1fe86370d8600d43878079061243540f4897d10b2025c2f59195088e028607d81b5097e0cd416c8069070901e63a5803507fa13bc361807928161c3c8c991a90972119c296805b061e21242d9842e80f31c3c2778ff5232608cc1fe86370d86151c2a58ea100be12e4233830f045247ac1f6842f271a021c32d95e326c62d6c1bb8078806b02847fa86c3006a13bc092870d032104963ac801702a20d4473b40a1806a0ff436185490b3a477201ac4ef1fea1f1486a83fd0c6e1c3404e80350cea03140144035a1aa053427791931fea18dc3619021006a46547508528806b14447fa919304660ff436e8549014203f4198833500be318c63b8c7f187602e40168125085a00d42fe414d8e1a14441fe846505de025c20a80c50b5232a41ee8c9a821b06f406140f59d6a367c0bf8f7681a7033c06940ef8e1a4cb4036928f0e9a1d24001874109de21644e685490d7203bc82a850f0b3a4614a668095087a0efa036c06d01ea1d34300800d034a50dc3a4932d0e1a000c42c89cd0a924154230806b0f8d034e0c280d3262501b6036802081bb111c4d840af8392346203ec309066d01c635c86f92cd208e49dc92fd20de03741798ccd19a644dc90d81ed09fa076414b406f818232b200cc09b24922e0403783a9039a134c1c4801901a60adca1480af045e01c4035939105e50066269838900de2e040e69249029a0064086807d02ca3ec200cc4d3061201ac1c2850b0c12006414241cd97020e2426982b300df01bc3fe41cb879e036a0e3cad115822bac57e8adf0f062aba0dcd58f036f)))) (q (q (ReplayFast.packedGroup 6 0x1fc40d88173037a032c76f402f802e2032013c027002e029c9018987073a003400489f10c8e273c4f186d51ef22792013c009001a0ecc01380a71042095a013c9f10013002486d82f302e200ba004c033004e00bc9b8810b001238fc00b402f806600bc0068043079a0102021d28f0066016a013c027005e0f341e78033001a01060208020804f4a3c03481bd009e00cc021806b001a14fc26f90db0fee46ac0138ec5063501a6019937100b7042c86d8008809f010c1cf80170066010c035800d0a7e00bc0de90db251e03dc4f2404193ca278c3fc89dc8067436c01780a70256002432f8603005e010401989e2808304ac02080088067013c017813f0362261c1ce8032809f00bc4f24009805e013c4f2802f13c60034311802f118623044ef864908a613240cb8009101620e44328021093e12842c085850552229c02d8427017a048c1098c6b13c1017e31184c92501013e01780a68087017c9018853008600bc3a68661009e029c1cd89c280bf436c0178987014e0e74017885300861d34027c00d13ca05cc32f91ab13be03d4264910f1f01010e2268ea5209901069b88020805f00bc14d928b009e032c38782f300824a242c84041805e013c14d804126e24bfc02683cf26064a2c17980cb001a58e4021869906ee03bc21240438e9a0934387837f0a7e0a0c0464041805e0a6c027930325160bcc065800d295601043a1837306f64444021806900be25944c28181028e059c8374069a5fa0bcc97f86032649017e3fb81f90001010e126870f07e201ac31f82ab272253843598df525a10106017829b2516013c065870f05e6480c2c8402f805e01040b881bc80830034020829b01aa188c762802f03560b74088899d00864dc44cc84c900a7065c8694043837a00be006804105ba013c14d870f00860f3c3a180cb0042014c040802f1d8a0354034805f02760df4044845b08da18dc70b8111133a481c44290d710b223bc4cd4089a4f226743fc800c80bf0084387805e80d3003416e829b1d8a0f3c0108373086e2672017c05300860f3c010804f0e86180c017837300d6042c9248064805f014c02780430e86093404083cf01960a6c017838516be01a4301824d079e1c3c15094b10dee1acc35b81f28103010402183cf0042013c3a1829b061e0dec1b78311010200bc2538b5f021601ac0bb40818e1e0dec1b7800d079e008416e805f81ce2672029c00d0082010c1e7802105ba0a6c0298309061e0dec1b7831100be020406a8999131245f44ce4081804200bc5af814080bf003402083cf0042013c3a182dd0536267c55d802f094e024c5af84df062e36b2029c00d0082010c1e7802105ba0a6c02f94f50112014c4cf8acb1576293c126810301260e148668d5c80a70034044800100860f3c14d804100be53d4010804f0e861c3c029824d005e0e1415081490101022602183cf0536010402f94f50042013c065870f00a60934017838500d202a40a786e90b1d020603587f680bf1c3c02780cb079e0dcc42c829b001a0b7402f838901120e7c010843703622b24526940b26d5017e0108059133e188c02f8ad880a7003416e829b1d8a58c44cc40438e9a4a3c006804105ba013c14d80531d8a03544ce89990c46010c34086b1247a57a41c485bc80a705c4040812b0042543c996829b00a6083c0bc819f04b502260068ec501aa26744cd848113310206027800d01124e6429f830f003a020414d870f251e1d34065802125ea033ca50804d011b1fdc0cc806a81130204044874d251e0034027829b00424facace94a100aa01341c18c4909922e8a044c08125ea0082040c29b01020224996820e811305cca874081837e0a6c0b98183251e46aa020c04102e606f4040804102e60a6c3878b1913022d7c8d58157251e0dcc1bd8f37005e047c26c80908103271c020407f88f201aa029d28f02ba02d434c80530229010603f8021001a4dc41e7804d002e01042b885a101020e241b6904c8103188c32593491046221426490d715722adc477813b0a3901fe010804d079e4dc400680170b42480c275808f009604b405691190c4e17da027c749079e41cc8fb8021009e01fc55d8ae9149e0204565407f85361d2402783cf004241cc03f404f809e1d241e7844280bf01649448a210d6209341c280a50712103c565404f8396017c839804f0536008403fc00d00021d2403f81bd018e20544d8407fa19a3354086405f80be0d6c3f88f7080bf013c14d805f20e600340ba80b7022605847a786230d523b1491993750b5d017e184804f001a0a6c1cf8c692512480c10d807f219a5a7c010805f0cbe180c085808925724ad4a7490232836551469e4089801a0c241cf821b2d3e31a446485ed07c601ac6c8405fa9ea05ac061404f8e3a06f411380a480831b1c18482da806b1c340e2402d8422352a006caeb001a2b7c09f808d0ad600b40d8803383361e540b6402d95be0234020808d073a0e6c0068adf027e00cc51389a518d2168457a84eb2afd00360108035001a2b0456f808d005a01062b18aea805b008401a802d00822b7c04691af13490106a1b89ea805b008401a943713d600b4010803500820e24027405b89de16843a581ca809f2b7c0468aeb02e2295453e819b20d644fa020c00d286e2b7c046870300820f3c02780e30cb25acc56084530cae) (ReplayFast.packedGroup 6 0x8ca1b8150804700049cf805f0d8e004400fc0750df90046282812b000215240238cc50ee5000600880010d72007c387800900ea008c21580370df1008e09886b9085608742778264803f000409886b90366004402f8325003e01a4386846709b2172427f8f93058e53040958f8d1efa3bbc2cb8caf15cd007e000805f064a04c435c81b30022007c03a82c70e1a119c2e4879d09d6019c02f9247025600ac011839503aa29e4442804521ae056c2ab4023a2b602fa00fc00100be0c9435c80110046056c0b4801f0e1a119c27f8801139239ca00fc02302d205940ad800100be0c9435c80f30c8e00acae7801f09de119c5fd87991751008e000805f064a1ae40088c1d08ce13fc0958eda8003008c000807500223b7a011c00100d2008c079807502d2056c0158d6122b2007a015c3e10095008e0118017000201d41de951f00fa4b9c864800100d21b740088075077a008c016815b002e547c013864b01560e744c7805d0056292a016c0172a3e009c325807d25ce0c540b980751bba3aac68c8e8d023a085c030878f0fb603943c481090057296c09595cf1499008e0008075077a01a400886dd004600ac113811f028e097490188c9062a0f64527829b1d56377408e80af1a323d3c161922113e500ae01080cd036205a408f814715e2293c6348ee90f41008e0108b2507ae58ac05840018002002404040018012017c363804f10c21bfc2e0870d00220264026800105ae4ee411b8023286e00e40aa85150fee41bc26480430abe19e41d984ff299a21943e18fef0eca0bf4016802b023500b60af815b19f100ae08390b90a41008e004805f0d8e218437f8001046e50dc9484001809a0264004805f0d8e013c43086ff0022000401182a302a9008e04c80cf0012017c38680d3005a1d3427f85d6800350dc020804d013205cc386800900be1b1c0088039099200ac0d0813900021bfc88280310046137a018c5d9141a2cfa015c0110082010ca1b804d01321c34004805f0d8e03b418a86dd2742389404a84ef0a922734882802d0f8a10f49908a0d0a2a1fdc02880650062046c28590d10056056c45f82188087069c07793a0808305cc004805f002200cc0208127034d0106004805f02e600cc033804d01321b1c008886100da31b43a6932d0a2a546c27785290c020ba426f4011835604bc82881bd28824f0400881c307020344029804100de1c34004804d009e01e4165807b00ce04dc4e98039008616e4b66407b825e51049e0838120a24c4c3a6407982e6063c01988eb005e073c016406f8082014c09781c301a251049e08381037a05cc008905100ea0ef4037803300f6035c28683d480df0ce416582a7139d0106029812f03860344a2093c1070206f40b9801120a206cc020828f00d201d40198067054e0b2c0134053a88204bc9e08381037a05cc008905100a606cc1478033008201a4033904d2a3e3562020c12f002206f40b9905128824f041c081b3051e00cc38680090e92019c3ce804080a700440de86b900a6218437f94372209014e35c8075036e1bf2011c05f0d8e163c01189c900dd0106034800900be0244040804d013250dc01c804109920bcc034886100f2010c65781c102220354b6681ab00a5024600495b101221d2204ec5e3183e3f6a04dc0131791025e29f875880ef30a4052804d07e6006403b804d037a013400c80a5219a032c0614093966e26c2048c1730065023e54580a314be06b45a5408d9c76057c501408b82fa0082044c0cb100102060a8801880cb3b9c10a8f02808f000403a4019a492006201ac03503c207943d6403589220fd423640198102017c0de80890e1a008403282f101e203ec00c80bb04221c3426984f1018200d45ac8335008d02261eb80f0810300840de800900ea031a032c06b02160192039c0752d8a48cc7a7404182160102031c08102f500fe03984a9294100be9189478801f003c1ad802f01963dc2007c0cb001e035c29e839f0116003e1cf800d001e02241cf8309049a4134944816700c6086c4788bb3050202341e582f901c200fc035408d804238940614089873e0c240448167251223c45d9880081130e7c006800f98d2093482692890e1e3d3c2a1800f0796008426983e50185003e00483b30612003c18c810f126e2b6c52881a3017d0206452818680ff2184065407b8a86498c1ea405f802e06f402f407781d25982034c0751f25017e09a807b002e017c010940b01d201da02fc07b0022005c01081352816026a02dc6930df9013e430966880670084019805f00d2016c17983b30d8e01d40a28f4f242601fc01382dd131e1b549c18899112e20643b285710102266caeb920717761a043418e17047e013c4d185db1b2642d2040c3090e1e25f442c89a302de05d203fc2f301923d3a02dc021079600cc02d406980be008403483cb013d01a6019800680bf00cc1b1805b80ea00a2027d38311321f5444d88510daa44940fe822d0cde0d1428b8fe8806700841e882f300660354021c00900ce02ec79b4033804200cc31183d105e6002404c870d005221843a18067017601346418571083e2214020804302aa32bc79b848500fe48ccb66846d047a1a3a021c00900ce00a40268571083e223441a862307a206ac01c805f2d9a0aa2020c06b09be0c5c7bf40338012032c014402f805e)) (q (ReplayFast.packedGroup 5 0x24c19a8485000a12f432e809c803700243ac800f000e0514227823e80230004065800100ee024c008800300d6121c6a78e7702b23b7a008c0030a0a006c00e8003000201dc035801500be1b1c4d88ccb01f61214335865d0022027200ec003000201dc00d806b002a017c014921b003a12241ea8fa8803b47dc04e40158a0611fc4d84011909218dc2d391a31d420372001c015000200740018077069601340078013023e054a001c001004a000c0118010804b01fc3ac402392e6546c074800f2a9d007600080230006005400b8011000201dc576834b009a1c3c007830926fa1d64a3d80fd00aa253c1af812b06d1000e0088001003a009403b8373000604ac7eb4025804a000400e80150026025c1a58bc9012500960008023819632ca00ec0010111005600880010042005400e880101d249243ac80092cc2106a00ec0210022006c92480c302fa03a451c401b8002032a00ac01118ba008400084d3002a032c5d6884b01850056008801500923e4a00ac01100021d64004859e80230064000801101960092008c0010022032c0b18f928023005c0008011073e032c03b8973013632ca008c173006654e2000c0010046005c008801500ea0cbc27d948c8023008c00b86c7002200540008075065e455a008c0150046005c3638001065e004403a80830df900460008023002e0cbc00e80110036141402d401b8046005c00d86c708cd004600e8011174d007600a80748037008c00b8329000100560159435005a008c01594410132247c00480010176005c00a801d003600d4035863f03c200c201ac00901761c3434a806b117650dc98140158e1a005c00a84f104210056386801709fe0052018c4fd092100b6011802b2882026448f93c10012000405d853f0e1a005c008802d0c7e09ec018846d08ba117c00a9435006a50ec3d6403583ca073a018c661261e021c1c080850aba04a43a180b2805b008c01594410132247c08583171f8500ae0118017002200ac0d0800127420ca401e402b8046026400880cf0ae6008c04c94370012000405d804d0a7e005c008806b0c7e00ac0ce932d08c222dc9d0402b8c7e026406794370a7e1c3436380f1005618443a1865900e20a4437e402b81f618fc1f48035294200fc13b88ba8047004400c401f896e023a008c001003e0dcc004939f00ea0ef40089203002e1b8c045401180024e7c008801f001201d4a468056803f0044000939f00be1b1c00f8023000202ec02f83290d8e00449cf870d0dfe119c015804d013213fc02f86c705b603f428084f124361eaca7194c725ca070c20387f6805703a40109249037a59841e980628047) (q (ReplayFast.packedGroup 4 0xa002c0032876000ca208009000e00043ac8029000a005c007819503260f54124800b262a4c0400980fb02a60a3c10d89d7005e023424683f880170014001800f032a00040c9958f02e61d647e58e151b7a3f4c23a8b1d001609bc7de400f800200240038077000a003c24495c30bf613240d7400f80021d647d44007800a005c00087590006003cab59303004e08fc00381451e9e0b7431181110a4a34e2004c005002e1b1c0008003031a0024387800f0612004498a9385083a2114009951f00e5004600180010012003c3ac8005002e00441a5897d0076563c9e0965d0a9d004600280090002003c001818d031e1d64ac793c12cba153c01d812d0036197483d400980120014001818d031e062c00b817300021d6498a81b9270a004c01493c12602454c39e821b017212241038da68013000403b8005000606340c5875900125b142978355003d002600080032b1e00040028003031a062c3ac943b02e63d3c2a7826f08e100160de80038002004400780090eb200140018019002a0dcc08f8f92802b000c0108001002200243ac924902f9000e000800515da004400480030abe005c1a5897d149e016457880df15d100160028001002200243ac8226800b000400880090eb2003c001855f02e6005c019830900d6005400d950329f2) (ReplayFast.packedGroup 1 0xd0002000c00281bd019651049e08099262247dc48f93030bd62c72002c00516f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34602 : (runProg 6 (evenMask 217) (s34602,get4 s34602 0) p34602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h109 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s34602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z5285 u109 109) u112 112),Z940,Z940⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7272,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z257,Z3866,Z257,Z257⟩,⟨Z1115,(R (R Z5519 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1962,Z6554,Z1962,Z1962⟩,⟨(R u57 Z2917 57),(R (R Z7408 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,(R (R Z4463 u32 32) u96 96),Z493,Z493⟩,⟨(R u57 Z1242 57),(R (R Z5645 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6791,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R Z3103 u123 123),Z7568,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z716,Z5044,Z716,Z716⟩,⟨Z1496,Z5903,Z1496,Z1496⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6945 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3385,(R (R Z7756 u47 47) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z7298,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,Z3930,Z315,Z315⟩,⟨Z1135,(R Z5582 u120 120),Z1135,Z1135⟩,⟨(R Z2001 u47 47),Z6638,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4656 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1315,Z5675,Z1315,Z1315⟩,⟨(R Z2215 u47 47),Z6835,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3196,(R Z7622 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z5121 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1533,Z6010,Z1533,Z1533⟩,⟨Z2607,(R Z7000 u64 64),Z2607,Z2607⟩,⟨Z3489,(R Z7786 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3763,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),(R Z5414 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6426,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2805 u120 120),Z7348,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4201 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1169,Z1169⟩,⟨Z2030,Z6694,Z2030,Z2030⟩,⟨(R u121 Z2979 121),(R Z7460 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z605 14),Z4940,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1363,Z5699,Z1363,Z1363⟩,⟨(R Z2266 u42 42),Z6872,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3237 u47 47),Z7674,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5194,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1570,Z6094,Z1570,Z1570⟩,⟨Z2666,Z7173,Z2666,Z2666⟩,⟨Z3545,(R Z7836 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨Z1088,(R (R Z5460 u91 91) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z6494,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),Z7383,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4436 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1192,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1192,Z1192⟩,⟨(R Z2078 u112 112),Z6769,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3073 u64 64),(R Z7488 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4982 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1446 u96 96),(R (R Z5833 u109 109) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2350,Z6917,Z2350,Z2350⟩,⟨Z3323,(R (R Z7720 u47 47) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z888,(R (R Z5238 u32 32) u96 96),Z888,Z888⟩,⟨(R u1 Z1674 1),Z6250,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2707,Z7220,Z2707,Z2707⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3680,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R (R Z5294 u112 112) u120 120),Z966,Z966⟩,⟨Z1789,Z6314,Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z7281,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3875,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1119,(R Z5528 u120 120),Z1119,Z1119⟩,⟨Z1966,Z6562,Z1966,Z1966⟩,⟨(R u57 Z2922 57),Z7417,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z518,(R (R Z4468 u32 32) u96 96),Z518,Z518⟩,⟨(R u121 Z1268 121),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6802,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z5075 u32 32) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1500,Z5970,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6967,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5349 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z6374,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R (R Z7304 u47 47) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z322,(R (R Z4069 u32 32) u96 96),Z322,Z322⟩,⟨Z1151,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2007,(R Z6652 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2947 57),Z7442,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4704,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u74 Z1320 74),(R Z5682 u109 109),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6843,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3200,Z7633,Z3200,Z3200⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z5125 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1548 u96 96),(R Z6028 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,Z7022,Z2613,Z2613⟩,⟨Z3498,(R (R (R Z7795 u47 47) u64 64) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6442,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2809 53),Z7353,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1175,Z1175⟩,⟨Z2038,(R (R (R Z6706 u47 47) u64 64) u111 111),Z2038,Z2038⟩,⟨(R u57 Z3000 57),Z7468,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z637,Z4951,Z637,Z637⟩,⟨Z1396,Z5723,Z1396,Z1396⟩,⟨(R u106 Z2271 106),(R (R Z6878 u47 47) u111 111),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3260 u111 111) u123 123),(R (R Z7682 u47 47) u111 111),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5200 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1578 u32 32),Z6194,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2670,Z7184,Z2670,Z2670⟩,⟨Z3563,(R (R Z7840 u47 47) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3829,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1098,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1098,Z1098⟩,⟨Z1937,Z6514,Z1937,Z1937⟩,⟨Z2869,(R Z7387 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1207 u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6775,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3090,(R Z7511 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4986 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1471,(R (R Z5839 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u14 Z2357 14),Z6928,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3339,(R (R Z7724 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z899,(R (R Z5242 u32 32) u96 96),Z899,Z899⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2716,(R (R Z7235 u47 47) u111 111),Z2716,Z2716⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z5314 u32 32) u91 91) u96 96),Z970,Z970⟩,⟨Z1803,Z6330,Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z7289 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1124,(R Z5555 u120 120),Z1124,Z1124⟩,⟨Z1973,Z6606,Z1973,Z1973⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z541,Z4520,Z541,Z541⟩,⟨(R u121 Z1280 121),Z5654,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨Z3158,Z7599,Z3158,Z3158⟩⟩,⟨⟨Z736,(R (R Z5102 u32 32) u96 96),Z736,Z736⟩,⟨(R u14 Z1508 14),Z5985,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3451,(R (R Z7766 u47 47) u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5386 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z6394,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z7328,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,⟨Z1158,(R (R Z5595 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2016,Z6666,Z2016,Z2016⟩,⟨(R u57 Z2953 57),Z7448,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4924 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u74 Z1328 74),(R Z5687 u112 112),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6850,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3207,Z7643,Z3207,Z3207⟩⟩,⟨⟨(R u14 Z762 14),(R Z5141 u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6050,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2639,(R Z7026 u64 64),Z2639,Z2639⟩,⟨Z3531,(R Z7807 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z6454,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z7358,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4369 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1179,Z1179⟩,⟨Z2050,Z6716,Z2050,Z2050⟩,⟨(R u57 Z3010 57),(R Z7478 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4960 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1419 u32 32),(R Z5730 u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2284 106),(R Z6883 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7687 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5220 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1599,Z6218,Z1599,Z1599⟩,⟨Z2675,Z7191,Z2675,Z2675⟩,⟨Z3570,(R Z7845 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3837,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1103,(R (R Z5510 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1946,(R Z6530 u64 64),Z1946,Z1946⟩,⟨(R Z2880 u64 64),Z7393,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4447 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6781,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3095,(R Z7530 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u14 (R Z677 u10 10) 14),(R (R Z4990 u32 32) u96 96),(R u14 (R Z677 u10 10) 14),(R u14 (R Z677 u10 10) 14)⟩,⟨Z1475,Z5855,Z1475,Z1475⟩,⟨(R u14 Z2364 14),Z6933,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3353,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z5246 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1736 u42 42),Z6274,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2724 53),(R (R Z7245 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R (R Z5340 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6342,Z1814,Z1814⟩,⟨(R u117 Z2750 117),Z7293,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z3883,Z304,Z304⟩,⟨Z1128,(R (R Z5568 u112 112) u120 120),Z1128,Z1128⟩,⟨Z1977,(R Z6626 u64 64),Z1977,Z1977⟩,⟨(R u121 Z2934 121),Z7432,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨Z1310,Z5658,Z1310,Z1310⟩,⟨Z2199,(R Z6828 u64 64),Z2199,Z2199⟩,⟨(R Z3181 u64 64),(R Z7611 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z743,(R (R Z5116 u32 32) u96 96),Z743,Z743⟩,⟨Z1518,Z5994,Z1518,Z1518⟩,⟨Z2581,(R (R Z6989 u47 47) u111 111),Z2581,Z2581⟩,⟨Z3471,Z7782,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z5407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6410,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),(R (R Z7340 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,Z4171,Z334,Z334⟩,⟨Z1164,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1164,Z1164⟩,⟨Z2026,Z6682,Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7452 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4935,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,(R Z5692 u112 112),Z1346,Z1346⟩,⟨Z2249,(R (R Z6860 u47 47) u111 111),Z2249,Z2249⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7651 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5177 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1566,Z6078,Z1566,Z1566⟩,⟨(R Z2660 u123 123),(R Z7033 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3538,(R (R Z7820 u47 47) u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z6478,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2843 117),Z7364,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4423 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1183,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1183,Z1183⟩,⟨Z2056,(R (R Z6761 u47 47) u111 111),Z2056,Z2056⟩,⟨(R u57 Z3014 57),Z7484,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4972 u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5821 u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2319 u47 47),Z6908,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z7702 u47 47) u111 111),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z873,Z5229,Z873,Z873⟩,⟨(R (R Z1604 u91 91) u96 96),Z6234,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2690,(R (R Z7199 u47 47) u111 111),Z2690,Z2690⟩,⟨Z3579,(R Z7851 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z225,Z3859,Z225,Z225⟩,⟨Z1108,(R (R Z5515 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1952,Z6542,Z1952,Z1952⟩,⟨(R Z2884 u64 64),(R Z7397 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5641 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2163 106),Z6787,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3099 u123 123),Z7553,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z708,(R (R Z5029 u109 109) u112 112),Z708,Z708⟩,⟨Z1481,Z5861,Z1481,Z1481⟩,⟨Z2465,Z6941,Z2465,Z2465⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩,⟨⟨Z917,Z5263,Z917,Z917⟩,⟨(R u106 Z1749 106),Z6286,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),(R Z7256 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3672,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z950,(R Z5289 u109 109),Z950,Z950⟩,⟨Z1782,Z6306,Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R (R Z7275 u47 47) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z258,Z3868,Z258,Z258⟩,⟨Z1116,(R (R Z5520 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1963,(R (R Z6557 u47 47) u111 111),Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7410 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,(R (R Z4464 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1244 57),(R (R Z5646 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2173 106),(R Z6792 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7572,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z717,Z5048,Z717,Z717⟩,⟨Z1497,Z5954,Z1497,Z1497⟩,⟨(R (R Z2477 u47 47) u64 64),Z6961,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3386,Z7757,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5346 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z6357,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z7301,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,Z3950,Z316,Z316⟩,⟨Z1137,(R (R Z5587 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2002 u47 47),(R (R Z6642 u47 47) u111 111),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2943 121),Z7439,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4676,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,(R Z5676 u120 120),Z1316,Z1316⟩,⟨Z2217,(R Z6838 u64 64),Z2217,Z2217⟩,⟨Z3197,(R (R Z7624 u47 47) u111 111),Z3197,Z3197⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5122 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1535,Z6014,Z1535,Z1535⟩,⟨Z2608,Z7005,Z2608,Z2608⟩,⟨Z3491,(R (R Z7788 u47 47) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3775,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),Z6430,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,Z7349,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4203 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,(R (R Z5605 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2032,(R Z6698 u64 64),Z2032,Z2032⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7461,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u14 Z607 14),Z4943,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1365,Z5705,Z1365,Z1365⟩,⟨Z2267,(R Z6873 u64 64),Z2267,Z2267⟩,⟨Z3246,(R (R Z7675 u47 47) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5195 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1571,Z6170,Z1571,Z1571⟩,⟨Z2667,Z7176,Z2667,Z2667⟩,⟨Z3546,(R (R Z7837 u47 47) u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z5474 u91 91) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z6496,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),Z7384,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,(R (R (R Z4437 u32 32) u96 96) u109 109),Z387,Z387⟩,⟨Z1195,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1195,Z1195⟩,⟨(R Z2079 u120 120),Z6770,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3074 u64 64),Z7490,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z662 14),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1447,(R Z5835 u109 109),Z1447,Z1447⟩,⟨Z2351,Z6920,Z2351,Z2351⟩,⟨Z3325,Z7721,Z3325,Z3325⟩⟩,⟨⟨Z890,(R (R (R Z5239 u32 32) u96 96) u109 109),Z890,Z890⟩,⟨(R u65 Z1689 65),Z6254,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2713 u120 120),(R (R Z7224 u47 47) u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z5303 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1796,Z6318,Z1796,Z1796⟩,⟨(R u117 Z2742 117),(R Z7282 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3876,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1120,Z5533,Z1120,Z1120⟩,⟨Z1970,(R Z6566 u64 64),Z1970,Z1970⟩,⟨(R u57 Z2926 57),(R (R Z7420 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z526,Z4472,Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R Z5650 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6805 u64 64),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z732,Z5076,Z732,Z732⟩,⟨Z1505,Z5974,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6968 u47 47) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R (R Z7763 u47 47) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5350 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z6378,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z7305,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z323,(R (R Z4071 u32 32) u96 96),Z323,Z323⟩,⟨Z1153,(R (R Z5592 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2009,Z6654,Z2009,Z2009⟩,⟨(R u57 Z2948 57),(R Z7443 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4719 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u74 Z1322 74),(R (R Z5683 u109 109) u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6844,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3204,Z7638,Z3204,Z3204⟩⟩,⟨⟨Z758,(R (R Z5126 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1549 u78 78) u96 96),Z6034,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2623,Z7023,Z2623,Z2623⟩,⟨Z3501,Z7797,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z6446 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2810 53),Z7354,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1176,Z1176⟩,⟨Z2040,(R (R (R Z6708 u47 47) u64 64) u111 111),Z2040,Z2040⟩,⟨(R u57 Z3001 57),Z7475,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z639,(R (R (R Z4953 u32 32) u91 91) u96 96),Z639,Z639⟩,⟨Z1397,Z5724,Z1397,Z1397⟩,⟨(R u106 Z2272 106),Z6879,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3261 u111 111),(R Z7684 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z843 65),Z5202,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1593,Z6206,Z1593,Z1593⟩,⟨Z2671,(R (R Z7185 u47 47) u111 111),Z2671,Z2671⟩,⟨Z3564,(R (R (R Z7841 u47 47) u64 64) u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3830,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1100,(R (R Z5493 u91 91) u112 112),Z1100,Z1100⟩,⟨Z1939,Z6518,Z1939,Z1939⟩,⟨Z2871,(R (R Z7389 u47 47) u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,(R (R Z6776 u47 47) u111 111),Z2083,Z2083⟩,⟨Z3091,Z7522,Z3091,Z3091⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1472,(R (R Z5843 u112 112) u120 120),Z1472,Z1472⟩,⟨(R u14 Z2358 14),(R (R Z6929 u47 47) u111 111),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3341,(R Z7726 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z901,(R (R (R Z5243 u32 32) u96 96) u120 120),Z901,Z901⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨(R Z2717 u120 120),(R Z7237 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5327 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z6334,Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R (R Z7290 u47 47) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,Z3880,Z301,Z301⟩,⟨Z1125,(R (R Z5559 u109 109) u112 112),Z1125,Z1125⟩,⟨Z1974,Z6614,Z1974,Z1974⟩,⟨(R u121 Z2931 121),Z7428,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4528 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R Z5655 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2193,Z6823,Z2193,Z2193⟩,⟨Z3175,Z7601,Z3175,Z3175⟩⟩,⟨⟨Z737,Z5103,Z737,Z737⟩,⟨Z1509,Z5986,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,(R (R (R Z7767 u47 47) u64 64) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R Z6398 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z7333,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,(R Z4107 u120 120),Z330,Z330⟩,⟨Z1160,(R (R Z5596 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2022,(R Z6670 u64 64),Z2022,Z2022⟩,⟨(R u57 Z2955 57),Z7449,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4925,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1329,(R Z5688 u112 112),Z1329,Z1329⟩,⟨Z2242,Z6852,Z2242,Z2242⟩,⟨Z3208,Z7646,Z3208,Z3208⟩⟩,⟨⟨(R u14 Z771 14),(R Z5144 u120 120),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨Z2645,Z7027,Z2645,Z2645⟩,⟨Z3533,(R (R Z7812 u47 47) u111 111),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z6458,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),(R (R Z7359 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4371 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R (R Z5622 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2052,Z6719,Z2052,Z2052⟩,⟨(R u57 Z3011 57),(R (R Z7480 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4961 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1420 u32 32),(R Z5732 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u112 112),Z6901,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7691,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5222 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6222 u47 47) u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2677,Z7193,Z2677,Z2677⟩,⟨Z3574,(R (R (R Z7847 u47 47) u64 64) u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3839,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1104,(R (R Z5512 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨(R Z2881 u64 64),(R Z7394 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4451 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5638 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6782,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3096,Z7533,Z3096,Z3096⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨Z1476,Z5856,Z1476,Z1476⟩,⟨(R u14 Z2368 14),Z6934,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3355,Z7733,Z3355,Z3355⟩⟩,⟨⟨(R Z914 u66 66),Z5247,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1738 u42 42),Z6278,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2725 53),(R Z7247 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5341 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z6346 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7295,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z306,Z3884,Z306,Z306⟩,⟨Z1129,(R Z5571 u112 112),Z1129,Z1129⟩,⟨Z1981,(R Z6628 u64 64),Z1981,Z1981⟩,⟨(R u121 Z2939 121),(R Z7433 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1311 u10 10),Z5660,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2204,Z6829,Z2204,Z2204⟩,⟨(R Z3182 u64 64),Z7619,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z745,(R (R Z5118 u32 32) u96 96),Z745,Z745⟩,⟨(R u14 Z1519 14),Z5998,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2582,Z6992,Z2582,Z2582⟩,⟨Z3472,Z7783,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R Z5408 u120 120),Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z6412,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4175 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨(R Z2027 u111 111),(R Z6686 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2976 121),Z7457,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z599,(R Z4937 u91 91),Z599,Z599⟩,⟨Z1347,Z5693,Z1347,Z1347⟩,⟨Z2259,(R Z6862 u64 64),Z2259,Z2259⟩,⟨(R Z3233 u64 64),Z7656,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5183 u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1567,Z6082,Z1567,Z1567⟩,⟨(R Z2661 u123 123),(R (R Z7034 u47 47) u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3539,(R (R Z7824 u47 47) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1070,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R (R Z6482 u47 47) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),Z7366,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4428 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1185,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1185,Z1185⟩,⟨Z2057,Z6764,Z2057,Z2057⟩,⟨(R u57 Z3015 57),(R Z7485 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4975 u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5823 u109 109),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2320,Z6913,Z2320,Z2320⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7704 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z882,Z5234,Z882,Z882⟩,⟨Z1659,Z6238,Z1659,Z1659⟩,⟨Z2694,Z7200,Z2694,Z2694⟩,⟨Z3581,(R (R (R Z7852 u47 47) u64 64) u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z228,Z3860,Z228,Z228⟩,⟨Z1110,(R (R Z5516 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1954,Z6546,Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z7403,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5642 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6788,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z3100 u123 123),(R (R Z7558 u47 47) u111 111),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z710,(R (R Z5032 u109 109) u120 120),Z710,Z710⟩,⟨Z1485,(R Z5865 u120 120),Z1485,Z1485⟩,⟨Z2467,Z6942,Z2467,Z2467⟩,⟨Z3375,Z7742,Z3375,Z3375⟩⟩,⟨⟨Z930,Z5265,Z930,Z930⟩,⟨Z1750,(R Z6292 u64 64),Z1750,Z1750⟩,⟨(R u53 Z2732 53),(R (R Z7262 u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R Z5291 u109 109),Z956,Z956⟩,⟨Z1787,Z6310,Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z7279,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z264,Z3873,Z264,Z264⟩,⟨Z1117,Z5521,Z1117,Z1117⟩,⟨Z1964,(R (R Z6558 u47 47) u111 111),Z1964,Z1964⟩,⟨(R u57 Z2920 57),Z7412,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z514,(R (R Z4465 u32 32) u96 96),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6798,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7574,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z719,Z5059,Z719,Z719⟩,⟨Z1498,Z5962,Z1498,Z1498⟩,⟨(R (R Z2478 u47 47) u64 64),Z6965,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3388,(R Z7758 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5347 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z6358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z7302,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,Z3954,Z317,Z317⟩,⟨Z1138,(R (R Z5589 u32 32) u96 96),Z1138,Z1138⟩,⟨(R Z2003 u47 47),Z6646,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2944 121),Z7440,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4679 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u74 Z1317 74),Z5679,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2224,Z6839,Z2224,Z2224⟩,⟨Z3198,(R Z7629 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5123 u32 32) u96 96) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1544,(R (R Z6018 u47 47) u111 111),Z1544,Z1544⟩,⟨Z2610,(R (R Z7006 u47 47) u111 111),Z2610,Z2610⟩,⟨Z3495,(R (R Z7791 u47 47) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3776,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5424 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z6434,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),(R (R Z7350 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4204 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1173,(R (R Z5606 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2033,(R Z6700 u64 64),Z2033,Z2033⟩,⟨(R u121 Z2981 121),Z7462,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4944 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1367,(R Z5718 u112 112),Z1367,Z1367⟩,⟨(R Z2268 u42 42),(R (R Z6875 u47 47) u111 111),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z7677 u64 64),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R u1 Z814 1),Z5196,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,Z6174,Z1572,Z1572⟩,⟨Z2668,Z7178,Z2668,Z2668⟩,⟨Z3547,Z7838,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3827,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1093,Z1093⟩,⟨Z1924,Z6498,Z1924,Z1924⟩,⟨Z2865,(R (R Z7385 u47 47) u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1198,Z1198⟩,⟨(R (R Z2080 u112 112) u120 120),Z6773,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),Z7495,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1469,(R Z5837 u109 109),Z1469,Z1469⟩,⟨(R u14 Z2352 14),Z6922,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3331,(R Z7722 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z895,(R (R (R Z5240 u32 32) u96 96) u112 112),Z895,Z895⟩,⟨(R u65 Z1698 65),Z6256,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2714 u120 120),(R Z7226 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),Z5304,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1799,Z6322,Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R (R Z7284 u47 47) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3877,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1121,(R Z5535 u112 112),Z1121,Z1121⟩,⟨Z1971,(R Z6568 u64 64),Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R Z7422 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z532,(R Z4484 u109 109),Z532,Z532⟩,⟨(R u121 Z1271 121),(R (R Z5651 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6812,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7588,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z733,(R Z5084 u120 120),Z733,Z733⟩,⟨(R u14 Z1506 14),Z5978,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,Z7764,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5351 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6386,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z7306 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z327,(R (R Z4072 u32 32) u96 96),Z327,Z327⟩,⟨Z1155,(R (R Z5593 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2010,Z6658,Z2010,Z2010⟩,⟨(R u57 Z2950 57),Z7444,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4908 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1325,(R Z5684 u109 109),Z1325,Z1325⟩,⟨(R Z2239 u123 123),Z6846,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3205,(R (R Z7640 u47 47) u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u14 Z759 14),(R Z5134 u120 120),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6038,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2634,(R (R Z7024 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3503,(R (R Z7805 u47 47) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z6449,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),Z7356,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4352 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z5619 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2044,(R Z6710 u64 64),Z2044,Z2044⟩,⟨(R u57 Z3002 57),(R (R Z7476 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4954 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1398,(R (R Z5725 u109 109) u112 112),Z1398,Z1398⟩,⟨Z2278,(R Z6880 u64 64),Z2278,Z2278⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7685 u47 47) u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z845 65),Z5203,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z6210,Z1594,Z1594⟩,⟨Z2672,(R Z7187 u64 64),Z2672,Z2672⟩,⟨Z3566,(R Z7842 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3831,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1101,(R Z5508 u91 91),Z1101,Z1101⟩,⟨Z1942,(R (R Z6522 u47 47) u111 111),Z1942,Z1942⟩,⟨Z2875,(R Z7391 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1209,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z6777,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3092,Z7525,Z3092,Z3092⟩⟩,⟨⟨(R u14 (R Z675 u10 10) 14),(R (R Z4988 u32 32) u96 96),(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,⟨Z1473,(R Z5846 u112 112),Z1473,Z1473⟩,⟨Z2362,Z6930,Z2362,Z2362⟩,⟨Z3351,(R (R Z7727 u47 47) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z908,(R (R Z5244 u32 32) u96 96),Z908,Z908⟩,⟨Z1712,Z6269,Z1712,Z1712⟩,⟨(R Z2718 u120 120),Z7242,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5332 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,(R (R Z6338 u47 47) u111 111),Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R (R (R Z7291 u47 47) u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨Z1126,(R (R Z5562 u109 109) u120 120),Z1126,Z1126⟩,⟨Z1975,(R (R Z6618 u47 47) u111 111),Z1975,Z1975⟩,⟨(R u121 Z2932 121),Z7430,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4539 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1288,(R Z5656 u112 112),Z1288,Z1288⟩,⟨Z2197,Z6825,Z2197,Z2197⟩,⟨(R Z3179 u64 64),(R (R Z7602 u47 47) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z739,(R Z5111 u120 120),Z739,Z739⟩,⟨(R u14 Z1510 14),Z5990,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2560,(R (R Z6979 u47 47) u111 111),Z2560,Z2560⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5395 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z6402,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),Z7337,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,⟨Z1161,(R (R Z5597 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2024 u111 111),Z6674,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2973 121),(R (R Z7450 u47 47) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4932,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u74 Z1331 74),(R (R Z5689 u112 112) u120 120),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2247,(R (R Z6853 u47 47) u111 111),Z2247,Z2247⟩,⟨Z3209,Z7648,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z773 14),(R Z5161 u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1564,Z6062,Z1564,Z1564⟩,⟨Z2649,(R (R Z7028 u47 47) u111 111),Z2649,Z2649⟩,⟨Z3534,(R Z7814 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),Z6466,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2821 53),Z7360,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4372 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,(R (R Z5623 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2053,Z6725,Z2053,Z2053⟩,⟨(R u57 Z3012 57),(R Z7482 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4966 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1435,(R Z5733 u112 112),Z1435,Z1435⟩,⟨(R Z2316 u47 47),Z6902,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7696 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z859,Z5223,Z859,Z859⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z6224 u47 47) u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2679,Z7196,Z2679,Z2679⟩,⟨Z3575,(R (R Z7849 u47 47) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3854,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1105,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1105,Z1105⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,⟨Z2882,(R (R Z7395 u47 47) u111 111),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4452 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u120 120),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2123 121),Z6783,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3097,Z7540,Z3097,Z3097⟩⟩,⟨⟨Z706,Z5000,Z706,Z706⟩,⟨Z1478,(R Z5859 u120 120),Z1478,Z1478⟩,⟨(R u106 Z2391 106),Z6937,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,Z7737,Z3357,Z3357⟩⟩,⟨⟨(R Z915 u66 66),(R Z5251 u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u106 Z1743 106),(R (R Z6282 u47 47) u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2728 53),Z7251,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R Z5343 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z6348 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2752 117),Z7296,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨Z1132,(R Z5573 u120 120),Z1132,Z1132⟩,⟨Z1984,Z6630,Z1984,Z1984⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4612,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1313 u10 10),Z5661,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2210 u47 47),Z6833,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3183,(R (R Z7620 u47 47) u111 111),Z3183,Z3183⟩⟩,⟨⟨Z748,(R (R (R Z5119 u32 32) u96 96) u109 109),Z748,Z748⟩,⟨(R u14 Z1520 14),Z6002,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2598,Z6997,Z2598,Z2598⟩,⟨Z3486,(R (R Z7784 u47 47) u111 111),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5411,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z6414,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z7343,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4187,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1166,(R (R Z5602 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2028 u111 111),(R (R Z6690 u47 47) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2977 121),(R (R Z7458 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4938,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1349,Z5695,Z1349,Z1349⟩,⟨Z2261,Z6870,Z2261,Z2261⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7657 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5188 u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1568,Z6086,Z1568,Z1568⟩,⟨(R Z2663 u123 123),(R (R (R Z7035 u47 47) u64 64) u111 111),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3540,(R (R (R Z7831 u47 47) u64 64) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z5447 u91 91) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z6486,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R (R Z7367 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4433 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1186,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1186,Z1186⟩,⟨Z2060,Z6767,Z2060,Z2060⟩,⟨Z3052,(R (R Z7486 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4979 u32 32) u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5824 u109 109) u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2321 u47 47),(R (R Z6914 u47 47) u111 111),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3317,(R (R Z7715 u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z885,(R (R Z5235 u32 32) u96 96),Z885,Z885⟩,⟨(R u1 Z1663 1),Z6242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2695,(R Z7201 u64 64),Z2695,Z2695⟩,Z3583⟩⟩,⟨⟨⟨(R u14 Z248 14),Z3861,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1113,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1113,Z1113⟩,⟨Z1959,Z6550,Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z7405,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4457 u32 32) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1235,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2167 106),Z6789,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3101 u123 123),(R (R Z7561 u47 47) u111 111),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z711,(R Z5041 u112 112),Z711,Z711⟩,⟨Z1487,Z5866,Z1487,Z1487⟩,⟨Z2469,(R (R Z6943 u47 47) u111 111),Z2469,Z2469⟩,⟨Z3380,Z7744,Z3380,Z3380⟩⟩,⟨⟨Z935,(R Z5278 u112 112),Z935,Z935⟩,⟨(R u106 Z1755 106),Z6294,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),(R Z7264 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z5293 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1788,Z6312,Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R (R Z7280 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1118,(R Z5525 u112 112),Z1118,Z1118⟩,⟨Z1965,(R (R Z6560 u47 47) u111 111),Z1965,Z1965⟩,⟨(R u57 Z2921 57),Z7414,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,(R (R Z4467 u32 32) u96 96),Z515,Z515⟩,⟨(R u57 Z1250 57),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6800,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7575 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z722,(R (R Z5060 u32 32) u96 96),Z722,Z722⟩,⟨Z1499,Z5966,Z1499,Z1499⟩,⟨Z2507,Z6966,Z2507,Z2507⟩,⟨Z3390,(R (R Z7760 u47 47) u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3732,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z999 68),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z6362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),Z7303,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z321,(R Z3958 u120 120),Z321,Z321⟩,⟨Z1146,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1146,Z1146⟩,⟨Z2004,(R Z6650 u64 64),Z2004,Z2004⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7441 u47 47) u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4695 u120 120),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1319,(R Z5681 u109 109),Z1319,Z1319⟩,⟨Z2230,Z6842,Z2230,Z2230⟩,⟨Z3199,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5124 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6022,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2611,(R Z7008 u64 64),Z2611,Z2611⟩,⟨Z3496,(R Z7793 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R (R Z6438 u47 47) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2808 53),(R Z7352 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4309,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R (R Z5607 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2036,(R (R Z6702 u47 47) u111 111),Z2036,Z2036⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7464,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z615,(R Z4948 u120 120),Z615,Z615⟩,⟨Z1394,(R Z5721 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2270 106),(R Z6877 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3259 u123 123),(R (R Z7679 u47 47) u111 111),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z833,Z5197,Z833,Z833⟩,⟨Z1573,Z6190,Z1573,Z1573⟩,⟨Z2669,Z7179,Z2669,Z2669⟩,⟨Z3550,(R Z7839 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3828,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1097,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1097,Z1097⟩,⟨Z1935,Z6502,Z1935,Z1935⟩,⟨Z2866,Z7386,Z2866,Z2866⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1203 u32 32),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6774,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3089,Z7506,Z3089,Z3089⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4985 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1470,(R Z5838 u112 112),Z1470,Z1470⟩,⟨Z2356,Z6923,Z2356,Z2356⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩,⟨⟨Z897,(R (R Z5241 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1700 65),Z6258,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),Z7228,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),Z5312,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1802,Z6326,Z1802,Z1802⟩,⟨(R u117 Z2744 117),(R (R Z7287 u47 47) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3878,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1123,(R Z5538 u120 120),Z1123,Z1123⟩,⟨Z1972,Z6594,Z1972,Z1972⟩,⟨(R u57 Z2928 57),Z7423,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4499 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5652 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2183 106),Z6816,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z734,(R (R (R Z5089 u32 32) u91 91) u96 96),Z734,Z734⟩,⟨Z1507,Z5982,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6972,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7765 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R u68 Z1008 68),(R Z5369 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R (R Z6390 u47 47) u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z7319 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z328,Z4100,Z328,Z328⟩,⟨Z1157,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1157,Z1157⟩,⟨Z2013,(R (R Z6662 u47 47) u111 111),Z2013,Z2013⟩,⟨(R u57 Z2951 57),Z7447,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4921,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u74 Z1326 74),(R Z5685 u109 109),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6847 u64 64),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3206,Z7641,Z3206,Z3206⟩⟩,⟨⟨(R u14 Z760 14),Z5136,(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R Z1551 u78 78),Z6042,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2635,Z7025,Z2635,Z2635⟩,⟨Z3527,Z7806,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1877 53),Z6450,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2818 53),Z7357,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4355 u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R (R Z5620 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2047,(R Z6712 u64 64),Z2047,Z2047⟩,⟨(R u57 Z3003 57),Z7477,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4959 u91 91) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1418,(R (R Z5728 u109 109) u120 120),Z1418,Z1418⟩,⟨(R u106 Z2282 106),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3291,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,Z6214,Z1595,Z1595⟩,⟨Z2673,Z7189,Z2673,Z2673⟩,⟨Z3568,(R (R Z7843 u47 47) u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1102,(R (R Z5509 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1945,Z6526,Z1945,Z1945⟩,⟨Z2878,(R (R Z7392 u47 47) u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4445 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1211,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1211,Z1211⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6778 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3093,Z7527,Z3093,Z3093⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4989 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1474,(R (R Z5848 u112 112) u120 120),Z1474,Z1474⟩,⟨(R u14 Z2363 14),(R Z6931 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3352,(R Z7729 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z5245 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1734 u42 42),Z6270,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),Z7243,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z5336 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R (R Z6340 u47 47) u111 111),Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R Z7292 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨Z1127,(R Z5564 u109 109),Z1127,Z1127⟩,⟨Z1976,Z6622,Z1976,Z1976⟩,⟨(R u121 Z2933 121),(R (R Z7431 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4596 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1299,Z5657,Z1299,Z1299⟩,⟨Z2198,(R (R Z6826 u47 47) u111 111),Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7604 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z742,(R (R Z5115 u32 32) u96 96),Z742,Z742⟩,⟨(R u14 Z1517 14),Z5992,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,⟨Z3460,(R (R Z7779 u47 47) u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z5405,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6406,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),Z7339,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,⟨Z1163,(R (R Z5599 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2025 u111 111),(R (R Z6678 u47 47) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2974 121),Z7451,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4934,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1336,(R Z5691 u112 112),Z1336,Z1336⟩,⟨Z2248,Z6857,Z2248,Z2248⟩,⟨Z3211,(R (R Z7649 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5168 u109 109) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1565,Z6074,Z1565,Z1565⟩,⟨Z2658,(R (R Z7031 u47 47) u111 111),Z2658,Z2658⟩,⟨Z3536,(R (R (R Z7816 u47 47) u64 64) u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3800,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z6470,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),(R Z7361 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4407 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,(R (R Z5624 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2055,Z6758,Z2055,Z2055⟩,⟨(R u57 Z3013 57),(R (R Z7483 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4967,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1436,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1436,Z1436⟩,⟨(R Z2318 u47 47),Z6904,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7699,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z864,(R Z5227 u109 109),Z864,Z864⟩,⟨(R (R Z1602 u91 91) u96 96),Z6226,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2681,Z7197,Z2681,Z2681⟩,⟨Z3577,(R (R (R Z7850 u47 47) u64 64) u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3858,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1107,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨Z1950,Z6540,Z1950,Z1950⟩,⟨(R Z2883 u64 64),(R (R (R Z7396 u47 47) u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5640 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6785,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3098,Z7541,Z3098,Z3098⟩⟩,⟨⟨Z707,(R Z5022 u112 112),Z707,Z707⟩,⟨Z1479,Z5860,Z1479,Z1479⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6940,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3359,(R (R Z7738 u47 47) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R Z916 u66 66),(R Z5261 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1744,(R (R Z6284 u47 47) u111 111),Z1744,Z1744⟩,⟨(R u53 Z2729 53),(R (R Z7254 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6350,Z1817,Z1817⟩,⟨Z2753,Z7297,Z2753,Z2753⟩⟩,⟨⟨Z311,Z3886,Z311,Z311⟩,⟨Z1134,Z5574,Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z6634,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4632 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1314 u10 10),Z5674,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2212 u47 47),Z6834,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3195,Z7621,Z3195,Z3195⟩⟩,⟨⟨Z752,(R (R (R Z5120 u32 32) u96 96) u112 112),Z752,Z752⟩,⟨Z1531,Z6006,Z1531,Z1531⟩,⟨Z2599,(R (R Z6998 u47 47) u111 111),Z2599,Z2599⟩,⟨Z3488,Z7785,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5413 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z6422,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z7347,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4192,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R (R Z5603 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2029 u111 111),(R (R Z6692 u47 47) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7459,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4939 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R Z2264 u42 42),(R (R Z6871 u47 47) u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7659 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5193 u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1569,(R (R Z6090 u47 47) u111 111),Z1569,Z1569⟩,⟨(R Z2665 u123 123),(R Z7036 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3543,(R (R Z7834 u47 47) u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3809,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1087,(R Z5455 u91 91),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R Z6490 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z7371,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4435 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1189,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1189,Z1189⟩,⟨(R (R Z2077 u112 112) u120 120),Z6768,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3072,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4980 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5825 u109 109),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2348,(R Z6916 u64 64),Z2348,Z2348⟩,⟨Z3319,Z7719,Z3319,Z3319⟩⟩,⟨⟨Z887,(R (R Z5236 u32 32) u96 96),Z887,Z887⟩,⟨(R u1 Z1668 1),Z6246,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2706,(R (R Z7212 u47 47) u111 111),Z2706,Z2706⟩,Z3585⟩⟩,⟨⟨⟨Z251,Z3862,Z251,Z251⟩,⟨Z1114,(R (R Z5518 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1961,Z6552,Z1961,Z1961⟩,⟨(R u57 Z2916 57),Z7407,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4461 u32 32) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5644 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6790 u47 47) u111 111),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R Z3102 u123 123),(R Z7563 u64 64),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z713,Z5042,Z713,Z713⟩,⟨Z1495,Z5867,Z1495,Z1495⟩,⟨Z2472,Z6944,Z2472,Z2472⟩,⟨Z3382,Z7755,Z3382,Z3382⟩⟩,⟨⟨Z938,Z5282,Z938,Z938⟩,⟨(R Z1761 u66 66),Z6298,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2736 53),(R (R Z7269 u47 47) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34602 ok34602)
