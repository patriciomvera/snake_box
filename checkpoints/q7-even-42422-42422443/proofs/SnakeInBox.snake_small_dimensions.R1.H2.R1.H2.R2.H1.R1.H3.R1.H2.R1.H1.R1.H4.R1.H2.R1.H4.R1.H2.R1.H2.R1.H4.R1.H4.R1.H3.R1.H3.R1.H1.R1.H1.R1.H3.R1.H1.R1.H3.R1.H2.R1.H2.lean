import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 1044956074325377112) (lf 90117)) (node (lf 88859811084653856798556166) (lf 927828389891850270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1144030862041153620) (lf 1679437) (lf 1679437)) (node (lf 140753461969072) (lf 1044923084010487822) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1138699) (lf 927840488210939956) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 927837187193028654) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1022425976460066828) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 122056529330198) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013707411) (lf 125353252028516) (lf 12013707411) (lf 12013707411)) (node (lf 94300641405253634983526424) (lf 1144013269855109172) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865737) (lf 124807187529788) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326229) (lf 1044936279357980728) (lf 3326229) (lf 3326229))) (node (node (lf 86871821664394) (lf 8053506076) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 9298113888429124780108) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1022435875822960708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 1153022671488221232) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 113258757996572) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 927828391100006430) (lf 3825541157) (lf 3825541157)) (node (lf 990904631520952460) (lf 117655798022230) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1153024868229808142) (lf 2023603) (lf 2023603))) (node (node (lf 9887797105876965343236) (lf 125353251864630) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 95665565466670) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 1022431474152505358) (lf 134704738771141) (lf 134704738771141)) (node (lf 1720444884832075838) (lf 999917874599100438) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 83418980840616371656237060) (lf 1144052852877934716) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1548349) (lf 113255738097718) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 1022431475628900388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 972885282389688388) (lf 3162407) (lf 3162407))) (node (node (lf 88521357615255) (lf 1035941170838618140) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 1135019264605880396) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 15235530972) (lf 15638257833) (lf 15638257833)) (node (lf 3490139) (lf 7969849224932702535736) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122887) (lf 918821194462494750) (lf 122887) (lf 122887)) (node (lf 11879620749) (lf 86867861782558) (lf 11879620749) (lf 11879620749)) (node (lf 122609439694991) (lf 125352379449434) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980549861) (lf 846764700808478740) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198828687) (lf 1135020364721520718) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 1144013269854765108) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 1022431474555158548) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249067261) (lf 990893083426488346) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171532435) (lf 95661135872028) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 117655797940278) (lf 8523341855) (lf 8523341855)) (node (lf 193520556769360) (lf 828759095103651888) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277113) (lf 17181687968) (lf 3277113) (lf 3277113))) (node (node (lf 122608365592719) (lf 1144031961552699420) (lf 122608365592719) (lf 122608365592719)) (node (lf 4899528773) (lf 113256140849230) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 846764700271607820) (lf 8389501029) (lf 8389501029)) (node (lf 3539303) (lf 140752388030520) (lf 3539303) (lf 3539303)))) (node (node (node (lf 79791760605869320014184452) (lf 95666571755566) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221927) (lf 7896017207143898185774) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1135032458745413732) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 1153024868632461332) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 117655797940231) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 8412670159695316156468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 124809334931478) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 140748629737510) (lf 3178765) (lf 3178765))) (node (node (lf 14563877015) (lf 963869282075574300) (lf 14563877015) (lf 14563877015)) (node (lf 175926021685304) (lf 1144039658134208566) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108474179749) (lf 1022431476971077688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 8560118003799113007142) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 1144040757645852700) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 963886874932985940) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 140752253452300) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 999917877283455038) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 86870478536732) (lf 140753059430504) (lf 548875)) (node (lf 127005338427555) (lf 1026907583170396190) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 1035944470581657684) (lf 121510062301387) (lf 121510062301387)) (node (lf 958515) (lf 990883187016384526) (lf 958515) (lf 958515))) (node (node (lf 2885902347) (lf 1026919680013271092) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 954858784957300782) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 124809469067276) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224719069) (lf 1153012774138593302) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 1144039658738401380) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1035926878395613236) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048106303450790821912) (lf 124808529707088) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277079) (lf 891816091050360892) (lf 3277079) (lf 3277079))) (node (node (lf 33537050976269) (lf 963882476215304220) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943860034904068) (lf 9298122895628379537484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8781695141208057757862) (lf 1022435875957178438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473751) (lf 1153029268558086192) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 117656804573212) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 7896161313535881281566) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 1026938370838528086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1108019663920054450) (lf 1153030365788028942) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 918813498284261508) (lf 138547391594550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 9298194936729743179822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 140752723230734) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304358953151) (lf 828750302701617178) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 810731505810817156) (lf 918821190502694940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 1144027563506122806) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913244372) (lf 140752723410980) (lf 16913244372) (lf 16913244372)) (node (lf 3309863) (lf 120959567921222) (lf 3309863) (lf 3309863))) (node (node (lf 88521357582479) (lf 963886874261880860) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217821732469624815622) (lf 954876377143345230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 127558584352872) (lf 893027) (lf 893027)) (node (lf 3408225) (lf 1153029269094957112) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1171591) (lf 86870479028254) (lf 1171591) (lf 1171591)) (node (lf 11812503692) (lf 1035914782559698974) (lf 11812503692) (lf 11812503692)) (node (lf 8781650092566125297862) (lf 139646433427546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443547829) (lf 120957017686036) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600842271574581174406) (lf 116557293027412) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002839869819446395028) (lf 918833288083767348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 122060555894810) (lf 3260675) (lf 3260675))) (node (node (lf 963857191877664902) (lf 963865983540641820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216607263) (lf 125351037190198) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022425978875985968) (lf 827491) (lf 827491)) (node (lf 3375425) (lf 990893084097576996) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104910) (lf 8053800988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436416069) (lf 1026933971449806926) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 122056529248268) (lf 8523735143) (lf 8523735143)) (node (lf 3285391) (lf 1153029269363392572) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646727) (lf 963865983540641799) (lf 1646727) (lf 1646727)) (node (lf 105015105872015) (lf 954858784151748654) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 1144052852273938552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 140752253517844) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879587985) (lf 8926462042) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 963869282746941492) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 124805308432410) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 936845490254381104) (lf 3326221) (lf 3326221))) (node (node (lf 12416458905) (lf 1035926877187244060) (lf 12416458905) (lf 12416458905)) (node (lf 1597507) (lf 138546787582006) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 120958627897400) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375437) (lf 999903582021468198) (lf 3375437) (lf 3375437))) (node (node (lf 10773132748219717271556) (lf 6641611579735509680158) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 9298122900026426048596) (lf 1663051) (lf 1663051)) (node (lf 17248936169) (lf 6124994650483552600078) (lf 17248936169) (lf 17248936169)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 95666571690012) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 7600977379558972555294) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849485) (lf 1144030862041350228) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 990888684574605326) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 98964099989511) (lf 10403045515) (lf 10403045515)) (node (lf 3691405331) (lf 9371900848231422787630) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530437) (lf 1022399588314824718) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754468896956) (lf 1153022669743390742) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1220629) (lf 1144040758115811430) (lf 1220629) (lf 1220629)) (node (lf 12819341467) (lf 9372080995515052818484) (lf 12819341467) (lf 12819341467)) (node (lf 977398781112287384) (lf 127558583844968) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3490077) (lf 1044938478381236284) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1035940071326973980) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1026932871938179148) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1022435876628267088) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 140752253747248) (lf 3211609) (lf 3211609)))) (node (node (node (lf 106501) (lf 9060483100) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 954849990474891294) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945547) (lf 1135024762164019286) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121131093) (lf 140752253468686) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863667727) (lf 139646432886791) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 927840484519755828) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1022407285298987028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310388959) (lf 936836693758705690) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 86867458637852) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 1026937269984591926) (lf 2072765) (lf 2072765)) (node (lf 122609976598687) (lf 1022421580158320678) (lf 122609976598687) (lf 122609976598687)) (node (lf 3375413) (lf 1044949473497514064) (lf 3375413) (lf 3375413))) (node (node (lf 122606352326799) (lf 1035944469373550620) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023044291) (lf 9298113889528636407886) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 1152999579327774732) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 1153030368606601272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 1035914784774340638) (lf 139271) (lf 139271)) (node (lf 34637904994343) (lf 1026907584512950302) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 1144039658134208608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 6789194534027151147028) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473615) (lf 116556286296071) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 927840485325258804) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1022413882503069718) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1044925284241702948) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 1035923578652311580) (lf 3825410071) (lf 3825410071)) (node (lf 140200551768223) (lf 125351037239350) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 124809469362224) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 990888686185218086) (lf 3522881) (lf 3522881))) (node (node (lf 88521290481808) (lf 126450683084828) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047094345) (lf 1144027563506270286) (lf 7047094345) (lf 7047094345)) (node (lf 8523735087) (lf 1153018271025725452) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 1153035866433257532) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646725) (lf 95666438078510) (lf 1646725) (lf 1646725)) (node (lf 1071961176731410574) (lf 1026916379263418414) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107619411) (lf 1022399588180606988) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 747685509140365334) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 126452763508832) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 98962489688116) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1022418280818081818) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 846777895753318456) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 112155286749212) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 927853679867445324) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 124809469427768) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457359) (lf 140752253665318) (lf 3457359) (lf 3457359))) (node (node (lf 15369281699) (lf 9371729702649489375262) (lf 15369281699) (lf 15369281699)) (node (lf 6107521091) (lf 1035944469373599828) (lf 6107521091) (lf 6107521091)) (node (lf 16040730801) (lf 792721504877281294) (lf 16040730801) (lf 16040730801)) (node (lf 3441021) (lf 999917877820325958) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 98965106622492) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 9298077834343338311710) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1135024762163773526) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 990893082621181966) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1144013270325116980) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 95663954804782) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 1022413881966198798) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 990896381692985366) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 138546787581959) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222563482) (lf 1135019264605519926) (lf 104466222563482) (lf 104466222563482)) (node (lf 119311240331416) (lf 1022418281489170468) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522847) (lf 1044939577892864062) (lf 3522847) (lf 3522847))) (node (node (lf 34636696838159) (lf 963883575726948380) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412634141899923931268) (lf 1144026463994642508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 124809335472216) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 7674692312553558081592) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 138547525812252) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 8412679154799943008286) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 126450683084890) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566517) (lf 720660612706942996) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370723245044590043142) (lf 963883578881130574) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702859493557) (lf 98962489393204) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 846758100450377748) (lf 1761367) (lf 1761367)) (node (lf 1153061708850118846) (lf 140748227035162) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517438318590189256710) (lf 86869471903772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309023) (lf 1144030862041055286) (lf 4228309023) (lf 4228309023)) (node (lf 122609909481630) (lf 1022435873809694758) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408183) (lf 140751985180760) (lf 3408183) (lf 3408183))) (node (node (lf 105014032031887) (lf 117654187327516) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 8486466157483194499150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 720658413146783756) (lf 1958115) (lf 1958115)) (node (lf 3506533) (lf 1153040264211398712) (lf 3506533) (lf 3506533)))) (node (node (node (lf 204817) (lf 1144001175697211422) (lf 204817) (lf 204817)) (node (lf 61026049777679) (lf 1144001175227400222) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 138546787582048) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 999900282278576148) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 117656804655190) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 9371873829932193398836) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631447) (lf 1022424877619511318) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 972868789715271718) (lf 3227913) (lf 3227913))) (node (node (lf 5973155865) (lf 98959670804508) (lf 5973155865) (lf 5973155865)) (node (lf 4228325425) (lf 139646433230902) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 1022420481854636088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509))) (node (node (lf 10805772432) (lf 125352379449372) (lf 10805772432) (lf 10805772432)) (node (lf 14564270279) (lf 1135020364117508174) (lf 14564270279) (lf 14564270279)) (node (lf 1958095) (lf 1153024868095590412) (lf 1958095) (lf 1958095)) (node (lf 3375481) (lf 140752388063292) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1384601) (lf 1144009971924451374) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 7896125293534955274286) (lf 3288719377) (lf 3288719377)) (node (lf 14295916691) (lf 1022408384273760268) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 855771900197453846) (lf 1024123) (lf 1024123))) (node (node (lf 3422773267) (lf 138547525812320) (lf 3422773267) (lf 3422773267)) (node (lf 3825639449) (lf 1144013269855060020) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769431) (lf 124805711134758) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 936849888300892216) (lf 3195157) (lf 3195157))) (node (node (lf 50029859659787) (lf 6040240156) (lf 50029859659787) (lf 50029859659787)) (node (lf 8338874188302428700867) (lf 954875277631717452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 140749837393976) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 7305739412282139934768) (lf 3244369) (lf 3244369))) (node (node (lf 8412526037914533249156) (lf 810734800788160542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 1026937269984690260) (lf 13758980235) (lf 13758980235)) (node (lf 17248690353) (lf 882793497424855054) (lf 17248690353) (lf 17248690353)) (node (lf 3359103) (lf 8560262142076933308496) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 140752254074968) (lf 155653)) (node (lf 88859811120682653817520134) (lf 954849988058726430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1026937271326900308) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753059315888) (lf 140748226936846) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1006739467) (lf 954862085975212084) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 9371873826633658515502) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 1022431474018287628) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088513050675347516) (lf 1044923084547358742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161191059) (lf 125352379449351) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 8486529193584326639668) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 124807321747518) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 140749837697080) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 138546787041308) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 963882476483821644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 124809335308356) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 1153024870511509552) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 116553869918213) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 927828392710619166) (lf 7046766629) (lf 7046766629)) (node (lf 990906280989720716) (lf 1135024762163822678) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 990896381156114446) (lf 1859795) (lf 1859795))) (node (node (lf 9887797112474236461060) (lf 8053506053) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 1135002771931267118) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 124809334865934) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 140752253534230) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99516071190675) (lf 783713199668314140) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074909) (lf 113256140750902) (lf 4094074909) (lf 4094074909)) (node (lf 139103053717709) (lf 1022435873675477028) (lf 139103053717709) (lf 139103053717709)) (node (lf 3211559) (lf 120959433703492) (lf 3211559) (lf 3211559))) (node (node (lf 88521357615247) (lf 113257751363612) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 1144026463994839116) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241481) (lf 127558584336488) (lf 15638241481) (lf 15638241481)) (node (lf 3539291) (lf 990896383974686776) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 927828393717252126) (lf 188423) (lf 188423)) (node (lf 12685025421) (lf 86869472395294) (lf 12685025421) (lf 12685025421)) (node (lf 131406606491847) (lf 1135033558256894042) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980549845) (lf 882793497827508244) (lf 16980549845) (lf 16980549845))) (node (node (lf 6420178585566483398790) (lf 116554675683333) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 7896125296833490157620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 124809334915092) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249059068) (lf 1153022670011826202) (lf 17249059068) (lf 17249059068))) (node (node (lf 711652314142883974) (lf 918829986595848220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307647519) (lf 1135024762163740726) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520556769360) (lf 1022418282294476848) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309881) (lf 140753058922600) (lf 3309881) (lf 3309881))) (node (node (lf 7010483411371519295630) (lf 6443188252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436416071) (lf 113257751461966) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 855771899526365196) (lf 7315693645) (lf 7315693645)) (node (lf 3260777) (lf 990896384243122236) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1187975) (lf 918829990421299246) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 810743596881182766) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448465) (lf 1144039658134372452) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 999906879348441108) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1135024762902249558) (lf 10805715085) (lf 10805715085)) (node (lf 93696104703966975552176150) (lf 954862085102796852) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 124809469149206) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 828759099197292592) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 98962086723612) (lf 10805780629) (lf 10805780629)) (node (lf 175926021685296) (lf 126451891093558) (lf 175926021685296) (lf 175926021685296)) (node (lf 134705543946405) (lf 972878681226281016) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260743) (lf 1153022670817132582) (lf 3260743) (lf 3260743))) (node (node (lf 1017911383462019235) (lf 138546787581980) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14564335817) (lf 8412679184486756958292) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 720657313769357326) (lf 17114718415) (lf 17114718415)) (node (lf 3506553) (lf 140752253861950) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 95660598853637) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 86869472100382) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 9298194957620464107604) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1153012773601722382) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 1026919677798285319) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 8412670156396781273134) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1044959917515800588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013756563) (lf 126452763656294) (lf 12013756563) (lf 12013756563)) (node (lf 12416516248) (lf 9371981916323250487348) (lf 12416516248) (lf 12416516248)) (node (lf 103972048137830297584074776) (lf 124809066578008) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293463) (lf 936852087324147772) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 112156226453532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 9371909871923351961676) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 124809335324742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 1153030368069730352) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 8926216220) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 954849988461625374) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 9298185951520720978006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007157) (lf 990910674807488526) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 138547525812278) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 1135002771931463726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 1022399588717477908) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358887647) (lf 846764701211131930) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 954846693886673028) (lf 927828389891653660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423205656064065564) (lf 963886874261880886) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 16913244364) (lf 1022413883576811558) (lf 16913244364) (lf 16913244364)) (node (lf 3457327) (lf 122059079548998) (lf 3457327) (lf 3457327))) (node (node (lf 105014166282391) (lf 116554273030172) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821735768226848774) (lf 8412670173988967317582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 17181728990) (lf 893003) (lf 893003)) (node (lf 3440993) (lf 7969885253729721565240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 86870479077406) (lf 1237127) (lf 1237127)) (node (lf 12617908364) (lf 86869472444446) (lf 12617908364) (lf 12617908364)) (node (lf 8781587041621250719886) (lf 1144052852273938522) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443416757) (lf 122056529313812) (lf 16443416757) (lf 16443416757))) (node (node (lf 7600842271574514024582) (lf 1026937269984591879) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857884217955877012) (lf 9298077846437966217268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 124805308399638) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326211) (lf 140752253567002) (lf 3326211) (lf 3326211))) (node (node (lf 963857191810515078) (lf 95663551791132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 8053801014) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 1022431476434206768) (lf 843875) (lf 843875)) (node (lf 3408193) (lf 1153024869706203172) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627843072142) (lf 138546787336220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973286981) (lf 1035941170838765646) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 140748226920460) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 990900782289698876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187973) (lf 95666437832750) (lf 1187973) (lf 1187973)) (node (lf 855780697969049742) (lf 963865983540707374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1728595) (lf 15235022971) (lf 1728595) (lf 1728595)) (node (lf 139654554501334) (lf 140752387735572) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14027071633) (lf 138547525812314) (lf 14027071633) (lf 14027071633)) (node (lf 3825655861) (lf 963869284357554228) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1022407285701640218) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 120958091526192) (lf 3162383) (lf 3162383))) (node (node (lf 14563942553) (lf 98964099989532) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 139646433427510) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 124809335210040) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 1153025969352065062) (lf 3457357) (lf 3457357))) (node (node (lf 10773348921001831055364) (lf 7822203200455068467230) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 9371909876321398472788) (lf 5302231115) (lf 5302231115)) (node (lf 16040927409) (lf 1153003977508569102) (lf 16040927409) (lf 16040927409)) (node (lf 3375485) (lf 8560262135479863541828) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 98959536390149) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 7896125284738862252062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 9372081013107238862932) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 1153018271159943182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 98965107179572) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 963865984212058158) (lf 1482931) (lf 1482931)) (node (lf 119311307530389) (lf 1022401787338113038) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153060609204125884) (lf 990895282181341206) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 29139004465171) (lf 1144040758250029158) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685041819) (lf 963882476215304246) (lf 12685041819) (lf 12685041819)) (node (lf 119311374647448) (lf 17181728928) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522845) (lf 140750106132540) (lf 3522845) (lf 3522845))) (node (node (lf 17044242358287) (lf 112158239719452) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377215173) (lf 1035940071327137868) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 124809335406672) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227993) (lf 140752387964976) (lf 3227993) (lf 3227993)))) (node (node (node (lf 172037) (lf 125353386082332) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 9298113863140357341214) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 1144031961552978006) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131061) (lf 140752387686414) (lf 8121131061) (lf 8121131061))) (node (node (lf 81604190059559036492267526) (lf 139647037456438) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 954862082686631988) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1022408384810631188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310257855) (lf 120957017735194) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47830836387863) (lf 86867861291036) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1035944469373550646) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579551) (lf 1022424878693253158) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391797) (lf 120960775880792) (lf 3391797) (lf 3391797))) (node (node (lf 122608365609119) (lf 116556286296092) (lf 122608365609119) (lf 122608365609119)) (node (lf 127008023109831) (lf 9371900865823608832078) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 720657313635139596) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 990910677626060856) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204807) (lf 86870479274014) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 9298185920734395400222) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 126451891093600) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1153018271562596372) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957263) (lf 1144030862041055237) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 927840485727911988) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1022418280549646358) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 828753601639153702) (lf 3383707) (lf 3383707))) (node (node (lf 5972893719) (lf 95665565057052) (lf 5972893719) (lf 5972893719)) (node (lf 139650795946142) (lf 126450683084854) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567))) (node (node (lf 10805821592) (lf 8053850140) (lf 10805821592) (lf 10805821592)) (node (lf 7047159881) (lf 1026933972792016974) (lf 7047159881) (lf 7047159881)) (node (lf 7449731119) (lf 990893082486964236) (lf 7449731119) (lf 7449731119)) (node (lf 3506547) (lf 990910677894496316) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253521) (lf 1135002772535476270) (lf 1253521) (lf 1253521)) (node (lf 1071961176664227982) (lf 95665565122606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107586579) (lf 1022401787203895308) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164280) (lf 792721505414152214) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812111379) (lf 8926462048) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 1026919677798596660) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348821) (lf 1022421579353014298) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 855785095008075832) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 113254932594716) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 927853681478058060) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490127) (lf 140752387883046) (lf 3490127) (lf 3490127))) (node (node (lf 125906229436579) (lf 810734797969588254) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 116556286345300) (lf 6107521035) (lf 6107521035)) (node (lf 17248886993) (lf 828750301896310798) (lf 17248886993) (lf 17248886993)) (node (lf 3473789) (lf 122060556255302) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 8925921308) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 7822347315643144585246) (lf 3825541159) (lf 3825541159)) (node (lf 990906280989769924) (lf 1144031961552732246) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 999900281875922958) (lf 2007219) (lf 2007219))) (node (node (lf 42333143965709) (lf 1144013270459334708) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466515) (lf 95665565417518) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 1022418280012775438) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884832141422) (lf 999903580947726358) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 83417800140907063963435012) (lf 138547525812344) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12752224410) (lf 1144026463994478646) (lf 12752224410) (lf 12752224410)) (node (lf 1558312547387064394) (lf 1022420480512458788) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178789) (lf 140750240350270) (lf 3178789) (lf 3178789))) (node (node (lf 1288063580369010710) (lf 113255738097692) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8412670170696942895236) (lf 1026932873280389196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757367775272) (lf 124809469689944) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391835) (lf 990895284463042616) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1220741) (lf 139647037456412) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 8486466131094915432478) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 8053850202) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852564565) (lf 747685509006147604) (lf 7852564565) (lf 7852564565))) (node (node (lf 113810124972175) (lf 963883579015348302) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 1026919677798301748) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1022420479438716948) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061708849987774) (lf 6789194537325686030362) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517546404981246148614) (lf 1134993975837704220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 117653784674358) (lf 8523341879) (lf 8523341879)) (node (lf 139652943757470) (lf 124809469280294) (lf 139652943757470) (lf 139652943757470)) (node (lf 3424567) (lf 14899970208) (lf 3424567) (lf 3424567))) (node (node (lf 122606218076303) (lf 1035945568885194780) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093574) (lf 963883578008715342) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 720660612170072076) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 122060556140600) (lf 3359079) (lf 3359079)))) (node (node (node (lf 335889) (lf 1144001175831429150) (lf 335889) (lf 335889)) (node (lf 91277957943850287122137102) (lf 9372080983420424912926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395921) (lf 139646433427552) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800663) (lf 1153022669609173012) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 1026938371710943318) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 7896161325630509187124) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 120957420437542) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 918833285130780700) (lf 10268893333) (lf 10268893333)) (node (lf 4094107697) (lf 1035953265466703926) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 1022421581366280248) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 7674674288259443916838) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 1144039658134208540) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1144027563506466894) (lf 15638012103) (lf 15638012103)) (node (lf 1958063) (lf 990906276626694156) (lf 1958063) (lf 1958063)) (node (lf 3408249) (lf 1153049060572987452) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646745) (lf 98964972421172) (lf 1646745) (lf 1646745)) (node (lf 1369121227842846736) (lf 918829987938271278) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 882793497961725974) (lf 1040507) (lf 1040507))) (node (node (lf 5570256915) (lf 139646903238752) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 1026919677798645812) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332425) (lf 124806382223408) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 972878685319921720) (lf 3227925) (lf 3227925))) (node (node (lf 10404098780955983101962) (lf 6442893340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 124809335242812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 7674674293757002055728) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 810734802398773278) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 1035944469373648980) (lf 13893198019) (lf 13893198019)) (node (lf 140753462165712) (lf 936836692953399310) (lf 140753462165712) (lf 140753462165712)) (node (lf 3383707) (lf 1044956073788506192) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 17181688028) (lf 155659)) (node (lf 88859811120685952419553286) (lf 963857187447685150) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386436) (lf 9298185950421209350228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974965) (lf 990882087504740366) (lf 974965) (lf 974965))) (node (node (lf 1812045835) (lf 963869285364187188) (lf 1812045835) (lf 1812045835)) (node (lf 1450153) (lf 7896161322331974303790) (lf 1450153) (lf 1450153)) (node (lf 46734814781461) (lf 1022435872064864268) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065756220) (lf 140748227002390) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10403111059) (lf 1135032459349426276) (lf 10403111059) (lf 10403111059)) (node (lf 12416614568) (lf 1026919679140855860) (lf 12416614568) (lf 12416614568)) (node (lf 66526963769369) (lf 124807724400708) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 855787294031331388) (lf 3211543) (lf 3211543))) (node (node (lf 33537051025429) (lf 139646432886812) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 963882476886474828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 124809469526084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 990896383437815856) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 116553869918215) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9298086841542593069086) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1144031961552781398) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1153025967741452302) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 8926462006) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 1144009971320225838) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 124809469083662) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358953199) (lf 140752387751958) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136283283) (lf 810734797835190300) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 113257751363638) (lf 8389107765) (lf 8389107765)) (node (lf 138553297895628) (lf 124809335046180) (lf 138553297895628) (lf 138553297895628)) (node (lf 3227943) (lf 140750643003460) (lf 3227943) (lf 3227943))) (node (node (lf 105014166282395) (lf 1135020364117164060) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 17181671523) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3318163) (lf 999903583229427768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 954849991347306526) (lf 319495) (lf 319495)) (node (lf 12684927117) (lf 1134993975838195742) (lf 12684927117) (lf 12684927117)) (node (lf 122609439662223) (lf 1144040757645852762) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980549813) (lf 936836693356052500) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600770206283894702214) (lf 116557158809684) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424759972) (lf 918833286070501428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 1044959918052671508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 1153024869035114522) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 927837185984806940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216672815) (lf 1144031961552699446) (lf 69823216672815) (lf 69823216672815)) (node (lf 23623114840) (lf 1022421580829409328) (lf 23623114840) (lf 23623114840)) (node (lf 3277117) (lf 6789149506826970382372) (lf 3277117) (lf 3277117))) (node (node (lf 8191075032088930599054) (lf 125351037190172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973286983) (lf 1135020364117262414) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 936836692819181580) (lf 8389501005) (lf 8389501005)) (node (lf 3309929) (lf 1153025970828460092) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253511) (lf 927837189676056622) (lf 1253511) (lf 1253511)) (node (lf 131404458762415) (lf 810743598491795502) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432137) (lf 1135033558257041510) (lf 14027432137) (lf 14027432137)) (node (lf 17114783975) (lf 990906277163565076) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1144031962157006934) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407757334) (lf 9371900851529957670964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1044959918186889238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 846773497706807344) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 98962489376796) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 1135033558256894006) (lf 175926021652528) (lf 175926021652528)) (node (lf 1099005867797004484) (lf 1022435875017654328) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293511) (lf 1153024869840420902) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 139646433427484) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 8486466160781729382484) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 1153002877996924942) (lf 17114718383) (lf 17114718383)) (node (lf 3539321) (lf 140752388079678) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 95666437472284) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 1134993975837900830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849541) (lf 9371981933915436531796) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 6789194530728616263694) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 1035926879268028468) (lf 10403029131) (lf 10403029131)) (node (lf 3557187603) (lf 954858786567913518) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 140752723214348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224522429) (lf 6936804516513626652694) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161240211) (lf 1135033558861054054) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 1135006070466347060) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764553) (lf 15235514528) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326231) (lf 120958896832572) (lf 3326231) (lf 3326231))) (node (node (lf 1279055281468424212) (lf 112156629106716) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125907840311491) (lf 112156629221452) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 124809469542470) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 1153035865627951152) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 9060433948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 954849988864278558) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 1035945570093285462) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389599349) (lf 999917874062229518) (lf 8389599349) (lf 8389599349))) (node (node (lf 25840603766799) (lf 139646432886789) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 1144009971320422446) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1022401787740766228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358887615) (lf 855771900465889306) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 954862087049461892) (lf 954849988058529820) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548469) (lf 116554273030198) (lf 1548469) (lf 1548469)) (node (lf 138553297895628) (lf 1022418281623388198) (lf 138553297895628) (lf 138553297895628)) (node (lf 3244337) (lf 972891879459455056) (lf 3244337) (lf 3244337))) (node (node (lf 122606352326807) (lf 116554675683356) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023060679) (lf 8486457150283939741774) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 140753059471464) (lf 909411) (lf 909411)) (node (lf 3473761) (lf 990900782021263416) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 1026907585385365534) (lf 1368199) (lf 1368199)) (node (lf 12617810060) (lf 1134993975838244894) (lf 12617810060) (lf 12617810060)) (node (lf 8781650092566125297806) (lf 125352379449440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135041811574325428) (lf 1044923084413141012) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1187857) (lf 1035944471454072916) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9371864822732938641460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 1022407285433204758) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 747687708834709540) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 95663954444316) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 138546787336246) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1022435874480783408) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 1044956070835716132) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140077751713934) (lf 139646433181724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047028805) (lf 113257751511118) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 990882087370522636) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 999907981544439868) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253509) (lf 95666572099630) (lf 1253509) (lf 1253509)) (node (lf 1071961176731410598) (lf 95663551856686) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 1022395190134030348) (lf 5839167571) (lf 5839167571)) (node (lf 66528306077753) (lf 720660612841160726) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14027202705) (lf 125353251864672) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 9298122882434240004148) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 1022408385213284378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 122057603153968) (lf 3211535) (lf 3211535))) (node (node (lf 14564139161) (lf 1135006070465789980) (lf 14564139161) (lf 14564139161)) (node (lf 5033730115) (lf 1144052852273938486) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 120958628094008) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 990910676418101286) (lf 3490125) (lf 3490125))) (node (node (lf 10773348927599102173188) (lf 783713203023888414) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6107537483) (lf 116554675732564) (lf 6107537483) (lf 6107537483)) (node (lf 17248936145) (lf 720660612304289806) (lf 17248936145) (lf 17248936145)) (node (lf 3391869) (lf 122060556238916) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 98964972404764) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 918821191845249054) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 117654187360342) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 6936804512115580141582) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 963865985822670894) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785989) (lf 124805308334094) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754468700348) (lf 1153024868766679062) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 46731190509587) (lf 138546787581957) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819259547) (lf 112156629106742) (lf 12819259547) (lf 12819259547)) (node (lf 977398781112287384) (lf 1022408385884373028) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3359007) (lf 120959031050302) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870935) (lf 1144026463994478620) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377247941) (lf 112158239883340) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 124809469624400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277145) (lf 1153049059767681072) (lf 3277145) (lf 3277145)))) (node (node (node (lf 303109) (lf 126452897726492) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 9371900839435329765406) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 9372081014206750490710) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566565) (lf 1153049057485979662) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370651179753903570950) (lf 963882479503720524) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447589) (lf 963869282075590708) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1022413882368851988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 122056529362970) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832447049751) (lf 1026907583170199580) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 116556286296118) (lf 1564735) (lf 1564735)) (node (lf 140202699514015) (lf 1022425978204897318) (lf 140202699514015) (lf 140202699514015)) (node (lf 3424565) (lf 122060287508568) (lf 3424565) (lf 3424565))) (node (node (lf 105014032031895) (lf 1144030862041055260) (lf 105014032031895) (lf 105014032031895)) (node (lf 7896134315035445444742) (lf 963883576398102606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 6051198665889813790732) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 999917876880801848) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335879) (lf 1134993976442454046) (lf 335879) (lf 335879)) (node (lf 34637904994319) (lf 9298194927933650157598) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 1135033558256894048) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 1144030862041055239) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 927840487338524724) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1022420479572934678) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 846768000148668454) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 1135002771930857500) (lf 3825410069) (lf 3825410069)) (node (lf 4228358201) (lf 8053850166) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1153018272770555942) (lf 3195205) (lf 3195205))) (node (node (lf 10805821584) (lf 138546787385372) (lf 10805821584) (lf 10805821584)) (node (lf 13490512069) (lf 1035941172046774350) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 999900281741705228) (lf 1958119) (lf 1958119)) (node (lf 3539315) (lf 1153040264479834172) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384593) (lf 1135002772669693998) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 1135002771930923054) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 124805308317708) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466033208) (lf 828750302433181718) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422724115) (lf 8053850119) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 98964100300852) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 124809334964250) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 882806692772347960) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 116553870131228) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 7896161338824648720460) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 140749837197368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 6936804530807277813808) (lf 3178833) (lf 3178833))) (node (node (lf 12148088997) (lf 7600869293167915466782) (lf 12148088997) (lf 12148088997)) (node (lf 13893214411) (lf 1135023662652145748) (lf 13893214411) (lf 13893214411)) (node (lf 17248886961) (lf 846764700405825550) (lf 17248886961) (lf 17248886961)) (node (lf 3506557) (lf 140752253927494) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 9060139036) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 7896134291938117009438) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 1026938369496318038) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 1153022669206519822) (lf 2023651) (lf 2023651))) (node (node (lf 9887580933094851559428) (lf 112159112134710) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482805) (lf 1144009971320176686) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 1022421578547707918) (lf 134705007239381) (lf 134705007239381)) (node (lf 14093884496544902529086) (lf 1153025968278323222) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 139646903238776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12617924762) (lf 954876376337989686) (lf 12617924762) (lf 12617924762)) (node (lf 1558312547387064346) (lf 1022421580024102948) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3195173) (lf 891820489096872004) (lf 3195173) (lf 3195173))) (node (node (lf 1288063580369010702) (lf 113256140750876) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8412670172895966150788) (lf 1035940072535146572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 1044959922616074328) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 999902483717783608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1351813) (lf 810734803405406238) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 963857189729648670) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 138546787385434) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 792721505279934484) (lf 7852564533) (lf 7852564533))) (node (node (lf 113811198713999) (lf 1026933973664432206) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 98964100005940) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1022421578950361108) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061708313116862) (lf 1153018271965249562) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 118207768879251) (lf 1144001175226662940) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243487) (lf 117654187327542) (lf 4228243487) (lf 4228243487)) (node (lf 139652943691934) (lf 1044959919260631078) (lf 139652943691934) (lf 139652943691934)) (node (lf 3473719) (lf 127558114082920) (lf 3473719) (lf 3473719))) (node (node (lf 122608365592731) (lf 117655797940252) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 792721504743063564) (lf 1859787) (lf 1859787)) (node (lf 3424615) (lf 1044956072177893432) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598033) (lf 810743599364210734) (lf 598033) (lf 598033)) (node (lf 105015240155303) (lf 810743594062610478) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 1144052852273938528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 990895282047123476) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715087) (lf 1035945570965700694) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 954862083089530932) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1022431474689376278) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 122056932065318) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 927840484519739420) (lf 10805780631) (lf 10805780631)) (node (lf 1441185969646010416) (lf 125352379449398) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076771388835266596) (lf 1022424879901212728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 7969822193439333613606) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 126451891093532) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 9372081009808703979598) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 999917873928011788) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 999907981678657598) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646761) (lf 98965106638900) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 918829989548884014) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 1022418279878557708) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 972865490509299734) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 139647037456480) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 98964100350004) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769429) (lf 101165807984696) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 120958628397112) (lf 3277077) (lf 3277077))) (node (node (lf 10671579283) (lf 125351036895260) (lf 10671579283) (lf 10671579283)) (node (lf 55531042021443) (lf 8486457149184428113996) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 140752723623998) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 990893084902883376) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 9297969747952281223198) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 116556286394452) (lf 13893197963) (lf 13893197963)) (node (lf 140753462165680) (lf 120957017636878) (lf 140753462165680) (lf 140753462165680)) (node (lf 3408255) (lf 140752254009424) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286731) (lf 8926461959) (lf 140753059414120) (lf 286731)) (node (lf 127004935774371) (lf 86867861487646) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 9371972926716181774420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958547) (lf 1153011674090078222) (lf 958547) (lf 958547))) (node (node (lf 1812062219) (lf 98964972716084) (lf 1812062219) (lf 1812062219)) (node (lf 1450129) (lf 954858784554647598) (lf 1450129) (lf 1450129)) (node (lf 48933972254741) (lf 124809334849548) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065690684) (lf 990883187553255446) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013723795) (lf 1144039658604183652) (lf 12013723795) (lf 12013723795)) (node (lf 12416614552) (lf 9371972909123995729972) (lf 12416614552) (lf 12416614552)) (node (lf 103971162662587912732344344) (lf 124807858618438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227927) (lf 882808891795603516) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025421) (lf 954875276826345500) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115941660810297348) (lf 963882478497087564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 140752723673156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 1153025970023153712) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 116557292929052) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 9371873817837565493278) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 8486529212276024311894) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691))) (node (node (lf 13758505101) (lf 8053506055) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 1026916380605972526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1044959917650018318) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358953183) (lf 792721505682587674) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 117110136316053) (lf 86865042718748) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107741) (lf 1135020364117164086) (lf 8389107741) (lf 8389107741)) (node (lf 14832795852) (lf 1044959919126413348) (lf 14832795852) (lf 14832795852)) (node (lf 3260711) (lf 936857584882286662) (lf 3260711) (lf 3260711))) (node (node (lf 122606352326811) (lf 1144027563506122780) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217785703672605851654) (lf 954876376740692046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 17181728988) (lf 909421) (lf 909421)) (node (lf 3375457) (lf 1153025970560024632) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 963857190736281630) (lf 581639) (lf 581639)) (node (lf 12617908388) (lf 1026907583170740254) (lf 12617908388) (lf 12617908388)) (node (lf 131406606491791) (lf 138546787582042) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443547861) (lf 972865490375082004) (lf 16443547861) (lf 16443547861))) (node (node (lf 7600842263877932630150) (lf 116554675683335) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 918833286473154612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110882003) (lf 140752723279892) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195139) (lf 990906277566218266) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 954858784151683100) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216672799) (lf 6443188278) (lf 69823216672799) (lf 69823216672799)) (node (lf 23623114832) (lf 1022424879364341808) (lf 23623114832) (lf 23623114832)) (node (lf 3350935) (lf 1153018272636338212) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 126450683035676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 1144027563506221134) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 120957017620492) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 990899682778054716) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384583) (lf 954858787440328750) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 9371756733043346669614) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 9372081023002843512934) (lf 14027432081) (lf 14027432081)) (node (lf 17114783959) (lf 122060555845652) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940557) (lf 9060483162) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 963869282344288308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 140752723296278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 855780696961564720) (lf 3260685) (lf 3260685))) (node (node (lf 14563877013) (lf 1026919677798285340) (lf 14563877013) (lf 14563877013)) (node (lf 175925887434800) (lf 1144040757645852726) (lf 175925887434800) (lf 175925887434800)) (node (lf 1099005867797004452) (lf 972878682836893752) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 990896382766727206) (lf 3342663) (lf 3342663))) (node (node (lf 55528894308389) (lf 1144052852273938460) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143177) (lf 963886876543598676) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 720658413281001486) (lf 16040714415) (lf 16040714415)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95660598853639) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1144001175226859550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1135023662652391508) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 98964972961844) (lf 13624254603) (lf 13624254603)) (node (lf 3691405347) (lf 9298113871936450363438) (lf 3691405347) (lf 3691405347)) (node (lf 121510599237843) (lf 1022398488803180558) (lf 121510599237843) (lf 121510599237843)) (node (lf 140754468896988) (lf 990893083158052886) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 7748434236364146507923) (lf 1135033558995271782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341491) (lf 1144013269855305780) (lf 12819341491) (lf 12819341491)) (node (lf 119311374647496) (lf 15235530912) (lf 119311374647496) (lf 119311374647496)) (node (lf 3277083) (lf 122058408460348) (lf 3277083) (lf 3277083))) (node (node (lf 1279055281468424204) (lf 1026932871938015260) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125908377182403) (lf 112158239834188) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1044959921408114758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 1153040263674527792) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 8926265372) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 8412670147600688250910) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 9298194958719975735382) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131109) (lf 1153040261392826382) (lf 8121131109) (lf 8121131109))) (node (node (lf 43433863553039) (lf 139646903238710) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740181) (lf 9372080992216517935150) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 124805308383252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304358756543) (lf 891800697484918810) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 954862087250813060) (lf 963857187447488540) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980091061) (lf 116554675683382) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 1022420480646676518) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 120960239009872) (lf 3309873) (lf 3309873))) (node (node (lf 105014166282383) (lf 1026937269984591900) (lf 105014166282383) (lf 105014166282383)) (node (lf 118211393151171) (lf 954876378753957966) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 720654015100207116) (lf 909387) (lf 909387)) (node (lf 3490145) (lf 999907981276004408) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 1026907585519583262) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1144001175227203614) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1135032458745249888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 140748226986004) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 116557159006292) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 7896134304032744914996) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 828752502127525924) (lf 3514795) (lf 3514795))) (node (node (lf 1677910037) (lf 1026916379263352860) (lf 1677910037) (lf 1677910037)) (node (lf 17114325151) (lf 139646433181750) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 124809335144496) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 6789194543922755797030) (lf 3506497) (lf 3506497))) (node (node (lf 88521290481808) (lf 125351037239324) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973352521) (lf 1135020364117311566) (lf 5973352521) (lf 5973352521)) (node (lf 8523735119) (lf 6789149493632830849036) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 1153030368875036732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384581) (lf 1026916381478387758) (lf 1384581) (lf 1384581)) (node (lf 1071953480082833550) (lf 95663954509870) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107603027) (lf 1022398488668962828) (lf 6107603027) (lf 6107603027)) (node (lf 66527500640313) (lf 738678309885607958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 125353386082400) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9371909858729212428340) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 1022413882771505178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 140749300826160) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576596) (lf 1144013269854748700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 7896134317226884448332) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 122058139525176) (lf 1892455) (lf 1892455)) (node (lf 3440975) (lf 999917875672842278) (lf 3440975) (lf 3440975))) (node (node (lf 12148056227) (lf 783713204634501150) (lf 12148056227) (lf 12148056227)) (node (lf 6107553867) (lf 1026937269984641108) (lf 6107553867) (lf 6107553867)) (node (lf 17248936113) (lf 738678309348737038) (lf 17248936113) (lf 17248936113)) (node (lf 3416479) (lf 990910678565584966) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 98959536390151) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 918821193455861790) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 117655797973078) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 7010591488410552565774) (lf 2007267) (lf 2007267))) (node (node (lf 909811796654784651) (lf 1135006071204577332) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12148170899) (lf 9371909855430677545006) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785941) (lf 1022408384407977998) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104597278908) (lf 7969849206241004863510) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 29139004497941) (lf 138547391594616) (lf 29139004497941) (lf 29139004497941)) (node (lf 12752224434) (lf 112158239719478) (lf 12752224434) (lf 12752224434)) (node (lf 119311374549144) (lf 1022413883442593828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490079) (lf 122058542678078) (lf 3490079) (lf 3490079))) (node (node (lf 34636696870927) (lf 954876376337989660) (lf 34636696870927) (lf 34636696870927)) (node (lf 7822338331541218279556) (lf 1135019264605683788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1044959922079203408) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342681) (lf 7010609525898806263864) (lf 3342681) (lf 3342681)))) (node (node (node (lf 565253) (lf 9060679708) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 963857188119035934) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 125351037239386) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566549) (lf 720658413683654676) (lf 8389566549) (lf 8389566549))) (node (node (lf 81605370723237347941498886) (lf 112159112495180) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 98962086740020) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 1022418280415428628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153061708850118878) (lf 1044923084815794202) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84022336846697872777953286) (lf 1035914782559158300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309039) (lf 1135023662652096566) (lf 4228309039) (lf 4228309039)) (node (lf 139652943757518) (lf 1022431475763118118) (lf 139652943757518) (lf 139652943757518)) (node (lf 3522869) (lf 1044953871544025176) (lf 3522869) (lf 3522869))) (node (node (lf 122606218076311) (lf 117653784674332) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486430125394151096454) (lf 8412679181188222074958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 7231790286609372577804) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 8560262128882793775160) (lf 3457381) (lf 3457381)))) (node (node (node (lf 598023) (lf 1134993976576671774) (lf 598023) (lf 598023)) (node (lf 34637770711055) (lf 1134993975838441502) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412305) (lf 1144040757645852768) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 990893083023835156) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 117656670388310) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 9298086853637220974644) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 1022421579084578838) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 936839992696242214) (lf 3211529) (lf 3211529))) (node (node (lf 5972893717) (lf 1144009971319816220) (lf 5972893717) (lf 5972893717)) (node (lf 4228358193) (lf 138546787385398) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 846777891659677752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 6936804525309719674918) (lf 3227973) (lf 3227973))) (node (node (lf 88521290481808) (lf 139646433230876) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399367) (lf 9371981930616901648462) (lf 14027399367) (lf 14027399367)) (node (lf 2089199) (lf 1153022669072302092) (lf 2089199) (lf 2089199)) (node (lf 3252619) (lf 140752253845564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646737) (lf 1144009971790233646) (lf 1646737) (lf 1646737)) (node (lf 3288719401) (lf 1144009971319881774) (lf 3288719401) (lf 3288719401)) (node (lf 14295916739) (lf 1022407284762116108) (lf 14295916739) (lf 14295916739)) (node (lf 13872496542763149099064) (lf 846764700942696470) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127763) (lf 9060679776) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 1135006070466101300) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348809) (lf 124805576917028) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178773) (lf 891813892027105336) (lf 3178773) (lf 3178773))) (node (node (lf 50029859659795) (lf 117653515976732) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161633475) (lf 954875277229064268) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 140752723574840) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211601) (lf 7231952435987167510576) (lf 3211601) (lf 3211601))) (node (node (lf 15369412773) (lf 7896017198347805163550) (lf 15369412773) (lf 15369412773)) (node (lf 13758980291) (lf 1144030862041104468) (lf 13758980291) (lf 13758980291)) (node (lf 15638077617) (lf 855771899660582926) (lf 15638077617) (lf 15638077617)) (node (lf 3539325) (lf 140752388145222) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597575) (lf 112159246352412) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 927828390697353246) (lf 3288670245) (lf 3288670245)) (node (lf 990906280989769868) (lf 1035945568885276758) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 999902480899211278) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 116557158711350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286629) (lf 1035923578652721198) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237781) (lf 1022425976594284558) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884832141374) (lf 990910675344359446) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 83418980840614172431630340) (lf 1144052852743716988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12752142490) (lf 963883575726948406) (lf 12752142490) (lf 12752142490)) (node (lf 1558312547386998810) (lf 1022425978070679588) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309861) (lf 936856485370658884) (lf 3309861) (lf 3309861))) (node (node (lf 1288063580368977934) (lf 1026933971449659420) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670172896167501956) (lf 9298194953222417596492) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 140752723837016) (lf 15638257865) (lf 15638257865)) (node (lf 3473755) (lf 1153024871048380472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1613957) (lf 86870478733342) (lf 1613957) (lf 1613957)) (node (lf 12685025445) (lf 9298122870339612098590) (lf 12685025445) (lf 12685025445)) (node (lf 122609439695047) (lf 139646433230938) (lf 122609439695047) (lf 122609439695047)) (node (lf 7852433461) (lf 828750302298963988) (lf 7852433461) (lf 7852433461))) (node (node (lf 113810124955787) (lf 113258624122958) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025301) (lf 1135006070465806388) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1022425976996937748) (lf 65426915254295) (lf 65426915254295)) (node (lf 1148553160883421374) (lf 7969822186842263846938) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 118208171548823) (lf 810743593928343580) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 1035945568885194806) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915261587614) (lf 140752723427366) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3522871) (lf 17181671584) (lf 3522871) (lf 3522871))) (node (node (lf 122608365592727) (lf 1135024762163740700) (lf 122608365592727) (lf 122608365592727)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 15973761226) (lf 828750301762093068) (lf 15973761226) (lf 15973761226)) (node (lf 3457383) (lf 140752253812792) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598057) (lf 95666437537838) (lf 598057) (lf 598057)) (node (lf 97318524477583) (lf 7822230230848925761582) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 9371981942711529554020) (lf 14027448525) (lf 14027448525)) (node (lf 7986798679) (lf 999902481301864468) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 1035945571099918422) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 954862083492184116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1022435872735952918) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 1044926383753330726) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 954862082686615580) (lf 12416393367) (lf 12416393367)) (node (lf 1441185969646010416) (lf 1135032458745249846) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644005) (lf 1022425979412856888) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211591) (lf 990893084231794726) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 1135033558256893980) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 963886874530332756) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 122060555780108) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 990910678028714046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379454317793767374980) (lf 918833288956182580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450159) (lf 7822347324439237607470) (lf 1450159) (lf 1450159)) (node (lf 963886882651390098) (lf 1022421578413490188) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2072701) (lf 120957017702422) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1035953267547095140) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1135006070466150452) (lf 8120639513) (lf 8120639513)) (node (lf 53332287332377) (lf 124806919094328) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293461) (lf 122058140024888) (lf 3293461) (lf 3293461))) (node (node (lf 10671579275) (lf 126450682740764) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 954875279242330188) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1022425980218163268) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 8560118009296671146032) (lf 3424597) (lf 3424597))) (node (node (lf 88858040197222780681601030) (lf 9371756724247253647390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 1135023662652194900) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130857454665904) (lf 122056529264654) (lf 130857454665904) (lf 130857454665904)) (node (lf 3441023) (lf 122060556402776) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p34559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b6238851c8ee31f2c3b8516b9b82060c75551698fee1b441af50c18cf2430434144c9899218a28b3c73d22c1459601c803d22c709fc124516185160bac16f514ba29601828afc263063d4576030914b01453d662eb86b89e8b00f401f8f451ec2155c7ac515b8baa161a8acc5332211455e01e803f1d9e1ef678085571de91dbe3de87df0edd1ede3e587b6a2ab010405a8349016d454e2e485728db31f5c36c80608ef31de4030471d80c21c740f447b58f6a1f7c3f8425d84ba08328a8c78f0e071f9c381514f8f7e1e7a3e7c7ef0f9e184a45dc427097a22ea8a6c7910df31fa437c514b8dc61b5a379c72f0f4a1bca8a4c0f10271451e0b08142a28b0b843ff873b8fbe1cea8a1c63d0fa31f7c3e886128e671fbc39947938fae1e4a375c7e70dd51dde3bb86e38fd21b8a8a0c0e900fd23be47688ef00fd1c7638e86d68db7018436d87948ef31b643eb8778a27f0a74181513d809209ca484c907121201fa89dc74906bd44e60b6807ea26f09fc89ac5db04e112de80986370b561a02257c4af0c3212da899c3271e1944c614d8299214142d62f290b4a25f19942ee86b8a06f151c3ccd0370f3144b607481d6a2571f1c35c47878fbe1e1a3b9c7b10ee51cf639e87bf8f961efa894c7a90a89449e238851aa24b069c0e951238d22448630d8316a23f189418b511d8d1a0c6a874c7ef0f5142062a59080a1b34364874511b8cb2172434d50e98cf643a288cc0df0189445e1d18572a12f1ebc84b511584720c32889c45f089544461fa841aa21f1b6c03047438f4a1d0a261c471098544361a686bca2171b4c34d47c78c420c5a2dbc7c70b6d44262eb86b6a20f176c13651058cce1ada881c3a31fed41f633c865b0d3d1fe616a8abc8d9b1b343f646d38cfa1fe43fe86d30d9a1fac3cd907d0b561a1a846c67d07da17148465101869a179487fc6bf21fb188418f50fb87ea030422650ad8cfa1ebc8569096a1f3186c31384b0a1ef0d342f283170c421afa87ac4f1096142b63cc869b0da6181485650f38ff61e6284bc67d0a3e14742d79096a1e307f476e46a18cf61a82877c07721db01ec0e850eb8f52151a874d0dd1579439e2e786a0a1cb074c7a050e38bae1af2870c0b11bfd437e3f687ef0e95437632e869e8f5f19e43fc87fd0da61b343f5879b21b91b3e36787aea1bb147c28e85ab0c0e1a0286dc1d31e7543661a38abca1af04140c050d5820a052a1b1c36304ea1804869c4530a8d43460d28f40a19f190c258451389e6130a287c50f00f6144a23bc47708f200b2866c34f0d7d432e1a784ed8bae1afa273c4ed0c3e139a34ec5d10cf619741a2869ca19317642df50c78bb21142862c3fd07f600b2861c67b0d02430635190bf8cf619642e4869ca17b08ec2d245778a9615da85dc54f0bbe0ecc334858aa173176476850b78d821ae285ac34d0d7142ce118822b0acd42c62a78553041942be2a6861b2036412411885668f431b3c3d050ad8fd61a02855c5c5215319ec8528681214f1fac36987990ff21d42852c3ef0b9e19ec30286070d3640d428d50a38fde1e6a850c3f907ee00b281ad0350f35427e0148180a13b18a484dc09506ee043401650998662091a841d0830ffd425e305869aa12b15442a9802ca127196c34d476b8f961daa848c17d02fe00b2847c17312d542363fe86cd0f361fe436987eb0d02181c28d508b8cf61a72844c54d0c82159a843c0c1069609c2842c54d0b7d1a8e35187f8a1071f7c3de5081874615da83fc7bf0f961e2283ec67d0a36181c342507b88da130234dc67b0d351da63cc87fb0ed11cae3cc86a38ff61faa12dc67b0d46096c39587cb100141e6026820b0bc2412236dc7c90db515ee1b783b684c301342bd826104190b3601e822b03ba07e2161c2c30c360b3283bc0e903b141d6026822d04ba082a081c103020218a2839c293062d3cde310862709c9131e26384cd0c513cc67988f3707a23cb2798c3d3079e3cc2793c3c5079e3c9a838c03b02ca01fa837c57f07b641522c0c54f0b0216fa836c04f06e60fd41da506b8a9a15441cc5069845a08ac1234f1d9e3a0f0c1e08f1e9e3b3c9c1e48f1ca0cf10fc1b983b4a0cb418483183bb077210d41b7841aa0c70f541eb841aa0c310fc806505f844e088c77182411d9d41762ef8ed187ea16fa766cecd1dbe085c7684ecd843a088c766505b8432089c76f5055809a415282cc0ff0251415e07f816502514156107802b0771414e26e84d70c51414602783db00fd413e2a786650c51413607181ce8e3b1fa438e504984564122825c16903ad412602681dd041d411e12e9045809a08b4108475d8fce1d72821c24d048e0c7404680e5015141063208690a07f0f9403f503d88da13cc260503b8bce114281cd0290a8140de3fd87a6a06b1b343fe5033875e00b2818c4550a8d40be1758360a05b0a4c16545658a9a1592815c7070fae1bba3a8c67b0b9e0fbc34d860b0a351b463688750a05340443d3502783ee40962a683950ad9408e1828f02a04311542a0501f8cf61e643cd86d30d9a1fac3fe86810b4e1a6a183c4fd0ce90c1618380790609407631685c50d05406e14c820ea03313e432a90178c66405617d8674a02719f4237851a8e931d24808c7fb0ff1403e29181d58c861a5a0e9c1d300e60752806c3730779402e1f583a30851) (ReplayFast.packedGroup 6 0x18b4915d01f0a3616ac2d786810d461a6a90fc63f0fa112de31b84b7203e146c3fe921ea4530d0434f522789f21512912c7a90f4e1b3480892238d02169c34d5221a022146c90fc5af0d3548760e98f1aa43716341d08584a4331e8428e501589fa40527d8cfb1097a3a4290ad0b3242a082a90bc6a30d0548560ee8566a4270dbc1da521181623872907c62f08e213d48ed520d8bba19941ec83e70b09482e3e8879d0a35482623a84aca40f0e8409884eaa40b08c4105520383c2082a900d0a30a3547fe1948682a3fb0e0c3a38060a3f71ff48519172a3f31ec43ec51f785d20b1236fc7a10dbd476e1c091daa3eb024406151f38d9a1f6a8f8c235061547be082815f028547b601483b6a3d705b428b51e986420d041b051e78c5e163c33951e589e644a625b9128a3c71dfc3ce51e18c5a13f425b87db0ce9477e26087870f3947760818128a22f170c88b51dba3121fea8ecc1f70589475e3fe90a30ff547563958682a39705cc8e544b7a1461b3425b51d382761c0c36551d18c8e15928e7c6410ac9473604880c4a39714743ccc7990a891e062ac84890f021ee28e4c5270d1d471e2e28680a38b191c1ca8564a3871cac34247d388aa1f4a8e0c62d237f17148d791bd8e561a028ddc7710f3d46e62f19104a36f148c34751b589fa15028d9c0eb03a146c62658516a35f11c48d6c3ed0a3546ae291839a9ffb11547fe51a187de146a8c4c48922db1d6c3ce515d820a050a8a9c631229313f4338512787da147a861c5c52185445e1c08558a1bb13e43384fab81be03227aecf5d0ae23eaa857c36f077141962c78670a0bf13d4338500b86a63f923fdc3ed20251fbe0de81808fd300c48ae47e7809246823efc54d231112de33c84b684b7174412d47dd8cbe445a3ebc04f20c91f56114905e8fa7172c80547cd808645223e5c54b22a50976026825c8f9319ec8b647c58cfa449a3e1c04d215d1eee33d90dc8ab315242ac411b8066046a2b9c54b0ae507ae01a81ea83d300d40f44385806e0e121c1c03707050e1e01b8386814300c4050409d8062027204fc031013d028e01880a28277010c09d4139808604e209bc043026d047e019811e8167010405940b7808202da05ac041016902e602080b8840301141004203808a080a0ffc04503fd04860198120871300dc1c441ed806a07b2102c04504090476019811c874f011c1d343a9808e0ea21d2c04707490eae02383aa8d3f19ec34f477d8fde1df23d9c7ef0f651b763fd86dc8f631fec3dd47838ff61e0a38ac7fb0e291b263e486c88e4f1f2439346e78f921b9a3b1c7c90f851bc63e486f08ec31f243b147578fae1d5a392c7d70e491c1e3eb87068df71f5c37d47538fae1d8239fc7530e7d1cde3a987368e331d4c38c47138ea61c4a3c5c7b10f151e063d887808edb1ec43b647178f621c5a388c7b10e2116de3e585b68eff1f7c3ee47358fbe1cd23adc7df0efd1d1e3a3875a8f2f1d1c3cb47678e8e1d9a3d2c7a50f891cbe3d2872e8e531e94394471f8f4a1c7a363c7e90d8d1d563f487548d8b1f9c36247218fce1c82309c7d50c251b7e3e986128dbb1f3430940618dbe018236bc6dd00c11b5636b80608d971b54030400f8d96003a364c6c9001d1b1e363800ea3530e042e1863b080e026412681e50ab91e6e3f7879b0a41439e33d90e68d0319e434046878cf21a1a80ec6792039147e33e851e8a3719f428d451d8cfa1472290c67d0a41156e2a4855a8abb15242ae5191809e46428c9c04f2325463e024918ea28f012c8a35119809244628adc54f22b5460622f9180a21b17948864261845a098283cc22b20f142ce2a690b28af7013c2bd50878bce421a86ac04b21a9469e2e79092a0c3013c8305067809e419a82bc03b20ad41be118906ea0b300ec82c420b809a082a106c04d0419083e026820e8427013410943b9809e0ee21dec04f07790ede02783b6876b013c1da43bb809e0eea806c04f201908460268210a037013480d40a9807202a20f1c55303c50de62a88378825b00ec096412b807604aa094c03b0251031e02480c681970124065458b8a9e162a0a2c04b0289051e02581468297012c0a5414980960522064c0490191030e02480c2818b012406241438096050a097c03b025d159e2a685668ad715342b545898a9e16222c3c54f0b0d16162a7858483f300f40fc4399807e0e621cbc03f072d0e7601f839c873700fc1cd439f807e0e7a2b4c54d0ad115b62a6856ca32b01248ca50b1809a42c2835c03f20d546962e0863521851b16362800ea347036477c51a18186467e04985bea33b18a40879198a33711ec23e802ca33316f404b9094a32f00a401083fea32b0384219918ea32710bc8c8c373076d463e04980c4a31b0124026826ea317013c27351898aa607e4124518788ea12ca8c2c16b03b1460e0b68302889f176422751818bb20fd42264de39bda36bc0c18de2a2ff3acc73f81931bf945f600c801b030145ee2ec845f0c0143a62ec84630c013fce1d18ff28aeb152c2e686610ae91fb687487ec8aeb07f42ba51798c6a1704341c6790d0545de7a58e6105463e7a8bac73b0fe145ce1f79012a2e3060c6744f4586760cfc42f47498e920d823e0c33705160bac2a485cd0cc207f47a282df0b1a1cfc2ba87530f811a1633c8684a2df393c6e581831d71)) (q (ReplayFast.packedGroup 6 0x149c1f693e30a3e183c96689510b1e164c2e4894f0b6e1594044837b0726101c03f809d029a452a994c6510d3e4ca44a645738ce247e42b944838e6a1dfc3e882a9090619d29fec6690b094fee3ff877f27be19ca9fcc5d722094fde996908a8c274d6c14586128f731edc3cf476d880e1db43dc53f587c20e7a9f5c28b0db94f9e9f393eaa7e746849f8c7a10fea1a1a9f3d3e712a54fbe360868ea7cf18cc49f832f0c5e253c9f3895727db1b0482053eba7d625529f3d3e712a54fae3168952a7d316348e253e78c0a181c315862d0c6618c44aa893f128e0cbc34b85231296250c1f6851b0f42200c34f93e5867625029f1c51b0a460fb44a153e189f219d49efc2f312814f7632b8940a7b7189c18e51f790021ffc3db877f0ab619cc0f291f6a7b30a4c81682c502ca04aa9ebc62106394d569aa87fea7ab11d428b47b38f661f6a9e9c16b23654f46808908aa79f19744a053cda0521a6a9e5c6370d0104f60138021027a4cd29e4c147021304240838628a78f022c06d80a926c2030c9e2c3f524951bd63b386f4a78708242f0826c8e431c8436553c1890e4efe078811ea77b16ec20e53bb882216fa9dcc29906394ede1e0836b023a1c041c153b582c604aa3acc71f0eb14ece0af822f06111c863818721026e07fc0c8824f01854ec6324856ca75f1d9c38653ad890e0dac1c153ab82220a8c24384b305922b829d4c5dd0d7d1cbe36b872f04f51ba61c187470dd14e9e03e80790a2d4e9609b800b03fd4e8e0b481d8a7430f6c1dd539f8c2a187c258539d82d64e5c9cdc07703b14e662f283510d791c063a38700a72f05ac28b539580f607629c9c16d06154e460719184a71f127c28c538d864a1a0a9c5c6450d2d4e2620585be8943088401a804302a2443a248c491094218a29c3c56107354e160858628a70703c408e53818c524dfe0ef81f8a6fb134c28b537b8abe07e2115c22b04154de608d800501394dde2698146a6eb03fc095537381e6060c08e5371886a137c1da536f811a02a29b6c1910f994dae16a81db04054da604180b5013e4d9e37186eca6cb127c095536380e6145a9b0c08b01b603129afc0e7015140ce8cd933509ca0504819535d846607e2988d0c526214d6e14582eb054d4d66377870702714d5e2b0839ea6ab1dfc339478b8f161f8a9a9c65509f213029a8c64b08ee12ca9a7c5a721154d363da8558a6970344774534982ca0adc1865347810e02d29a2c0d31be14d0e3838136a68305941654d899b1234e42b88d9ca67f01ec03e830aa66701d4999533d80ea01cc186533b8ca618b433987e10fb61efc36685730b4e1a0a99cc15f06154cde8f98684a66b466c274533380e60c2a998c07b061542be1ea90aea65f196485f91e7265b1dfc3ff532b8d424ca68148546a64f0c94342532585260c72991d31f25c94c860b3812ea63f186c18e531d85360c7298dc6a30d094c66279811908da122a98bc15d02914c5606e80c8a6271be438253118bbe16fa987c08d03014c3604881809bef064c6fb530b8e6a0aa2984c64525a54c1e31f930585d60a2c981c11905514bb619c92eca6030a2c94852ff8d9e151296ed0df2565144e27992dd0a254bf6111910ea1fb0d3487e90b4a5f718b434252f989e6151297bc5c3256d4bd621f84eaa5e70b2c16381dd05d209bc13a8364a5d7443c97552f18ca21a7a977c17106394bb609a866325b149a61a69268a5d71e5428452e98f561512973c3051de54b961988690a5c7196c34f47778eee0282970c5c50d0d4b7e0828144a5bb15143c187a6a5b7182c2d7851aa5b30bac96bc28b05c14b5640187f50d421a7c2d386050d014b4e1978690a5a3192c31452cf8bbe4b3633483b30b094b2e1a387baa5930a2c3e852c786921a7a962c34925814b0e2e08680a583174435052bf8c6e1a1295ec173257711bc28e52b98bca0d3435f52b78702157295ac1f705954ace192902ea40f067c90383ef0ba610b2958c2f30ce94abe1898628a55b02c470152ab864e3c4a954d0350a3d4a9e86285bea3b319248ec52a58d021a8c34f47c78f8e1aea951c3f52463177c91852a18b66146a94fc77d0f094a76045802ca3ff18e48ff51d58b8a475294dc15b02854a6632481f70acd4a5e8418574a52b19a42c3473d8e7a0b7a949c3d10ef14a462a586610fa14a3e14983188f5f1ebc34f528d8b1a161a813c647204d4a2e19492898c721a12943c77f0ce94a160a590d5020e0c62941c6dd0fd54a0603e80790a3149fe0b8851ea4fb0dbc259527b8cae4782289c46d0a2549e631691c6a4ef04d433184f3098549d609a8663098549ce0b08148a4e31c643d146138e6e184a937c3f50a7149b61178210a4d701d403c81d0a4d31794895526780ee0e6284ec6ad0d5242742df526580ee075a931c47509614986395851ea4bf05a4185525d8d9e1f8a92dc293058d49667878f1706223ad292bc15d0285495637c86d4a4a707dc2b652518c6e471c39587faa49f16ac340524d83a63bea925c5e70b7d492632d84f3248f1a7c922d0290a89490e1498628a48318dc2798685247f1fb42a247798ef2117291ec7a110061a7a916c651245948ee3fe86cd0d0148e62e086350d0148de27c8799235d48d63289228a46707bc12344b788de12da918c3b3089148969128544a45f19942ee86b6a45b) (ReplayFast.packedGroup 6 0x201c1d6807e89c7380c0ae8e2f008a382c0238e29009632a49f0857f0b0638d4084814702860eb40d58e2509c6497c70e83590cde384c4039140a7c3011470580471c5232a49f08029004e041c10784db00fa0ee29f0c15d008a382c0238e291952051c0a184db03560784712820f09c708b41178e1306b2387226dc4db09c618a29efc6f90235415603d807920a94f76117820ea79b03f40ad8146a6a7056c0af8de5054638728dbc643236d4b4e2389352a58707e416682370b0d4a1e14c8316a463058c09452238b1648142c251e982ce41628a4c46712af038c20f495389fa252632893cd0a89250606e91f4924717c42df408992a6248c4ab894d0112252432d93e709f2250c4a0505d81d246124aac4710a41250e19d87bb05e64a1c3ff4923811225244a193e70bae25344a08663124643341a7862121c6254c36084f905e62554812c6750fb61b3418b901586421a12491c95303a62534491894909f23cd44a082f3026a3bfca03816d02910226044894c92a305a41864089a02a255c4a1905d128e11d404487f10fd61dfc808911b12a240949f392cf259a254c2c684f10ca219c24a7c3f508be48c2044c94f127e0224a088954a0bb253c49f808912aa417419292bea0bb40544ab93e70fe21fac3bf9011223625444a9865109fa1a6c33885cf0b1a4b3c4a25025928a173c82e494f92a60a4c80a8957011225549f38651129e16349fd901512ae0a4c81286cd0ca202244aa93e72445253e81286cd27ce4b0c94c894ea04b19449f387db0ffa1a6c88d85cf12a22514a0c92cf128e16348a45015811225544a193e70bae199c86686bf03a625344a9894127ba0bcc80a9025064a24fc149831d23d219d43ed808912aa250c8128325127e199c2eb86bf129a43344a9894105e6405419a93dd27ce074c149831d23d219d43f286d106ca09d412381f7129e1b3496151e989e213f44a3847525a213a48f78cfea04b02244aa86671286175c35f90cd12a625041799015066a074c68083611de21d2c18286cd05264b4495f8946a02b0cd49f3832112970d843a586cd0d0902264a1808912ae116636093f88113254c19886511286116488d869b12a2173c4a292cf0b3e02241d986690c32190c96684ef02c2146222cc94b127e19444a687ff0efe0224321894709fa0bec22c494b865e1914044c0890d21250e4a5895727be47a44a9901512864b4c4aa4943a7c225244a5895723d2254c3288293282a50248128943128d50569f089491296255ca0a8952a02b1944322864b202a2552a04c32d23d324fc4a991e912aa50243fe86cd28234f9c99354099296255c32893e112921a6c2e789450a62502449151e9929a252c4ab865127be4f844a482fb282a1ffc402877f0da2116427e89472822190c49191e90d215056328941ea7bf252c4ab93e1129250544a393df127e254c328894d09fa0bec22c87d92022507e978869b0682173c491853112894f7e9ef8955282a251c4a5895712a640963289024a7bf0a4ca0a894712960cbc322894d12a61a5c27e93df12a241cc18e8527101e50760de853ca7bf252c4ab89530ca2446c3ff877f27be1162a0dc08912a550564a5941505260cb483991f7863a06f41a94943a832254432593e70ffa1b3493c894323ee409c4a751f78b82163c8fb54198a9e19a4968541789661064258541592961b0ca088353282950469f089490a6250444a25415927e254c17d894b12ae248c0e9834125cd50464a6894b12ae173c82e88030d9e40c44a191e18662403a4a5d3e112924f9c2eb852f129625144a691e10d5e1b044aa8953281624fc19282fb0d0a1fc43f587f50fee1dfc87986cf0da246842a383670c16114c13a86730b1a17faa05c32d20e544a627e9128a3c34f844a48533129a199c0e989411296254c32b82f31a263c0c182829325a2251c8f0930912a94b4623a92d0a7c3502c49193e112ae14d44a6894b28222512a09c7d90ce9504623891a121e61e9c9138952a3ab47548d753e18cb6504434d87ff0efe253432d93e727c2254aa08c5af129625344a984710a3643cc3d39226a81f11c4a02540d86824a92915c4710cb648aa3eec54b0fb9502e0c884b9129614ec4a6847103224f9c0e9940b12aa254c91387a921461b34927851aa817064425c86c1128204d474281492612057c49f82eb1e0550269658940a80f074c74054058d021cac8d054038bc614d486654018caa13e49ffc68127c747cc33853cf87664b3c96684ef0b16451c118802704154db609a8e80a653057c0a447b18f621faa966c3b30cd2139282ed3cf0d35409625b894aa02b252c25b894690230c1477f480f8a9e4172406c7ff0efe19c2405c6472049183e360869088b70cec8454459a7ce19d2044c94d27ce1b044ab865127ca1a7c3ff877f011207549c58947202a24fa044c6c112ae19449f2869f0d1202249f393fa8113255c9f28651129a4f9c2c684590112169c2d585c32116253c3ff87fd0ace1cd439d877f214607940fb893f05f619d427c84fd0a0a252c8d6851f0c2211cc0b882ab023a1bdc18d870312820d4c9b682e088b325344a18523128e13f492292f0811316349f28651129a4ca4229845b08aa11644a285d90bfe0a14143869f10021ff48518089129246bc4a540898ed610042c6867b101e203440588111296))) (q (q (ReplayFast.packedGroup 6 0x9040fc8c75083a0a7406b8403221e2e7453e874103fa0c02a08cd0119fe18942a6861719ee0b1414f9410a88304843b1824b288250eca21c16301c60762a20c763048e048430b86250a9a154c16381f900ea01e40ec943b99fe3404a16c35b19f5048609093318a9e153411e93310b4904863b1854f0aa650b4090541b882e02a2090c7630c2e1a5c348943b1a0204842dc8cf9288217e420b80e7048e33ec9b780a927f60aec674808b195e3254137818504a6506aa20c7630c2e04842dc86250bfe08e41209340a7cf15342a793e712d54d06182934106151c760ed871ca2974cb485f41218c2e1d8c348943b0b7a093412593fb057617e4090841d287904862a98763049a08d42a786170d2e1a44a1d824b04fe08349fd829d0bf20aec2a6855102421004291839b077e0f7c051cd011a2231d46578d0919f2342c018818901ae028c022821d02ae452a090c54d0aa241ac1ce83bf07be12046808d1118ea32bc6848cf91a1600c40c480d7008a08740ab81210da950fe36c86d50dca4de637c937882431be4090543d8a9a153c6808d1118ea32bc6848d050312100c4c9898f9322163c4c7543b82d2076407480e3049550e6253841907392f965f28be6a86f006403180a8a86b0aec9fd543382ca50c611c830aa85f022c063542da0d2083aa15d42b1aa6086469e542b844e08746954e2787b2389aa14ccbf097a32aaa13c07b00fa0c32a12c15d0356073aa11c163025d2df65bf8b7d0b1e2dea8a8c13922a2141aa10c0ff0259507e067910ea82b416403286daa823155c58248f582b623d22ccc54d0a9e154c6cd859903b201ec03c816303f216946938d7328130bcc55c54078a9a153c11e85a500f60c329fdc54d0aa62242675c021015132b66788ceb054632b29f3c9690b1e259a9f0c5571a094ece023804319b54dde0548021025145062c789ae97cb15342a78be50b1e2f8a3fcc61d0c46153c2a884eb09d210d41db47638ff20ccc2a6854f22821d8c6cd8599230a076403d80790b4a4ddc3468d9ea6ef368c9a9cd990cde35aa6cfcdad1b3e19bc6bb5167817611328a0cd1320ab1a346864e358a9a154c11b81f88f03170c1c087809b0f361c2438d9e9c5f11c428e4e298a9a154424d839a8f4b1e9436b4e278a9e154426583b89c4b198419b857503fa459a40ac815103201fa470c41307ba0e623fcc8e10d1a0ccc2a6854f0aa6344c3b18d9b0b3235dc0ec807902ba058c0fc8ce7198e34a410782a30ff234fa705c285047a17f2703c4712521238619988e09bd70b546654de595ea0bac5a548e191c2343236dc03b0db52386311854d0a9e154c2a886170ec6366c2cc88e103b201ec03c81630b4a07e4258839b1c0e37ac6f28d269c0f15344b589d91302349c17589029bd715345828d831a4a155c6d14de59a4a330c2a681190546240c6014d279a4e33141518d729b3701ac03681d899c70594097474780c21d1c1c449039a32155c6ae48e18b3246123b1c76302d201ac0ec48cb81ce11a2448c23503f1222e67f8cf7054632ba403cd8d1b3612f467147638b324e8a146c27f0bf9044e089828d05510c0e11e83028db703fc04690948b3301d407480e30fbd160e03a81d889c7127c99044d387de147a0f0c6c12211015e320869680a7010c0298dea80ab1b6c28340539952011470580471c5207842c184d30212014c4818e2e80a7138c2aa8807008a382c9d98e1d1952011c71481e10b06134c084857f1c6a15bc02b80550cde16643b1879500a623840a344e3900e011470593b31c3a32a40238e2903c2160c26981090afe38d41668e0709c638bc337889126a60a8c0948de489c701147058ca9008e38a40f0858309a6042448144d3808e38a40228e0b03c215fc71a8583100e138c654861b0c8e4ecc1668e1d1c0e232c7178491094a389c4458de483c3011470580471c5232a4269820f004e078471284db20aa051a712c0471c52011470584d3041e009c4818e2f2092381c40384e30c8e4ecc70e88cb1c6a0f6c2d248cb8c8e232c3378e27112212ac1518de4920705849bb44d3808a382c8248e07008e38a403e8079120638bc26983b90052051a481c0451c1608bc70e82311c6a01e4403866f11220a8c6f288f581fa04a2403c4e3008e38a4654864b100e0a4c26d480791c2201c271864b008a382c0238e2919524502470c15d1c05014e2718481008e38a402980570972134c2848e2e900f201c0238e2907b20f5403d84e30c9612cc23a8479028d201e03d84e30c96011c7148ca901fa201c70e82af1c49201e27180471c520f6403e807b00ee192c40348cb8cde155c481456386de0e6a271c0471c52138c26f8e3289c7011470580471c5241bc71a93e11c5e138c03d807d07aa051c71380fd1bca121c468866f06163872271d3e11c5e011c71480451c1641bc71a84e3028e057c70e866f11a2238427988f489c7138c01480fd1bca158c324839b1c4e121c46888cb0cde155c70e82bd1c0d158e27180451c164ecc70e866f11a2224424382a31c4e381c2b1839aa7c3011c714816107b21452445c2a30aae222a271c0451c16011c7148ca909c6058426983d92283051c01481090b060ee2403c0451c16011c7148ca9100e083c01381e11c4b136c0a348079c5e011470580471c52012c654857f0b0638d4084866f028e) (ReplayFast.packedGroup 6 0x105c9b754d581d6461253ec23b14f9534e04a85bea9a3191c2b354cf812a0ffa21bc579086e0edaa66d0b3041d532e14a802c8457077411554c98876038423454c783ba42842df54c58cce3d62a61c5e506a21ae2a60c32505f645e48f991e6a97f0fd48c08267297b037c3f354bb87d61012a5cd1ff05164a0aa5bc3d7076d52d60b181cea9074d1c07b9482a9671bac38180b5000a04da9b1c07726c552c65108533176952be0f881e2a95b1fcc3db855ca95715442a6839aa953067438b8802a94f029404b54a58baa161214fc0f1053d4e0e0a793828f2b137c0a2450ba21e1e5428554a38cde0a8c5755385821a4e12a50c0832941160e03c8582a943033c04f549f83b607faa4ed3890151526e01b83c9221d52661ec807ea92f021ca1e5495835a0742a49c445292306c49b0514d823a453428440618ece0182a47c19103a5506e073941aa91b09743728481013e10041cb430382da0c0aa45c16b0a314df61f38518a6a305849be40138042006c009802726a1522625c850ea90f04ec9d783a8a90b0a7408f5483a05604daa40c16b0eed51fe14e8304a8fb15842d2547b8afe083aa35c18328d551e61f0839aa8ef0f6c1dc54758aca07e2a39c419015151c607180a8a7bf4f7c3af546f86de0f541cb451187be1442a36c0d70806027aa35c085013d51a6333852f2521519e1e183a4a8cb08f403f4af382d603740eb429f829e2bcc14f52df83424b7aa31c083019e02d2a30c3d90769517e0dd93c6a8bb04140a3545b8116036c0545459a6c20d2ca17485b90b6216403f54578bc61af2a2ac3e30a2d514e009801b00fd5146081812a855b0af41568628a71706dc9c553798dc64de2a27c4750a3151361b88398a897011c1b591fca89308f42d25447811e16fa9c5c4cf271551162b08398a70f0f849c3544184ae02caa1ec427016950b60c9825301654d1e0c9934684bb00cc12e541186d615c41d353e7837247d29c7c083080602829c5c16125bd4d9623a84ee8eef00e4071807e887b0f24069840301061ddc22e4433886610f42df52fd87820dac1d283830eaa1d7a948c5e30d7d46e63168682a35714bc95c50bd8a5e46e2835c65d06760bac89d908aa07f0ccc9c5426784ce16fa798c4bd0271360607982a30235157e2af82cc83d3076c38f81e884071ca41014d5d805607e268dc03502a6010c1e992fc997711048c74cb78d1a1b0a635c025018d30b60b39364960711148e64af3a626047228ac07300ee1452570c3d5088a484a53ec0ed207d1f5604380b28ec7191432081f88e37091c12680e5015119b625e8ce4890b024484a42a594fa34646ac82a5196d0efe1268cb304950e1637b875d074d0a86150815502350db60a7829f81e204da12ed10f0dfa04720f6c0db0116030a090c03d0072093208ac0850139028e2a6854f077e510485e81210c2e1d8c0518697288218941df8599058e32cc12680e5230a33fc6578155111633dc2a8854d04ba3414635854f1a221f546169411053e0f340b8866d0aae100429193e703da2c0c5708af3070a143c28c871b022a12141b684b902c21c0c2908ccb02761e741679290996715342a9935c985b189430b82c719fe34046888ce9195e061415093e68b33059c9c743bf8aa2153430b87630d2e028c12e81210c4a154c03b807b00fa16641df824b048e02a40fc802126ca0b1a1dfc3e307b20f9c1df807b00ee302467f8d011a0a34446848d070452011c14f8241287a31d424f80d708061d040958ccb01fe054467481870fd10a7e6808cff0c4a185c12682c519ee4dbc271829f19d232bc0c293e68b33028c1f183d907ce0efc03e85510a9a185c3b1869704ba04842de86250aa6100420e8599058e07e46048d051a0e222c67b836b1a220e163ea855703da1d641c24c0980f64e6a2ccc5510a9a185c3b18697014609742de83e3083a0f9c09085b90c4a138c16282410bfd09761ef8cd88147048430b87630d2e1874311854d0a9e154c2a885991966336403b807b00fa0efc1ee83e107aa32ec12e8d1b073a100420c81d919fe342c6888cf91a0e028c33785710e82302462984eb09e630b268dc5510a9a33641ea83e100fa01ec03b86250a9e154c30b84a703b20b1c67f8d0b1a2233e468381f914fa19bc2b88b08997715442a686170ec61a5c2cc8cd900f601dc0908cbb03b233fa66cd1ab073132ee3b186170d2e04842cc8cb30c4a15342a98cd9049a32ec11982c703f132ee2a68551094e0e6c03b8cba99b31d8c30b86970242166465980e5083241ac65dc07b03b234041aa8d02996718942a685530aa2185c1258247083250e483582c700fa07e23a0c15b01fa04aa2ccc1210c2e1d8c34886230b3212cc5ce8cff1a0250b42fa82850bf209fc3a04b9da886058c83b824a957703a4532c16303b11666a2081210c2e1d8c34886250a9a153c2a985f5050a17e4143827f041a1d040ec815d02c60b1c0fc85991ab235946ae8cb71ae634642438903054a2b822ccc6250c2e0b1c2a68a7d0b32348c6ce8d811a72337c2ab82d5157516662cc8a65157a34cc16a8cd88b3319bc2cc84fd1a7a339416a8ab294fb29f465d829f196129f615082a31a3529962a78ae3157a2c24532848703fa32ca3a0c5530a9e08342de854d19fe342c6828d111a123cc467c8159006e08a433780452822)) (q (ReplayFast.packedGroup 6 0x1794ae755dd8a661afaaedc5352751573e29995ceabb300fc01e856cabaf0ce41b255d5869a41caae9c66709c9574619c8360a8130beca0455cf86a21afa958c6572561476e23791daab9b1abc77955cb85165532ae4c06300594466138911926c2571e0ee8248ab330464acc55c5860a3e6aac7c7f10efe55629d8c1f72762563c95a47378e6e1fdaae1c5db06a556fe1fa85d9089246042b195bf08395706192832712dd56fe05280a7018556f6a378564ab770bcca7c835f0b1a56e613a85feab6f0cdc4574a9d969e0cdc54e55b3ab663c52adac1831b8d56ce1888f0cab630d4ca0555af86960c6aad6c1712ae156ae3f58684ab530bac1544727809a013c2c541ff83fe1c9c38455a783ca078aad2c3392b3d120e32b828b0905568e3249242ab4305c4ab9559f864e0d82acec3591e29566e019803709193b0608c8ec0ab17152cac5559995820c1472b94231df9565e081812cab2b044424555938baa17fa72ec1191cb9417e318905eaab318c4aac55898c625622ac8c1a5039d563e1bd81110919417e32a905eab1b4cf4671904b1c9139767cd8ce31cb93b0676094211cad552eaa5954720f2091aac5c65f0fa156262a586532a7d547e14a951eab0f17743328586890718c424155618a9a494cab0925325320f841cb52b58c924ad2ac2c3571e29560e1f48520a593195c96455818cd2456a70dc0b11c3555fe058819caafb0624786557b86e20ffaaaac63f02320c8caaa557982ca4dd2abbc32313f955d60c28ea8aae70a4c196831caae311bcab7c3ef0a4154f6a9e8b0d05d62da2a9ec2f32a79103e20785beaadb0d3418f556b8a9619840fe87388abb18ec1c0855d2ad311bcab3c3ed0a415596a2380a8aac71c6c046824c8abb1ee42ae556186e216faaafc1191c81427e012909eaabb0d2c839555b9d4e061c6de55598caa13d433a55578b1a07942b3555585520d84399874aaaa7395c76081831ba52b065608b0f05d62daa557caaf066e2db2aa8c04f076200b27f8c3a31fe1553e27a8f32aa9b35b46b486dcaa97092ca2d826a95830bec1798ac0aa9311bc29055478496516c1385545809601240e5554380e6031a1bbc37708fd4466136911904e5451e79b914709dd550614c950f063d54fe33e846f0f9d54f617d8abeaa770c2c164553984fe421a83ec34120f954de1a5831eaa6b0d043505533a12611c4900d2010ff954c63d0851eaa5f02540c040bb8176113a0a2c0fd028954b6994814902b60b1aa95c5db04fe17f4123858d03ca549aa94c6510cba2cd2a93c5c10c6a156aa7cc65729f1549601e806f007601b418582c2aa470fb49309238aa434d04162437580560dd4a7f551f83de078a84bc173212d5476a8793b8aa370bac19b8f96aa3307f439e95178b1e15d2a8ac5db04fe09b4a89c2cd048d54461ed83b4a953174405894a921154d76126935d0495543e011802703015436011871aa42f485c8454bad97e20fbc5d6550b85de195c33953118a9e4c42819c531206507a611081e8a29b055c8a6544b8782512a4a1c651128553f632494fca9c30f4ca7054838326520aa16c087285954260d981d2827b01b409e529b81fa4a6a8edc63b23b553fe2ee94fe9b0305546c0549781a6525aa1ec0d3287950461e694109e63054c798538f81a64e3aa83c1a703a14da60679368aa0b058c8d953ad878a4eb29e0c1532781479e32991e6828f05840a344ab846e12aaa71c23729c510de1ed8436aa070cbc839537b846e4deaa53c3f9294d004e0928012a8b3036ca2c544587c25112a3dc23128f546ae33391aa960706ec58147dd8b961f729b8c3d726e14c8e1989322a697034c9a5534581b24d123e6c14f0f991f2e32c87caa2b3199c8ac50b78bae42daa80c16326e9014e02080528ac70f542b1542f81b650ba714c3df1c514ea633293a8a4a71924929521387aa484a8c9c3d7232541e60ee90788af70f542bd54ff8cca488aa65c297299553f60fb925308320932a7cc2f30ce553de13f824aa9df26b4a778c0129ee175ca7c8bff0b8217145fc8b79210a53fca7e832d03ee494c207824ca9fb53e4a778c010bae2ffc4d694f715be2ff431c85c117f242142e294fd16f153fe2e08bf9210a17145bc862b0c922ff456f94fda5161fc43fb86d1165e1dfc39a82fb0cae4d6c33981e50b1a15a4207824929f709d41b354f9935a53bc60094f706621b045fe8691224619141a78b2f060a074c1798ef0a9ef0c9c1918bff15be53ce32294f18d824b92a77c9ad0b56169ca78832706462ffc56f94f317fa194484587fd214653baa7ad46f0b0953c65fe94f117fe169c316865126361a6aa78c5ab0b4e0cc45fe94f30ca2422c3ff87fd100a1cd485186d129de53c456f54f386762cbaa78c63305f60d7c13a824703ca4d6c59754ef86620a4c18e927f17d953b61798b2ea6ab4d5434d5139a06a422a26ac2392271051e26a81468e731f3c39c82de857f059409782bf28a11d661e780d90d9515ae323856a87130f342ab80a908020e243ac81eaa8fb0f5c21a83ba89570f84a3e4499893212ac31454eb8086054c36c41eb843a155c0ed81eaa33f037c8cf80c6a9d314c427354e781c210ec0dd91cca9cb17642ff535787c24d5aa71c56103f1538611494df82b21b62a6ec0df23e9536e07581d8a9b31b8ca5054d781ce) (q (ReplayFast.packedGroup 6 0x531cad880a3281655cca7e90b9037a05f40bf81b515024f6484581ef0ffe1ff43bf90a3256255648b984f1176a2f2427391e72aa22f2aa63c645065e1a5c2ed95e104fe1044125531b91f60bcc3eb84810d8614a47df933327463cfa47dc2d70ca22d1c4bd931b140e23ec197955d14de0cfc2e8908b0ffa428c0519573217205c4ab88b2291f70b5c5a38651096e2d5a16bc2d70c8a0cbc34b87d7187e2d6417988fb11fa18c4051957329fa42e40b88c5117a255c43ce877f29f255648f3858d184a315c16cc5d50cd24eec9c28587298e093216bc7d7187e275c237867d16b20bcc32b863109021b0c62e8529297e3efc6d287f10fee1dfc3e886d12ab23094b01833905ae0b645278f711d4608bc09f830aac073174acf89d6ac031f44ac6d0a3254154fe2ec845f0bfd42d623782f30ca219ec318953f0e721f6c0fd90b529f1562691e87c8a9bb17448454a818ba22a029e8d3d10fd552fe1938684a96340d48d05477a17e56243fe531ba45205cc81a92baa4e3072c0e38091018d2a062e78a80a21b174419f83272636422a882cfd51f92121c73040a18106033c0504fef8bb616fa6b3c3df0a31358e27484e708f60eda67ed4bf22f5290608c8fbf19c639a235dc5330d7528de57f92c916ad28864fc92c9140d1f5e51085d70c62120467e87d7060a50246b3867d08de3fbc2878a37148226e45748b3d06464c141a787310d7a43cca584a378902143ca0483050c6228dc4fc8933140e13d419193051ac64fac3984fef8bae12e488291592c0627e44998a0706464c1439890f322e5359ea0483050c621204b0689c315e22d1c2878c1506464c1423684f50e62358c6b393ea948313d47dc47d799fa290451085d7261212042948a4d2c0e0d3c2878c230d7a44bc27a853518aa1f5c5e783a31fdd42d62c6915a99fb290451085d7032233f4ac69309216a443422f83f522f617ecb0d9271213e53742259601225e51dab00c3112172185c348510da612064429c86b70d7a185434883112c3649c285aca21032233f485a910d0c3a42e429c558d83a61204b0052718322074c18294091d5133f60c88a411442120485e94c50cce0cd40e9958d2c0a42d49388305281233f44ce8ad302e6046475494211c7d33f6a04830508de19f40c881d30c62586cab8879d0f461c64abf8cfd14c64b24537561b82e24c8ab02d0b5261249c65e789d5154605cc95d92712afd56360c881d3090230f45e089c3069a2d1c54c82f301624c245788305023237cc71f80c900e604ba4a5c32705e60ce44a54a419442175c318958d14825812b0cc30528123efab02c4810a1e19fc2948631200613d44dc8a37064e0d3c34286bd0fd643ccb024a41a2b2290419389329483175c25c910522b2580c52091c322e5585e294961383a63cfab08c327064a2592ac6ca210322074c240867f2a9f14a479f4a2194421b042eb954f149a581c61184f50902143c2948c3d1ffe13d43188535179e45cc3ce877f25622d5aaa7c6c11442275424081912b1a2bfc17d811903a614a4aa756018a1e308c27a95bf8a523ccaac7c45f2b7d56360c881d30d821204294940b2b071abc79d4a218c622884ac1958d064e1a143f887350efe5024aac8ae9260a2cf2ac6c63112ca26e419282fb2b1e1a12ac1ca210bae560cb038631126627e4193928b0fe21cd49828a06ab07288424086c10a52175c318819103a656342379601064e05cc3428d0d0fd616fc8799582ac0312043608529144256342eb863112ca0c9434287f10fd61fdcb08877f21e61b440449173067a267422f95bb12f556360c881d309022bc44e182fb0232553eac68efc94432884aa796130fe21dfcb009615869e502ab00c631146e13d49588a06aa9f288424086c10a52175c0c881d32c0211bcb0987eb21e6553c0b985211a1a583e1f485beaa9f120428786c10a52553c4dc56018322074c240850f2a9e3052510c5d72c0e58042eb960d0d821204b0987eb21e628843fb86d10fe21dfc2948631126627b41938a07066e56ec2fc832d1af64e241254a21ab9e46ac8b98a20ac1b581c52056018cce120436085290bae06440e9960d08de584c3f590f322e6583c35f83352c0205cc75983272b65584e3188685064e5802b08c46f0cce1fac87991732572583e297851d02e62672b06c19103a6270cb05c327065a3c3272ec48115e2270c17d8e5cac1316742ff56078cce14cc8665605982a52c68b994b0a1f7175c29a845f21f5580ea588a210a5e28daa58c1910a6a52c2b00c6c113aa270cb00898d106220bc149832d281655ccaf2897b0d5e0d3c0b8894d05e65474b0189cf0a9a192484e5603a4721fcc3f887eb0f7e1dfc87995172ab255c44e889b9129e2672b00c6312bff171434087eb21e65684ab455fd88be0fd420e43eb8c622e342e286810fe21dfc3f9876b0f6e0bcca7c858d253230dc8f38c39259e2f041f591a8abf70f741cf55f98d0248e42e28b90a49f11bc85186cd2ad214849278b96abef1794af08331226257923ccc79922e54a461a885352521575619795d49b7706246dd55f5a6664e8aaf9d551244557c68c2816b00ee1462af7c331062d57b63cc92baabcf579c95855eba3c645caaf4c16b03ad579e9f587d8abcb0d3418b53eb8cae4faaaf1c5dd0b09578605185beabbf114c22755cf8cce) (ReplayFast.packedGroup 6 0x4a0c91c52b7809601240e147318b3a1cc2950d30b0fe101860309466a51b185485b5269846a091a398d5bd0b111b7608c86dd0e61493e277816126f948a63f887eb0fa243cc950521b8d46469a8ebc13f26f946a61f28468a2db412413650b5a84204b414d83188e631cc41544fc78cf21f3c3e887fd0fe235a27d4c5d11d831f2481a90929cbb19f434d87ff2c021ff26d2c08d28e135e6245916d0a3535b605582729ad34d3c340438d871a0de257dc5c90aed2ae63fa928a944346f48b948fb8caa13d423687870efe130490d905e8faf0374062476da8420c8caaf448384fe552a1f5c6670c510e7e27783d923210b6637880b2828b056c0a242d785ae18c424082d90ca20e7c19883eb02e21db424183ed2ad21e7c3ce87a10f6e1dac3bf88032352288419d82f329f2422c85f95590b1a17443eb8a81153e4b3c54947d789020b5c1cf833107d60b64328876d090620bc0b895690f3e1dac1f687b723522884179833b0f42200c3ce875b08de18c447d87d694433f1c5a847d7860a194433d908b0fae16b41a58a2091f70a4c9d8955d148d120e5a3848315e20a2c17982d9067655544e147d78a4e3e8a3b6c3eb02e20e7c16b8481162a0bcc293898d207e0c147608ac687d70e7c19882d90ca20c6c19a87d711f61f5c1cf833106360cd418e86212ae6502416c93b90ca20b5c3188af1168e0fac54c85d121161ffc39d877f22c219cc0fd81fd0b1a456c61c43eb91ce186c1988121014612043b683eb186d1f5e1cf833106360cd418e86210512186c16c82d709022e3458a9477172642d43eb85491721290619f94dc91f7475c34f482fa3ae48a2241c39f05ae120419788fa873f0b6434c82d709021494361839f065a58621cfc483073e120416b852505b21a643618da50ca218c44179269238e2bfc17d83051f7d20be241839f09020b5c29282d90d321b0c6d286510c62502cab99269066a05c48e3924f0ffa48a48458a4d0ba25574551448389020b5c29282d90d321b0c61e8483105e2bc417d8a41138520be1968fd689070c9c4e1439f85b20b5c3288b8d096e2e5a16cc2d709020e7c24182d9065e149c4eb95991601120e1cf82d709020b6419786c10a4e586216cc39f06420b6416b8631090214941968305281235a46b6848308de20bc3fd4a37866a0d82417c79d0f4228dc3fa91c6890718c461e8af1168e471c24187f08faf175457d47c3a13217d42b343eb8536188413f8fef0bb6092c8628afb28b21f0c137439f95721f5c1f582d70902149c58082fb05ae4c141cf47d795720fac16c86310d82410418294091aea35e43eb846f07da4c8c0b895690f3e1e743db876b235220ba3ebd409060a0b5c2408c370702175c3eb8fa895732ae41f5c2d905ae18c4240852507d64adc9468e5d060a50246b48f9b06ae4c6c7be8657066e09fc93491c71545397616b84810a4a0fac61e8af1064a397295bc6c318ba2c041928fd6a51b120416b8525060a50247df8fa30d5e3eea934c46f0cfa1fc43f587d121e60a24977956887d70b6431883eb24d257fc62e526987d60b6416b848107da18c42eb95732ac205c4ab4879f0f421edc3b587f5235257e462743eb85ae0b643188c3d0b8a1a043f8877f168e0bccaac83eb18291ce62eb960685b30b6416b8b9909020cb456382fb0e721b042938a4113191ce616b832d158e0bec1908b8d08de18c42408525172e1a143f58b15060a195cae542d985ae2e6416c83350e7229ee36091228e730b5c16c8693158e0bec24092b68d270cd483942d985ae2e34237867d173218c42408693158e0bec9fa86c124d2410453d8b91162a0c142a4865705164fac16c87392a321f645c285d703f62e4ca7c866725194fd656392b78a4a2e5c19295c48d270b5c5cc8481256e1b043228692a56f0b5c5c68631172e55cc0b88b15249e0bcc3a5959f131947ee3b587b723513f1e29380569aaf16749674afb8b3a53d42b2476d8b860e042ed827f2bc20fa4123824b03ca02643b692b6873f2e6424080571f363144a138381073e3f1a55cc2d7090223ee32285270d2d20be5a892c915f51f5e9fa839f07ba17ea349c5270d251e6e11c925e85af355c8fd83230fae0b5c47d8ab90516580c19d86510642270c417883108de51dc05189d1217217544ce85bf07de44c434f831d0ffa05c43cd51fb85ae2bc43eb88fb1aae580c55c833b0ca2028c85c8ad323f61a7a55ccab9064625eab01cb01260b0c8c4eb4d5791f60cc498296030676194433d82d728120c143eb8d572c1a120cb08c74d06c158367cb8d5915e2583453185d121161ff485190b922e62b4ab06cd59069642e429e8f9cac0723ec1989602ac0b3e9c3468fa2ac070b5c55c9409060a12044bd81191caa508c77853058fae30fc237867d0fae2d6432b82d716020a2c47d9409060a18c4b0189d7260a1cc49f5954d0d1a35d2b01c7d716b20b5c5809409060a18c46ab93eb0e624c144eb5571ac222bfc19189d4a6372ae41928b5691f70b5c18294090fae1b0c24085291f7d0b6624084b909ea143c7dc42d785ae19443eb8631090223ec19d82f32636191419795250d2e55c416c54fd83fa15da16cd31b0c8a0cbc34b952511f60bcc16b833b0ca218c447380a32ae653f485c8c371782173c84587ff0efe53e4aac91e70b1a305416c8c38aae3))))) (q (q (q (ReplayFast.packedGroup 6 0x55c2cd4aa78c8a192c607861721722f6462385cf07de2a9a2dac645135e19142d885b5188e192c6078aa788de2a9a5bdc7a110061a82553cb690cba48048454a8b86762d2a528c3811fd926be19d8b68929756b4ab947b5a22e1ed4341482f88de1704a0243078c92252c5ae864912960c1c417832713b120be4a586490c96300c41789af0fd643cc2eb86172ae616fc0b883e92a923102417c64912960c1c3158c632b56197419d864b0c92252c601861b0c2e43cc808869d21162a9c2d785cf17a642e45cd8c412a9220bc0b8953714a126be183862b0d09252e32596870c922a2c6038307166218aca05834f145e252c4d74a8b8c965a1c3248b7b15162cc418386570c5644344d74b7b8c961924b438b3117de1924b43864b2d1628bc1838b7b180e4b2c40286d12b4a26ba5bdc61b0c961924b43968f16f61fac8798be296f71924b43864b2d1628bc183862b0c2e471c5bd968d278a2eaa5f1c51d0a3e11c41f78be323562eaab47c1712ad95a361f789af02e6147c3d186d12b495a2e196955cad13469c47d87fead0f5a1c16b51d7a59e57e48eb94f4ad0f13f418386490c5615143d587a90efe1b3495894bf12f94f3e2ef93ceab4b0bccad25685864e4902630c3e50b4930163fa86cf0fc713f42a243078c921914630864b180a0b5c5af8c0509fa1f8c18356838b9e1a6a89cd1390f9155fe19e957ead0353e459b47a585e62cda2cdc7a50b35491e1a092468f731fec3dc92f6a44b18dc27e8651244959fe17d9678a37b17143058605237a46b296ad08d25aa1a7c3d0967d8c1646b2b3dc471239559e61a0874925e159de32387acaceb05cc75a546587ca5192b39c3ed2a6559c617d86330ce5577e2a083a12bbd59be27c9016acdb1e9c2a2566b87de59a62e79532accf194434d56658a661162b31c8030d9e40c2b30c28b0c7e1f3ab2fc5290835596e0b5807f07b20f8c227445b8cba116aaabc321201d552e28f90350f7553ee28f833524791c7610b871ca74b1c1c39293a4a97b020c0594ebf81be52f42ec80c89b9f0f7c01f804901be135244dcf8f1ca6121c7c447ad8c661cd43bf935b2aae542a2e9c33103a910ae21586c30ba51d360b190588ba710aca7d830505e614ac7df442b86621d3413a94fb08560cd419b954b14cd10ae4b7965115ca075458094fb159a2be41f6874d04ea426405186431136226418282f30cae373c0b8817327720c6c18e89ff05120a6c1a592a714ce2b6422a85d30a8e1eb43d587710e7610ac12982de9b9f2c04125945b159a373c7798ea9062a4dbca6b80731df2416422a8ad90bb216fc2ff83fb288a3afc57793631f3313e477d4ebf88ea12cc31484c71ca313442274dcf9602226c44c81d301c646140ec947126de3afc03d815d00460084a23831b063a13e495385d5036618846b18aee8e9b5944572864325ca25bca7d8acd15f20bcc18286570e1e3e643a68ee30496510c0718e5126de061475d474d87da17d413f824114ce08ac19b83650e9a1d2c39d90a3235e2bbcac08b0b03fa0b7c6e78611030e14827cccb011eea0d9c77885f90e96074c7cc90a308aa46bc56c8aef0a623e72a7dd65115ca0bcc4b7965b162218b419394bf0fe21fdc3bf86d129f216348e28b0723ce2c2c2ea94fb2cbb1b0c2fe565baca24784572565986723bcab2bd1f3297d279e19189e6acab07f44f0565387ea117c20d565185ae13f43f19618ac9f13d43f1564d804201cc094564b8cfa46bc23886de8e1f028c19890990e3609342f794468d930d4c839417b8d921c3c0bd5649aa6e18948988feeac8f117c2ec85faac8b11c48d056439e065906778868d1df958fe4f095811381519e2ed827f28ce092ab1ec4f9256149a61429268a85b0344a16413d80ca04f2ad1c54d2b454bde31d92f695f7196457d46bb8cce1aeab1dc637238d445e31d9116ac730cc48914721808a1c829d5c2e9275552e631c94b88f67163c3d991e6ac6f16748e2562f8b8658ba88cc27f223158d61f18468abc71994af1563388be1122b18d0a30f8958be1c092feac5b16742b4562b80e611a2a5dc0c120754bfe22a94baa3f31ea42a047b1a4721ec4a8b5153a3f2454a3f1d2ff0fc553d633494f4ac5309fc137562787a64542b12c3d300a91ece3d9855aac472fb427c8bdeac430dbc1cc561f8c4213a2b0ecbe9026a28cab0dc6fb2705586631884fd256158362c6828d8bb60a32183c657180a0bcc3188306ac13176422556038c0e46b2b00c5d52c1135a63ed87d90d9a40446b452a78bb24a9a8a8c15322a1578632584ad09620e44af0535fa88e4d7aaffc1dd29c557e629892ccaa1718cca85550d83de5432a58c3df096951dea5894768e63175439855e1824e01faae5c37b0969156e31785c30ab557169549476ab7b179c138559985e60b82ab4c5db2ac309fc136555f8b5e1482aacc57b096543d608890f4aaab13f416b54f5876613baa3bc5cf2115519ea2d826ea84f19a42f08586a7fb17542c445858b3e19a42ea83ad875a161296bc2ef25ad16a623785a88e7f1cfc17053f58bce57829ecc5e127f94f462ea86690b3a1612351c6a324714ec618e862521713f1e334859d22b5041e083814a8b533f1c2d485ad27a21a029a7c5d511f54c6eaa8858aa61b06ec986530b836e4a12982c293059603fc9ec52838a92) (ReplayFast.packedGroup 6 0x300e056858d175e0c1c91c87f50d9e2ec45f3c6450d852ec62fd8bb105ad2f8e2da91f32c312f6e09f84e8975f191436180ad0c9603e43228c1305ae0c1c2c78c670baa16346258baf17ba45cc87987a70bf62ec622991b4975f4b3cb238c35241e2e925d5d23f0b692e0658c8aa98a8a497495847e38fc602b2553c6190c2a14bc9e74a8b8742578a528c7ed24711f8e91c87f50d9e1f8c16b49af8fee1b44ad28b128ae7163c2b947858676452ca7c477d864e26b2362c33b067e29a2172c327135503e63c280ad0c5629443be8a51015a0b9432286170c2a26bc53a8a8b16ca178407c8b432d124f1459340f98c8a02b430c80f914a22a2c5b286510c961b145534a8b94a202b432883070c56163c88d87ff0efe2a2a4d7ca51015a194418386450c5629043ff877f135e2d942c78a8baaaa19c24d7c0ad0ca229043fe90a30ffe1dfc3228a5101f218ac30c86150ade26bc54586710b1a4b3c553cb27122a2d32545c4f12bf22c9c8b98b4c94a302b432886450c96294434f833b166d294605686510d320c1c322864b0c36185c30a87ff0ffa201439d90a30da229442c6858f181617548ad965d03f609d459b833b05e616fc16f835f17ea0fa4308832125de1482528c7ff0efe02b4322864b0c565a02501c645164d26be5b2934f168524668799220922b45cc3fdd0352d050b963c282e50c8a192c59b80ad0f0a0b94183864516322d34aaa91da8f0b02b4328862b060e1704952833528150b9605682e50f0a02b432883070c8a192c315861506760bcc97887ff0ffa1cec3bf90a329f2479c2c68c0b22b607ec16f8611170246b45fa4785815a18ac3bed55512850b96183862b0b82194419d92a481f302b407c82d705c91dd61a0833b124d166e1a48345124d0b9632586450b3628cc3ba87ff0ffa1cec3bf90a3166e192c3228a33068202b432883070c56185417994f923ce1634605915b03f60b7c17286112c3a4b3c5d891a117e9166e0568651060e18ac2e08785254a0cec2cd4775a46a02b207cc77501f202b432883070c8a192c31587850ff6093c1a0869f0ffe200c402877f0d9e1b4459b854705e653e422991e72bae16343be95b88ff755cc32280ad01f21dd43c2864b151e0d2496287fd2146194430b817129522ec485c8b81224e2fd23c2c0ad0ca20c1c31585c128191df62ea85db15511dd6056865109fa491c07cc0ad0ca20c1c322864b0c5603e419d894309fa28cc2e092a481f303e405692250b37192c50140f98c8a2832056c0f90c8a192c05687850ef902b6056859b060e48e43f59011080a1dd23c2c0ad0b360c1c91c87eb21e603e4322864b0c361e141a595370d8605c429492bb15163f8a3c2c0ad0b360c1c91c87eb202210142db8a728efb1b0cb0b47758c962cd2362c53123ad16de19f92c08b6b17049e5459b815a192c07c8c11060e17049e580f90b362e8c3258c110c8a1fac87985b506f631248b98bdb08be0fd4b2f45b581f218ac3258c11015a1fcc3db83070b8215642c687eb21e6166c5d186450d86591c5ed91731891166e32580f9182202b49288c48880f101c5504543a6de092a203c69d16a9101619d87ba81f3101420380ad01f2175c18385c10c92192c30b861517e62f0c9e594030fe61fd436792f9182e46ac297958f171e0cb42df83e923f5101e07c8c3a880b03e461d8405060e02b491c87eb0e2a03e42eb84070a86290cb0389c92d0a305a2a1c33d01621176ad0819c880f101c05680f90c362a6c52195e52b9e0c849208c16880f03e4322864b0c36064454d95e52ada14a40e983212b660ce45a5440581f2192c5f940f9860e02b407c83ef24721fac87995a10a3d05e60b8926081f3101c0bc80f90c9602b4324845d149628c49288a172b1e14bc202445d8c2a500c203c0f90c9602b42eb8307175e2f3451192390fea1b3cb0392f9177505e607c864b015a18540bc8407179a288cae791e51775101e30a864b01f205e4948834d01f2292c0569469080b479451e417994624a445d740f981f2064432580ad060e19240bc8baf235614bcac78b7f2b42548a0bcc0ad060e48e43f590f32b424aea07cc0f9015a175c183861724721fac879960f202503e632580ad0bae18ac30b8be7175e3b448df8b7e815b191462385b7032216d42028c690c96303c1838649015a316407c91db17421e645ec852f2b1d03e62db8645188e101463481910b6a2aac2cd864b181e0c1c324861909e205e407c8bd882f3303c297958f2ba62e84292856314a103e630c8615016245cc3cf87a30ee21c6490340ad8b6e19142da8aab0b36192c6078919122a0c1c3158c3116d2316409a866308de19f42a484f324ee476c3c2878d0f0e428c3be87cf0e321eac8b992bb0f8a101c07c828f033e150c0bc83f106fe1b14056877508b916de2cd8645080a31a42eb864b181e295c62c834f2c0e14a4618850f09e63f7a2dac59b0c8a1014634864b0c361854ab695e52572449419085292b65166e322840518d2175c3258c0f0c2a0cd435f8c590b360ce45b4459b94ae14d42998c4718622f642798798891b185c85c440788da13cc24444058c8a26bc32285b50c960c1c3158aa7188e303c5d08919122a0e061f6846f0b860e0433d85490f721fec8ed879f0f3a1edc3b585b70eb6445c20384050b92123411183d101ae)) (q (ReplayFast.packedGroup 6 0x2ff40ea8c3b0586274a1bfc46d18b6122452584c315421744289953510021edc1bf8b9525ee079438745138912066c57e86912646190c5fe89d303a61db2261c37f0aaa066c13f8247059a519a244c46d0aaa066c57e8b55060a0bac261848915420d2ca8a44c398b21b0c1928f9e891311b40cd8afd06fe18f45aa8c5b03362bf44e983230912122e34886950c86149a244c69d0e1e1ffc0f2873526b50b0e0b982c288db2d542aa819b15fa0c1417589d306460e9c1a7951b2a2a2a821bfc46d13a6066c57e837f201e316419486c316aa0c141758f9e88db274c0cd8afd06fe403c62c832911ee23cc5aa830505d635641c29131062e0d3c1d3c1d31de10e162eb85be86ff274c0cd8afd06872ff408c837f0c361884312959706850dfe0cd8afd13a62ff408c831d28420d0e4e9819b15fa0c8c5aa830505d63952183c32d2ae60a4c95a91d9204e55e2167c08d0059066e1499573065a502c19a8343059e30ec1838c5b069e2d54af28aa114962e541f681712ac6074c0f281f70a3e31343d187b90e322ff4abf819b179a04d461086670a5e343c968430785260d0c19682cf18762e54ab9956303ee31340b881e50b8615745fe830707da53eca05437da47a147a1a1cc3b0bae316c2ea8c530cb217645e6940b066a55cc0b883ef2b890b3e196940b2ae60a4c05689d3059e316caf2834f2a3a427c0e98343014634041938c588687292c55088f711e6534c85c802d01962f349c280b10d6637fa167c2cf06fa3164051834286fb502c19a83430a9e153462991a518990d0ea05957318760cd40b890b90b7e2f341f495c4860f196432d8c5328323082167c65d16a90b0e95d851f17fa0fb42918b94857f555462d84f318650ae6056803d00760b220bbc0ad00de00f401d806d2a7504ce05682c5057e0b2a07cc59d242a161a07ac1712acd02b614e862b060e02b415c82c30caa11b427a80f90cfa04cc2e0923925061fcc3f887eb0f6e1d6c3c3877f21e61654244848b0cea19c48b9837d01ea05542c781770982130c1d382cf275e04da0bbd17308da130495d83a702e64f7a099c29d0c560c1c05682b9058603e416b85b509ea11b432a86490686472c2a287ab2bda144c3ad87870efe05dc099848909164b4c338837d06fe046c2c78384868719141a18a0c8c930b0c15c80ad09ea18acb2792b08b6b13d43cc40f981f216d42ee80ad05860ae430a82d711f61eac97c45b5815a0b0c15c84f5060e191416b85b51756310a2dac2b9015a0b0c16b83070b1e1ed21a1c7e3015a0b0c16b80f90c2a500c1a1445d8a523ffa1a1c2b9058602b41a1964f2c310d0e50183430c8a0ae416180ad09ea0c1c315857316c90d0e30a80ad05720b0c9a787ab09ea151215cc307015a0b0c16b85b505710af61fa963285730d0c3228b4d0c8a03e416182bd015a0b5caaa83430c2a117438a82b9049e0c1c324864b0c561e648ed8b812b1e2c9a38ac52f164e1e645a64343857a03e430a834308bb14cc8654343860e02b416182b905ae0d0c32b858f22a6545a1a1c0ad05860b5c3228aa706862894b0c87db134a2f1485192bc868702b416182d7057219141a18a452bd658621a1c0b1068658643ec871508b92a9e05682c32aaa0af415c824f01f20c1c32486450c9614bc553958f173e476c6214bb1a0d20842554c32d048d0af63f18645015a0b0c5a180f90c960b5caaa850f2c320bcc3f286d11552502c1a78a3f2ba20c8412382bd24992aa63228b43057202b407c82c305ae58643f286d1066e0bcc30d82752bae0d7c51f8a8f86422a161a78316932f09d42fe42b985721f8e18387e3058516d660285b485730b0c05686450c560ae453a82d72aaa2aa215cc0ad0586555407c86450c96186c30a956d069a4ae4af28171224a0ae44cb850f16860bcc77d4997aaaa0b5cae795ed169a291417996588b2b0dfc2ca8558928f175c2fd45738caa0e8c2e58572858703e405683070c8a192c16189970bae14a45478947150e0c9c8bc87eb0fea43cc36789471512489c542960703a627ac79d81730a5e147c1f78a7e951f03e41a6940a932f0b0c07c80ad060e191432586150bae14a44cb89ab17da0c9c8bc87f50d9e1e94b03922717bd265e2eb92390fd643cc5478bb12806581c4cb964513512ec60e9892d067a2cde4a58f14951f58543d2c1d32c150b0e322864b0f4a0b0c54747a581f2192c32280ad0c36185495c95e52ada0ae429491250f4a3bf2161c0f90c9619140568b3705e60cdc29482c3069e074c4a5d5831e7d0b0e7d195f51e2903e6161864b01f226d43228c13129602b4183862b064e45e43f8877f29f22ce25d7c65521b92c6e2ea92228f6b417c92e92f88f0317049a69238891b10242fd42c3815a55543c083070b824f2c4a587f30f6e18ac3f8875b0efe19dca9386710c16195c24581e505d2044416183210f6a123407c8b2927e62d3a3c0c0f90c8a02b45b68c4b12960c1c315955508de1e045d2861725621f6c851917321722f723dac3070b82252c07c862b0f6a2c6a528c5fb0bfa03b4234494b860e2ebc2e080ad0b1e163407c86450c96252c5fb8c450baa4f2c3fa86cf0d862ec24a5c64b060e02b407c858d175e252c2c78c0d0baa2f9c2fd8c0108a629442a3494b860e2ebc056858f01f2300c2ec85d517ae48e43f590f31295) (q (ReplayFast.packedGroup 6 0x83c0fc8b0b04d93326533827d0b72153c05e8cad209209b40e7831119d132b613e8d2318cf32f4585c3111959299e43c854f0aa6084c13e8d23065a299c1758d5b1a8634b41a98311043233c45858cd319fe06bc64d80d1285a1bce379827a961706ac67f442b88562c3a4f3c54f0aa60ae6118820e84fb09f46918d5905d6348c15c8d5905e62c3a15cc625063a35644f3854f0c2e0ae416282c7219e412458549e78096013466a427d84fa028cae089e71621317e6678ce50ae2336a489cced19920b54678427d84fa028c489427d8c4a0c746918625057209f418b90cf06a509f669186250572185c16380ff212a02442a782c5209216e4137827304fa0d2c94d94b5180b33fc6f58cf896174a6c66a48799a4618942a6854f1a5e21e418e832119ae07f462f89e10146090cab98c67161618d42e0828b05d633c463e81831809335e2a78553049e084c43c8d231a5a55cc56048798a9e154c127821310f234c41a981a519f121e6697824f1a46153c43c81fd1222433c1a98d5b05aa340c66b815d225934be127854f1a5e21e40fe89111a76433c1a98d031a8a25041298c9c9a77093c6918625063e0d4c69d8d4305aa33440d58cfa9a77189418f854f03fa348c129957316160bac64d81c11ae134be2a78553049e084c69883530a9e154c127821319f206cc69d4cd599aa0b546975147a28e341a470c54d0aa223828a3ccf90ae2344288bc5c10c6a52b491c505f8a9e154c9ee4d7f9afe155c68f4d23a66216e467185fd20be50c2658cd23090e32c2889c16d061601f428c50c1a19e54da671c0a30d85244e860892090f322cc48981fd10f10ade15b8ce2a1bb349468850cf82fa05fc84a50c1864e20ea631cc631a99424e31291f6a12306f418e5083a2f65162840c1af209527c653b833913e1419631285530aa221dc43c9091063d417e0b48d12a06b08ec3225013a0ee344a6c3c54d0a9e08f46c34fcda82e0e626c3c3e10b49331e6c38cc69f5f154c2a8806b2b913da615a824a978f1f745e34eaf8ca65302703d171195d378e03b80750c8936b611082251a2d34761bd84b2997b34746ad82a3197934ce20a83989a2b34542ab8d3298a7128c6294d8382ba073a6b6c5b92cb9351e27884b29a5345a48bc4d25a7c233da06dc0db00fd318e65a84871a8d316e11890b098b3187431186250c2e06ac0d2919c98a70f7ca554b078c4a185c164854d0a9e36b46948d77198e0a8c5834c4d9a4a155c6c14c438b7a188c2a685510c2e0f741ef841f09620e72242c105090931062c78dac987730ec0cd43ad8b3e0eb2583cb0f160e163c5854c3b85ae300257dd11b21062bea610c62d2219304e16b819a918b0b5c4624c0d8ca218c4aaa89192825302eaaa8674980f11d48674c05a5421a0a3b7c7d30ede1f72601c47124592ff62138fcc97cf01940348be70a2d2f5e22a8bd697cf199ca278afc97af47e45e6d0a30d9a46b430391c6978b1764027804907ea444a5d8c65320c92eae2e79666973f378c2138eae972b019403485169703064429e45dd8bba19943934b658bb210c42fd4b558cba0cec8b04afd8096013c2774aa783f6569a550c621228d292e17d959e8e6f18e49818737297d280e13387e693a7013ca4c48fb83f635b247bd33d27451f8e1f787c5229e0b0a3dcd26d1ed11ed62bd84e68edb0c147d346dd8cfa11bc31f86dc8e630cc498f86968e2b1b3494546bb88e255ba325c59d211119261eb83b88587197c161445188de487a05fc3fd017e1142322c54f0a9a16922e1c667249e574a2c3c58b0b0e0dcca8845b5815a08ac105822f0589165614c831e8abb0fdc7f74513858a130e1179340880f02b416582c7046a497a1bfd01121e611c4aaf909286870e8c7d742c38b9642020cdc37f18b20cc40cd8b550586313419d93ed18b5066e1a1819b15fa0bac5aa434393a60dfc62c833103362bf41a1830506463e5a1a1c9d306fe3164198819b15fa101c5ca900f068511b609694212639101e0cd8401060a274c1618c4d06fe316419890410c82066c57e8323074e0d3c1a58b5518b62a84203870f0ba217542ce822b20d642148e787312b024ff413a8393071e0ed421785fe86ff0dfc525819b15fa2d544e98329187605cc18281d305d60ce423683a68913093c05880cb1be5101e5508b5518a607f45d88f5686ff274c5aa837f18b619740cd8afd065218e434287eb20225a0c34e8bcd2a722a821bfc19b15fa0a2c19486390cf20d3c61d86850fe21fac879837f28062f34b228c210a6613b21bfc6670cca30847038c528587066c57e854905860c8419889d318b219e42e0837f0d8645e42eb87eb21e6101c525960718763084b228471179a500c5aa864f2971101e1618321066231648bc87f70da2066c57e8b5506724aca1bfc2c3066231640cd840706fe292a236cef306223aa2203c2c3066231642e0819b15fa274c61d86790a92101c1a7912f0d76314c610865f08e252e45aa440785860cc462c85c103362bf44e991ff0fd64044190863d18b6101c236833b16a911b662c8c3b21522f348608fe318a6203c29544078696101a1bfc32115fa0dfc8bc87f70da24acc5aa437f86722d52161c19b15fa11b462d848914960d0426182c318b21b0c19283531f890b0e2368c5b09862a842e88489149654d43fe90a306fe) (ReplayFast.packedGroup 6 0x18d42e0854f13422d9c19086830fe61edc459855896cf028c4d2854d133e2d9c1264bd587320f7c25848b38b1e268a3bcc6af0a791646118826e812f33243bc809719d216446868bb70b7215342a88e2928722f4c65781851a02090c2ff459199d2010405585b90b7a15342a88c750062381c067818718a634346808d0b11c2348c25382b71e4e34242258d07073a51e467f8427080234440ac866f0b21025e3bc8cc917aa33c404b84a7295601dc5324097999202ac2de8097007e187431186250c2e22cc087919d1f5e34be03281d8916702ac01f804b19e222cc312931718b20c7a459cd231c52187431184e5116613aa691c8e1007e16e42de86230c4a15342a7804f0af642bc2b19199089a129c26f810e99e3310c9cd85bd0a9a15441cc841f01d6461431194ab0c2e12c42de854d0aa20e64620841e988700fc311854d0aa201ec03c806500e605aca558c4307312f563bc8cc901c615342a88bd508324e541cc4bd581c646140718bd503b200fc311807b00f20194a558c43abc2188c30b83910962058ca29812897ab188c071854d0aa2185c1ce8399015212c403d80212ae604a25ddc41918cd2ede2a6855107ba34ca3bcccf10ef2348c5db8cc917aa36825dbccc90b7a188c2a685510c2e2edc62194ab073212c4a6a841e976f02ac66485b90b7a153c470844d0af62edc5dccd95084e36325dbccc91c52153c2bd86230c3a139469788070a9a2edc5dc8bbb199238a4311861d0a9e15ec272854d176e15446d483e119b22ef43c0c6350f0134be0ae92de9a471de46874bd58a9a1544046841924ce51ca167c04b020a0b3a45dc8e11a191de66788cc90c46185c3bc83dd11c252ac2588d0d034e4f4a3bcd12519921de47148d0c8ef334240698cf1195e02ac66485b90b7a188c2a6854f0aa2185c68581570ef2109422583d5215e158c1cc84b909be14bca0b8ccb04d231d40788189010634041888d0322aa06649ac47799a12342c67888bb19921874311854d0a9e15ec68384270ef20b3c08284eb199612f45db8bb917a634445ddc58f17752f4e311854d0aa2185c1f08fcd28f11de62a78cc90af6341c6858cf1195e15342a88c75031234046868d23073210046848427079e32bc0ab80d3006601042a6854f17a61de410a85a497a7342421383cf01a601046888d090b7217fc3bc823f044633da2c8c54d0a9e2f545e985910ef1348e69183911a261a342944d239a263416346852a99e3332407f8cf1094e34146918d2f1a1922ee6848d0b015616e42de804b009e338c665844b1176341a697c0ff19e2129c2de854d0aa2058c0d38d2f0732413420f4d2f82c6069c9324d2381fe33c42538da09a0b03fc67884a71b423434679c163034e46ca678d4ab00f604aa676c1a103a102769b3809c99c71874311804b009e13aa430c2dd10c1336e024929c99ab059ca2a498f8a9a153c4c74cc99a0a3614656c625224a074c654c1b3063d319e051852a9883058ca6d4b6b8092319a5b3c1e5222d19262a785510c910b3e2a9855100720b3a583c22d04bf097c8584aad899e145a53bc0eb1b0527fe041809c93e3098c9f349e782d25642459c1ad03a522b6022821d0da921e63128617047e0b1c6594859839e06bc18f427d835e44b2134c0a304d2279c65e8d6c84d309a419a85b9115a22cc4f8827314ee21e413e8d230c4a0ce442c89ff063e0bac2428cd305ba34b253bc5b90092013413948b3915a09a419a90651163459465648ad84fa0cdc134487984fa09a419b887904d20cd483289f090f309a419a85b90a9e21e4824956090f3348c3128617059209a419a85b910f2013465e827118ce0c7a43ccd230c4a185c1648269066a16e41368273009221e217fc2dd19a509f617f827d04fe29da43ccc6722bd0bfe2a78b670a9a2d841348d2305fe2ab46b983591aa50bfe13483350b72279c1368a7704fb22bc4598269066a189419e831f219e283a134c0a31a4609a443c827d160e344c2a78b67115a22c42a68b610b72189430b8b6d14ce170431a858d13ce35f46bb8d3f22f2355411287f30fe21edc3bf95270ab207945b58ac10ca60bfc17d86710c020b240f483cb01d6058c36b81cf01a206bc654427d90f209a430b83210d2209f45b64b0790f22c1c81a807b20252c1e43c82690a9e2d9c2a68b6118822daa556c58f16d521e6134887901462db243cc67f0d8509f6193898484d3338c1348cbd04fa08fc43c8d2319aa35dc5838d3f05e600ec16a8cc91559335e2de8243083933566718269197a09f411f88791a46189430b903500e235dc69f82f315820b5455682c91993339c656929a997b153c2a9822d041d32b6656804d0b720d2c89e8cac88571b0c689426984fa09a4196842a995b18948604b0b9996064c64a4a678b7217f2134ca6704d20d2c69181d305d633fa134c26902e2244e312831e84d316e4533918d1a46153c134834b04da09c4679904918ce32f2134c29d0b72299c8c68d230a9e154c58588f504d209bc107807920b20bac678426998ce33cc134891298cf00ec2a98551012203fc0164b0b853a299c13e854d0aa62c2c633807903f232b2585cd230b72153c138826f20922c2a633c5b914ce463413e8d2318ce332466a4c678a9e050c633803d20924254048891299ab0a742dc854d0a9e154c01080c500ea)))) (q (q (ReplayFast.packedGroup 6 0x69462c89451a5d07a67148ca281fb33241f0854d0aa20e6406d803f0b7a037407e81e9073a38a40b5841f0352075a1ceccc90756036c0f48bd30bea153c1c8c4ab049107a606e862502c62dac42c40fd8be60eaa06dc3ab012e332464a80db0bea361c45d8cc9012e325407e80db07c2191467f8d09195e05542a8854d28f212041f08399009200fc2de8553046208dc67c8cf711160e446858e29083e022c01680ef023e07a437f4391808a33ec06c8caf00660f3c38e40fd8aa2153406d87e928f1036e45d825f090a34242a6855101b6035c63a94391a19036e06d8cf7160e33e40ed80df090a314c6858d111a120f441118035009200fc2a98551072231d4045802d01de03f466581530e420b54a198cfe872333e40228d111a120f4467b8223006a15342a883910dae1ca44ab8cff073a026467c8d11044616f42a6841f094e158c3a0914726d6332a4abc09904724d24126439198a6342c0ac815319fe332c11c907112ae0e443a049578a9a15441cec39d0fd3129c68644859a2234241e88caf0fd231d406b825f090a05540ab8cff1b9e342a242c0db19ee2c1c67c81db008a34441118035007e15342a886d50dc61be42428ce928d6255c9b94485960e33e406f80490aa615440488485005a332c077872105ba27c46814957890210041ce48ad8c4a090c18b47e992ae516a06dcd0d1a22036c67f8229117634241e8854d0aa238a4685815904be21e4120823f094e2dac63a8d01073a158c67480d70802341c0c380470fd1097e2dc85fe81b7344445d8d09046a4feca1a829d056a32bc06d8d0b02ae343412f841928b5097e0198d0107a231d412580d703124de4456825f19f1036e024803f0b7a15342a883df1c5205b41cc80db083d267e11e907091670b0471a43ab999222cc1d580b6916733244708da68df716f48a441a98aa61544024808b005a188c31281a90346043a1d5c3e10b72267a05bc5b90bf5025e6648097016e0eac66486fb181252aa37dccc90df622ca4cfd0350c0122ce45981d2928b187431186250c2e018c071919c916718942a784250af62ee40d38ca88f27365c2138d8e8df7332462088e101d6188c30b918509610eae2a784250af600fc30e86230a9a154468384271a12343c1ee88e1176e52ac1cc8c750902100401880cf29421b9437d87930756314c68583c51166332c27584bd29d6054c4dd82150a12164c3228d10916702ac02580fd233206dc94d43ab8902188c30b8caf09624e0c6658161155902de04b8cc9016e0eac68388b30a9a15441ea83990ac6153c857857b015616e42de844d09be332c4a28957883234324a2c401090216f463a841f2942129c372961b195d22ce683854f0af610d468743ab999215342a883ab07ba23840758bb7073210044598c81191a4da2459c54d0aa20f741cc854f08be15ea1d5c0ab199200fc30e85b90b7a188c312854f0c2e22cc4a2804f0af642bc1d5844d1c4e137c5e98956928b16f42dc80ab0896153466488b307c2153c2d280ab0b7208ec1188d491a6a09bc1298944916702ac2dc85bd0a9a153c4cf83ab089622cc6c7499f815616e42de899f0896363c2a6854f1165267e01f861d0b7216f431186250a9a153c2a88617009e15ec1ea90af0ac611341cc8e2709be505c4abd12523390eae2dc85bd0a9e15ec22690af0a6215342a883d50732158c25389571a7502de04b80ab199216e42de854d0a9e0e845b383ab016e2eec2258d9711672684459899e9777188c2a685510c2e0f7447080eb29560e642008bbb26d2064463f95e9096131fe0b18bbb0a9a15441ee839908024da40c891b297772edc4708c868b2303ac0cb819318fe509463840b7874202dc06780d10b222edc2fb8c7a816f15342a883e1073210041d080b70dca1bbca50859111c203ac5db85f718f62eec05c8c8d832234ea5ddc24f04a6316c63c45918a9a15441f08399015616e42de8590816f15342a883e1073210041d080ab0b7216f405b819126d22eec2c8c44b1906106462188210eee08ec11885911a96094c69b4bbb976e17cc64640b7874202ac5dd8d2b016e020c2c888e101d634ea05bc0ab074234ac5dd854d0aa20f841cc84010a9e02dc37686e3013e164407581d700f2169269dcc4303a116462a6855107c20e642dc85bd0896320c20c8821188625142c887769a570f8481a4bbb87c2093c62d8bbb1a6e094c81a8d4a9777093c62d8bb70bee2eec0188c7904a631ea5ddcbbb01d6093c62d80411a5634ec69682250ea657a469c4d3b81d6412a5ddc0eb0082094c2fb8bbb2096350a5ddc21b0ea657a46a64753878a537a1d5c54d0aa234241ee88e1176e52ac1cc8c75080200c404180cf013e4da437286e103221bac05b824f0756316c67c82530bee33ea1d5c6fb0ea612040208d11078e2eec6858c53195e4e0c66583ab19fe055411486d88757417c68883c70742451c1d584b926512eee1e380410c46185c27894e1096233fca1a8cf7044653ac94d8cca96cf0e8404b80ab0b7216f4229844b16ce332468683a10a9a15444cf8bbb0b1a0f8466c878113492eee2a789a10b72451c65e85fe96cf33245b380e31776310c0ec4d338a660742698c41918120e625b3c09716cd348e253950096cf0e84055845316cd33c66cc84bd19c12d9e2de85b9089615344cf80a3134a) (ReplayFast.packedGroup 6 0xe2445444858662048204ec62d2801020e04180cf013a52f20bbc29302ed0ef68f9867687131904aec42a3809a01242dd827284fb0f54b10420382fa0a6ca9b420181c20f5c21c8c6b076d03f60188041283d02be0cb87d481374c84056945080b3124c252862880a3304c4d6400f85de49ea005c00b001e332c06681d900f61212005c00f0016033404b837b0b7a33940288cdd01a603646488cd10116516c58382410836333c66683890902026a028c00b00a2105c633405199c2003e00780cd230a016402880af001e002c04b837b0c46189430b84ad111619241008d991b1633c407e82410bee0b146d19423128a2f9207ec00f00b2080402880af0016036c12380390c4a185c62082c701f90806057888b0c92016404b800f0016090c6a78d991b1603446788ca328b6100410084871882330a100c09725fa1094a488da083b7105c29540db9a9e034465140af8016016404b837b0b7a106ca2d8d9301a6328a02cc059001e033404b837b0c46185c04d91850965026e051852880b31bfc0074051801e03349d1400f80161894101809b040633a407b80db19d2002c01c80cd012e0dec2a68059192a2c2c068808719f609042fb8cf721ba32f4007804f0c921d041eb84351116071426a8c051411003e04b8d0706d63444028805b006e33e48a381db001e1b1c3b38723282202bc1004203801609f41018d0884fb002c06680d301b2325467d89f11159080ea6b8d0c81b7002c010941b1a19026e68480d919f60176121831c80b300e42a9855119b5002e1de80d511c20a8c44586490016352466880d51a9a12f40678c9919f6033402c816303a206c46a8405981aa033c64c8cfb019a025c1bd86230c2e12cc65a8c631352060c04d8cef25fa068c21291cc80170a8c470888b0c920ef406780cd012e0dec2a6854f0bee036c0058cbd0f36332c64a8d0b1a2233e48a38d0705ba12f46818c2704c634949f394351c0e26ea005c0db077a033c066800b160e4e8c64a400b81b60a8c2fb88e11116192402c805d00b6025c13e879b1a1633e48a38d0706d612f41d494870eca002c101427d81b60a8c2fb88e1111619241de80cf019a153c6658c9118be412c0d88807167d036e15185f711c2222c32483bd019e03342a78cbd01b61fe413e8cdf19ca334c62f87e88ff31fe467f427d997a17dc445864904fa310442c47f98a9e342c68891470fd319bc5b1427d90f232f42fb888b0c92153c2fc8d9f16c62d046c484bd100e1fa464f40db997a30143fc80db0bf2339c16a8d3e81b732f464d827d01b5222e30e8623117613aa3fcccbd0bee185c04b837b0c4601ec0b187f9096621e432488591206222c4ab8945194e327c25e8be49207025c1bd86230c4a153430b8cdf19ca32ac6668cd312064eaa4abc623012e0dec30b84b3111625144ab8d3d05aa35ca4abc54d17ca240c4038135036228ba4a2c0970a9a32c42439555198a50a42ab8c289117359416a8d3890b3188c04b837b0c2e12cc2a6854f111632c442c8d89128a3672445c6250c2e0b242a6854f16622ccc55987811a4d216604b84872aaa50a45a042a391c20ef406a80cf01ae033404b837b0c46189430b8d0919ba32846a58d91160e34dc42c8d6105aa222c0b184b3198221e416484871a420a8c559488b8c4a222c0eb48598c4a05a4840885903ad23861de88e101ae342406a905d1a9525162ab8b5a91c303348c288e09207025c1bd85571a2a240c16a8ccc91c30ef406a8cfb0ae317e468943bd8ae2320463a83bd1912389c0d88c6d01a6320c32488bb87ae1fe2445c1af10b3068c18f46ff82c6164606681d8877b15c4640854f0aa2322437f86490b220ef237fc571190232247138c750a9e154487783b70ff216462228c8301a631b22b8cc8918ea15c463681b103a515c62b88c7118ea033406980d1190631ec2c881d90bee322c63786250c2e01ec0b4816b0ff221e463e82c9190a528c63b459181a231ec63a84bd20ba32122b8cc710ae212e425e8c89190a164463680d319aa320a2b8c571190632240698c6d0b2331d406687e88ae331d404b836b18e2016402e885918da034463d85f7191632246798c7301ee164409c87090ec20ea42b886fe90b331d40668c890fd3058c0d881d08f03025c1bd8d7f0ae234523a0c54f0aa252da390c36b074907fe0ff81368df7089c11482230df6350a38ec54f0aa60854107942a8dff32f463c43c7878e443a37dcd171ed24fea336c5f31b4d158e4c78992890b01e432243ab80ce191217fcbfb0b1e2fe214fcd9d0cda363a06dcd2d05fe356a04bccc901b6025c14f8c43073b03740ec429f81b6025c1d58cc90c3a16e42a685511812336436181d3035e06c435f40fd8a9a154c0fc926b0352092a04bccc9012e036c07e829f194615342a881d31a62025c66480db090a323c63681831926069c652429f994623847148485191e00fc311854d0aa2185c60494ab07321204a0b839d193a074c0c8856302ba05a46488c9b05a60a7a2b1c5b903b203a42ff448582c6328c25381d900ee52aa07ec0db199215342a883e128f20e6407e84a70df629920f4c0f722a103f666480970756036c07e81e907c217d464c8d87193615342a894790b1a00fc2dc86230c2e2f4c2588cd9073a32741388c5b192e09441688a750f0229c21cec1d30356)) (q (ReplayFast.packedGroup 6 0x1fba431c6792505216633e922890ab1984a8c484d815a54b2422c669279d20aeaaa96228fa702b498247c38f864b923e0c63327d51ef631992c88ebb56747754723806e512a08dc0f10235157e056855e8cef0cc402b460d8c7e4c622e1c839103e49e441b459f8cd21c9a2b4c6150c3213aa0ebc06500c6075a2acd1af23761f4a2aad64722f608ec22f85d907ea112467e83db0c8913fe22384410b7d0a860c282a0859302b416444ef899e49ca242c4852aaa066c2798a3c890b28b451484f9146110e68ca8fef01910e960089464818b037c8fa80c507ea099a02cc16700b2026a004c6f10ec202d400483a4877b0dac1e08386877310e406243978946059c6b3438980621b6436586e50eba52841d2840106d20e5a1c1d1931245018602384ff09e601821aec293283109ce1d192d284a303042f3834b04e5083600885e70cd20ecc2c594bb017e0824862919b028213ba0f3c62d0c6e2fca0bbc25504a63d9a090ce111c120944711407188f20602037c0ad065a0b12036cf1b06b23c0a035c3cb070500fe0a981511f6500f60da91ee8077054c09c4039865e40b2017cdf31da6094c77140179df237cc2138ef6802b1754232859f0bf500460bb8011111e121400888950c5a005401787f10efe005a017c011090a225480a8120802f53e443d40158022223c008858d002e222401d889922ca0054037858f10c62232008c48500764594036806b00de01c40088877123e247417d83250072163400b8909005e09d4adb8d288073121401d891f064a247417d8639007a241c4158038807b121401d891f064a18e48bc87f10efe53e445740398076121448e891f1222194c99b8672805f00e401e8248802f00f401f8568802300f401f80170ad201bc036830d0712004400b8865121600548b2820d10e224043e088a4802f01bc036830d071200442c6802f12021c8c00b402fa2ca21c4415890b1c4a229200bc32500de01c42aa85a522f200e401e87f70da2092413a85f506ba0cd48974011864a18e4037807105f6005c2aa85c122f21fcc3f887f70f6e1cd43bf86d1077216342d286732a4e156433b860b0c1a19540f383cb0552055c1de85f306c20d9c19a93a90022576c29988b927e6235a008d16500da01ac01780110186075c6f991a30082095439743bda2f21fdc3688a37225d0ee617d8017064a45e43f8877f23ce01b403583b903ae455a1dcc2fb0bae01b4038886511e2581c28b88dd1b363e6200bc03d007e0ef42b483bd05f6175c8b2806d002a005c037807111da170c3de8865041a23fcb0383b90a2e236c27c8f5d1f6d1ef68b2886f00da01ac0eb884d067a3bcc3578efe8b874594437806b00221ef485e91590b851ef6476806d00e2145c43f88da8b87031c45e921110990ef6036806b00de01c41de886b10b223ba1dec2fb0b1a0c9431c9165077a170c437885910cd170e31c832505f616341de85c30f7a236c99b8bae8b8718e419282fb0bae581c2e147bd90b220ac44f8e251199170e2c683bd22ca01b40358039002200fc06181d70b8620ac4268ef51e0636fc6f985f3016210f477c45c38b1a00f401f806f00e2169442c856d0c322334422933b067a0e847818ef30d5e170a1ded555077a4afa1c4c48522ca00f401f88730f7a24144158569121a163471283888f7b121448b82fb00de01b41868881007200f401f824910aa17d46cd87bc90ab12148b288730bae01b40358011002a01bc038820b11521f04486854f0cca488c917912f0b7e10fc833834f118234cc2448854910301b401c803d049241dc767487f89f23ee2435c8c511e521968b2801500de218e105958690bf1954b254769ac5e1da48b9485d83fa0b0a40dc1831d7912d6056902c8077048401d8331122e0c8425a803b007200f4328832d0492225419f8a4104ea0bec89d448d891a29422d4c749148112d62d484b52a4916a62d484b522ca2174036806b00de0764438830d05f63bc225ad16500760cc4439403b807600f425a80ad065a40b225ac4b50b530c8409044b58b52217c43185d1103612d42e292170ca21974452485f8c6a18e442f4863903612d42e2916510ba18e495291650ca221c240dd1651e8912d62d48177096a21fc8b288630ba200e401e8249064a09d4835889c896b00e401f95fd096a206c42c88a10b820cfc8b288649037459419f8866896b12d42d385c110be18e435087fd0d9a4c9a25ac039007e57f425a88812152221a25ac639096a48ec40d44b58ca212d2432c865215221aa25ac039007e233c25a88b690bf220c42c88889037459401c803f29ba422c43185cf2bfa21922d4c5a90c6e459442f833f114a1944a6e87fd0d9a52fc40d482b807a00fcb16473783fa2d522d4c1770b52221c19282eb05161cdc41545a98676197431b916500da01ac03780710b520a2c42e910d1029255e14587f8928b09d484348a186762282481c4871fd923a614582a691c3010c8e948bfacc62eaa45dd02120522eaa456c4f10a8912d6afe84b5122e00f44058901117e170485488e8896b01b401d803f00e2190c29184af27aa12d242cc03d007e191c2b647f98a92450a3f4d0372c891d9e23893f28ecb064c74047238e46223c17588a48e470bcc17d887a8dff185430f84b48d8f3ab46fb8e7889ab3924ada8eb289270e8c83d43899142) (q (ReplayFast.packedGroup 6 0x5560aa825c99df00cc01b80311b6d154ea3a937f0aa532266448e3702a238fa01ac033006a00c46da4ced862a18a2673d409033522be70088af1d05337e1ec91b0996b0fd422548af83323c62111ccdf0445227e30b889e821f043c4574c6fa3a20b32022c04300891b1e3638c6f1bda06647364cab996a036465545538aa618a2670c37307691d1e01a8557079a1d1a022c045008237a2111cf4904463ef266fc22104523d3266dc04319b53376026822d00fd225644a8f1a9907320c2754cdb8082379a644c155029e39d2642cc891909335637e86e728d5334e026807e99a322e481d4ccf9be2033c6de4ccd999a035c0698dae999b37140678dfa99933ae470181931d09331619b887e99830d440e54cb5a6964d147074cb19e260d6c7814cab81a237ea654c41528890f5602783d500fd329633490489943034406a8dae993f03c409d4c9d82ae053c73e43c7808e0f1a64dc1b521a932661b7802c992f1f349899382992b0f649a84c9382c2145a374c3c906d61ba2648c6af0d85323e2de841c8deb109ca4b86f50e4132360da929a856702b41598628843b323410e822704323d8210ecc8d1e9e08747bf4c8d843608a41128f5299173d8c10c8f80991308741148ed2990b3b7c10d8f00877b1c041de4c83836e1392640c22d041531fe2378c0c905f0a6c4174c7d88de181263dc66909d531e6954966698ef0bbc0fe82de85eb0bd417081530ce931ce0c281871b6531c68b58e4098df1b1c0cb81951bcd001612980048ecb3ad43b28dfe8d731adc0d986b898db384c2138f8a9037206c6e84c6b88aa15043d587a90efe428cb01867498cf11bc2d68e5c87170e2c0164c63916e107262fc47123be591262dc665216d3166458924a98a722dc2df4c438c72430a46dd4030bc6187476843a582d203ac1d2439f873e236a614d2970d39143623a850d0965309e07f930e981716f42dc844a8ac300cca1f4001808652cc05a80010d950f8602783db133d09860ee8261009a0f842b085bf116e5132059c32712321fac0594c058cc626125f2cdfb1dae094c7744bd39bbe3b240c18e6697773f24afd8fd0977306247254bb7868a02225b5c6632c952d9e5b38a5d069227ca5b3c345068e27a216fc65d05bd2d6e149832f06392cfe2d586070a352cce1c087a123592cc62a387ed0d0d2c2e31484ad06f6025a583c29b02fa0c622e6c5cd29f92c0e07f8180955b18c46054aa182e640dc28f4a7d85de195c33a4a71831236fa528d0b304151d6e3ad92e8911b0fb44464a37846e08f41644a318b8a4fc48d74a2fa96212c2514c5d70d8217ea510c2c5052a082a453c0e7288e5272451c0dd16051d2619d87490809226618e93b90c4a1f1e14d89068107065c04145ad8b5e16b490547bba88e51c2374d46d08061ba2302d219070107fe302860b113102ce34386850b4e1814885400787021a7c35087a125b5001610c93a50dde02cc002800703fd14460b384a30a2105160d681448e9f0d3c3e3468184660b122d8c65d07021e8433d846f0a3616bc2d9908b2cc21ff21d6c4cb0a6d0e06340836310064bc485f87bb06622d8c0ea86a10b621a7c32d86050f76439c45183812a510d8e453880306c654a434f436390060d8c97886a10f761744539436390064bc485f8a2110064bc43408a29145e176c291874f21ce1a7c35087bb0c16193c2d7851b21e61e9c1d6868d06c50eb62ed87270a9e190c7f78b41164a0fec1d684751aae08342a283990c52547427884b3020223b2517c7bb13022d041ae832315791a0640192f10fea1a7c35087bb0c0a169c3408b689453200c97148a788de200c34f86050d4216bc28d879d0eb6566c32d87bb21ce4bc445392f11451229e2d88381964a2d04453880f1aae2c5c1c08b5c945342fc510c7bb16c528262ea85be93e3118c8b349d3a056518a4c7c23b045a456a4a0c6430965247e2be9048923b0e3c092802c898b16ac28d4307867651da16dc2db098907de196957303ee0c1cab149178422084c03e802b076d004600890ce9223004462c41a9802206a2486c01113a5242e008964892130044b2d490780224a9a482c0112be52406008931a91ff0044afb48f380225542478c011299523be0088a7c91db004498848dd802240ca46dc0112669235e008919a919f004484e47df80221f7a466c0112339231600891989183004484d48bd802244c245cc011218922de00890a088ef004423b48af80224252454c01120a122960089042805b0044016407f802201fa444c5d1111122862eb95c2913f188cae580968f831f043ec489d80220a6c14c92a69133470c28e47cf8a9218f414587ce8ec71d8c34848959c060664742488f82a204da07cc5d501f1223619d954a88a319f4228409b82ce026a3a9c0470ea520be3138aa08c7718ec41745738c5e15ca444c65b2271221e32b9598910718dc51048638c6a218a106c531041922060ae8cec8f870574a4a45878b76161a150c6410f85046e0a7811a81e703cc15043b981c20ee2390c3c10e4101be149806e807302b401c4217842e527a1d6c5d5075915762a8855c90ff033ca5e487b815a496a43bc0ad24850b1605682c4859702b416542c7815a0b1a326c0ad0c9921ce0d1894090e302b49bd486f815a4bca435c5db2231219e31995e690cb19e4a5c47efa9a6) (ReplayFast.packedGroup 6 0x360c821939d0d8640dc3618b9500224d8c9d3936f048242e49c9853700de55c47ec4d8382fa2e5400890430a1e4e746c1904d03aa3ade24f8eb720a206f45dc5051a50e241a826c6c31b1e47ac6584d838a1e4d8c9d3939d26de403c3618d82a0870cc49ce86c3062240ec1219037a06e39ac79f503b9b1e47ac03650378a6e3d0275bc5371771393675b81851c99051e321849f0a461a34158945b028e05840e25033aae655c2816c523138659cc4c6502b9a1a1292814c4d50d1a0ac2810c331063535f63fe86d30d9a35f280ad10b15e135f68bc8c36828f148c054945b0042028c0a38d7ca027090c072900f26dd3fee71f8dbf03063aa27facf3b0d1a2ee67878bb91b913fb624f8fd69fcb33c49384ca781a2329a7e6c3a318bd3ef63218690832b065478b4fb7819e520a723cc9d1c8d03ce019925501e5347630b86231a3a025a647c09706f6323a7d7c2fb05d6282a585c6170c4a188c5854f9986de51125bfcaf509f22b9a5bacb7f16ea13f45c34adb95b613f42798aea95b72b6c27c8ae29eff56147754f738a9a191c9c2435986b237ca6d8c085010e36c27b4c5bb0bfd3d861e983cf1ff52dfe27c84f316fd0d6675481971de50d5e1ab8f0506b23bc2447c2d3111d2e4660e8c37172211c4ab34d499a923c525cbd673172d3d7632a8c249ea313f427989bc9e9b3d444d9400382a63d32000d4b300021b2c377800326853d4e27e8f5189f226a27a6c1591ce93d268018ea3097a3fd20caceb5032a3a02230c46108c641c27a2c61f09593c9e32d865d12ed3c662f390849e03039c9b74ee98ca24d52773c6971d493b8e32d865d16793b7e191967e9d9f3b3c79d4d959dda0c146ca4c0d9cfe3ca425e8f3297d711bc17d8c0c857f0afc5f584f909e6304276bc27f2a8d00fe01f8e7e88cf3654776446588ce119403f4ed380f658aa1abced306ae0d547714ed39de60d6c773413383de04ca767c53b1d8e14da764c6c320093b1e44e8899037a0c5a759c5ed27113ab6ab981bd28153a963618f3e9d1324d449c858f126d3a1e2f685be9cfb16ec3004d1f812e1d1c3918d1e8e930bcc3a44e6da48a2eaa735c5290a56126cafe4e658a6222e44f84e5da8f6394616693d1209139069c486009c73029c2338df0894b129499045a9867e16a2226ce5108991d763ae8efc8873038421c4e3393f229345238eaf149109f613e96010af538a61f383e30bfd38461f194c89b1f0f9c1f186028783025c1e683c11b1d2ac617982fb1561383e0e98d0c9c130124027844e9af311bc6bc428386823c5a140c281050601fa703c285050e01fa598c5c508aa2cc2700d2cb16592cfe3438b3f0d0937ee31c8ade860f197418341cb83960c440e24df7881218026f8d3bd0c0137b6237918922e537ae85290a70d0937a617587489bcf24643d34ddf8a8a1b3c1c04267a31e099a6edc52b1e7d373e1d7802c9b8b09942df4dc18e0e1f326ded02b10fd206e40d8e529b7723cc9b243a986d60f041d44c8b844a322a129cde704a639c26b3c49b1acd36de3e680090e1136d60cd82d714592276312889c922306bc488486b804621aa64dcc9b2615016630d80589b1349b46c44d6582fa35924f8c5d913e136ce19193069b5f053c9df4ceb81c633aa64fc14f193d36a60b1904c9413153c504438d87ee0e3215ec5d905790e26067838890df0a5443748cf862a233a244c425091124163348904920319a44804da18e061f326cfc6672bb9274e6fe8e491cfe371c4e987cc80db01b477749178afe245a6cec2cd0491113622784c90b7a16e42264d9b8626004431442d185a60b447434cd581ae33526cbc1e31171016631280589a9b3a947358fc11c663f947c98f73029e0b4c6a64d959dfe0d6c7874d91a6c207b4a2d83f527e9051e0a381c49b1b012c0e288089b1308ac10982950589361e47a81c29b0b47cc80b4ceb99d64ed26c1d393196115b60f8856c9aff034c06c8e12999f333c0b682c6999f0b1c8f882ca994332846674d7da79207126b8cecb1cd2060c6f04bd58472460a37fcbd50dfd35b63598cec88ff0dd423f4d6582fe358614c802c9ab73c0c74282d51dc1356630b86250c4623326abc049278e022c0874d55883e126c20e4d53830606146ec4ce18c3a4eec6704d51845609226a6c0d10009352e16e82d51f4d34e674e8e8905a23a42658ccb11ddd34a609481011a5112962528058940711045014177804a008ca3094fe824305dc0908d391f09227e7328ddb03063b1a211c423093a123c24d8c8f0c51108e44f84229a9339fc0cc8dfc9a8b10742954d3f84560b22653c151194d34ee9c982c6883716f420d435986b23b92210c5bd08410e2e45b838b06f134e612b8f509a4f4e14693410f8c4a188c0874d378c4a0c7269ac8f1058d34ce6e08dbd06b636fa653c2d5000931ce7758f0d06b63bf2638c16726e91e4e3c98ca6856331c46398dbb1c71016602c82b11a2934c67868dc7030e3aca696ce7f1e2a0654759417782ee0482695c22d203534a682c831e9a4f0d3c0c04d259c9255f46e34d21869e072a68bc3d90775108e24884229a2b059c8ee4d0ba75217948b64d0985d62c92670c40f0dfd1606ac395e319c2160267ec093019533ee77683591e2d33e67468f9705ba3d5a1bcc02d08ee0de267bd4750c8e07e2678c16128b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c2b287f10ace484c3d68fcb1f5a0ad4578425998722f041d1933b0b1e163412c411383ba58540ee819b0226308c32a866515fe55c45ab9403187a2f3c33e847105de1e748d042ef85160b5c5ff87f92cee313a089c1dd069e502c0ee86652806066c16b81912ae20fc4ab8862d0d0a18b416b87f10fd61cd439d877f21e60bbc2d994090cae53e4958858d07a6561c0fd83f315d20a2c089915105c50fce23884c507e50bbe3bf873b0e6a30545788b470caa0a2cb3890170f920bbc2c681e52bc6561c90981fb0ad60b8c61b84bb10c516ce59e964516450fc6a7783f08b5b11c430991a08ab74fa45e4449d8cc607f419b873d05851146a05957087e711c428d96450b662b4c38d8b2287e32f845f68767175109668e28c3683bb07744eb89b904b20fc44b2832f207e55744a680510ba240b21f8c25903ba26e422889d682f70fcc1f8817a88a3270c0cd863308e2196c33d845112f60a2c2d644518cb61a6c3fe84710cf625ec14587cf139e19dc8168451135909660ee89c30ab626e44eb8259065a1aec2d3849c8d0f47144e7455b83ba27544b2863903ba275c4dc922b138507760ee855b0d0e1b74197900f18751b760ee86870ab630944328b0106460cc4807831d187e30042368b590512046465c86630db921960ee86870ab6309461f8b0106460cc48078c0128422d6408c8cb90cc60a2c36e471b8cc62192343c1dd18ba09a46128687160255cc0fb817118a230fc2e08635064e1a0c3f590f312aa59141f490c917a11a1e0ee8c5d184a18e461f847116b2198c14588592515184e3d08ab88ab707743438b99184a23f4198819b18763ef46c1870f16b230fc0f282f30cfa11c42ad957311322c041828537064618cc6b786128ab707941988c3f16b2066c47e817102fa05fcab3879f0f3a1edc3df87350f922c040fb955d03de3144552822b005a156ca8b858d0e36315a3e4c2f3064618cc474468783ba23f429586872ae6502c19681a51d9d1a1e0ee8c25173230fc62e8327160218e48ea45b791620d2c7f782a3121507760ee85b70d0e0cbcaae900f18262f845f68a890ba21aeead08ec08d0f16dc0ee8ee328163ab40fb9573066a05c40dc869f23021ff48518687064e35f2343cc23187a1aec5e745b783ba3b8c2db832f03365574149940b03ee55cc452833502e205f40bf81e503de08ac34f88010ffa1edc3df90a317221a1c3e488e7171a2a645a3802d0ab6545c2c68c390e374ff41b98a088d0f30548938b848b6f077412cc52b281655cc1968335069605c40d28ecf11b2239c444886c83bb077412c80a30662066c609900f21722b7c182853728120c8c7ce448388e259148d68b7084b3077419882590696120a12cc25906462ba45638a6315e20ff62e8967284b307740cd833128120c1405185b721920fa41fe871b04563e747ab84ff1d8e385446c88e710da0964a9945b78a6e50247ce45a79162080c1a58fef250e0a8c45b41dd94de55c433d81dd0b4e308c57f8aa3187a196c52085d1067e11c43fe953328ee0fa45e790c90a9a2d5c3e78c4e83bb22c4101834b0bb609fc7f79569231a22dc0ee82490d8639022d3c5a7182a2a4c36985b68b4f196c5cb87eb0d0e4a2c2d3901494df55c46fd8c5918462a8c61e865b0ba229ba62ccc5919c21faa6fdc52b2a72342e29b8ec899c340448798b97182a2e14549967d14813166970928b158d2e5e32d90110d36174454c8471123111463ff87fd2b1a1142585c3f518b129be8858b968dbb0bac36e4867a4a6129c95a43fb8c3a2c2a063d213096501be31b8dfa80b313c40cd806f00b226e432a834f13860fec02c89b900de270c238867d0336195427888670a6a26740638fcd13a1031e02c8b9500de270c278867d137211c44338535133a0fbc0cd89d50c5a0d3c9ce91bf131a25ec95887db214614840b8890b018d219e0cd834f275225ec4e8854b10ce1606a05896487f71b0462d90e313a214d47e6899c82ef4fa44e7405980de143c02c864329e10166037834f07f616549b18b95273a0c6c18f86210c4a0a6c02c85d718a614acab284d4818f4d8c906851702c2070c0bb80c687f701bc5ca939d069e00440be83fb037614d42eb93a7272633c45ca91370b7e16041088a6f18a622f494394af03c608fc71485a50bfe10243ae4a6f8a563c5476d8dfd1cfe095c16e8a6e8b03175c8978665241a161c2c0820b0bea00ac6a894cf0dff4eec3ae448f8fb61b3497d43fb80de0d3c5ca93a719e2143c9b1939d09da187c3108615069e4ea42eb817d0022502c2df91e9091e051c938821111b622e41fd8e6b295e1bfa247cce126dd051e13f8d0b049101be287819b09e201bc4eb89b9091e3d740a381d52b5e3ada0a3c32f12ca18cc0a34f5d891e01bc4dc89d70336360c28784f102e2270c1bf87d9202e2594197903f2aba3ade816849d8ba22532247c06f13ae066c27889d50c5a051e4a1897a80df143c9b1939d00de123c24e8fbd03aa403c24f8147056214dc05485d90146511a24ec48f00de4e747ae448f80de4e7424783310a1e090c75b448f866201bc287939d1d6e1b0c689903b061e3cfc24e848f0a5618a472085d50cd53d7636190331e25361e8cf8d869d6f1b0c8b7849f1e7d360e3288f5c80df143c5ca939d208600440be8d8300de07548098eb680df) (ReplayFast.packedGroup 6 0x1fdc36887eb21e659142bb8a8287f32a749598b4e84d3016405983fd25161fd4367854708a61fac87987f30f7e09a4101834b278a3fbc2ae85db04fe0fa41fc82a3005a17fc9e187c50b1a2f1c62245678366449418d43fd81660dfc02c8c4b0646159c1fe8ba5235e1e8c3688b6d155e40ba1fecc4b07fa22c45ee456d872a15b21fec3fd2c89159e059837f189601642b38ba5235e43cca9c87a720622f722b3c0b306fe312c02c8269278a159c1fed0f30f4e489c63440b386fe0ff436987f90e360c9c0598ac525c21fac8088405156d1c6e5658af7235e1e844018405157d1b4e1fe837f15da2b9c19386d30e351fe61bf805907fa222405988b10ff122261bf83fd15ee59ac4588ad68e37101455a43fd86fe016444483231bd20ff446c953916262cec5a18a6b0ba21c6a46cc3231bd222121fec37f11120c8c6f4865b11b254e41fe80b30c72443453643fd96322d341fe8a7491b30dfc2958d0a91130c8c1bf8de91162222459d8b431bd62c7a444c8891163117c361917a91130c8c6f4888901664a2c90d8b2091132c9cb358b4c910b2c4c58f8b31168521b64f881a3230a48c493e90c686ff02fc1bf826910da2bbc57c8b0f244e1ea485191af2c8a2b3485c8ad890db0c8c1bf833115820c147788f9d10cb069c0d990208ff7018c69747d188aa1fa21f9c6550eb50dfe1f9837f10ca1f444428ae7158629841f685d1067e4cac1c084550f422b3c28f8171066222623e8c86507e60dfc3e885d90cb6028c2df87fb07d21a7c3fe880321461b3c3e28b7f0a8921961bf88648fa3196c3fc87d110c711c46f392268ff70cfc19d8a5c86ff0fcc1bf87fb14c22bac2e8894923c22b6a3fdd1e10cb62b6c2a287a7202210145208a5c8ff32dfc57a8e6d15a10dfe1f988b11fde0d2c58583e90546242c0b8837f15d62b9c56785cf18f10dfe3fc84f9244e39b43d3837f15a11fe657a966915a91f4656487fb15a90fce3fc83231bd2218c43283f316821f4453548658696176c1988ed690c70c8c6f487f90cb6218c3ad8b1716960ff453948638cb60c8c6f487f911623fbc1f4875b2a72218c3fd8b2490c72e3cb348b728b530bec32885a88ff7598c8d347f981460cc480785a7217211b41f9900f064637a43fc81190a6e397a3fccb3514d21f4617d85a88eb759bc92e92268927197c249460d923259b22d5c60d09e61d6a04ecbaf013a1f6c2d596308f9f05c426947c98746183494f903c88bb143c22e47bd88e221623dcc4f90ee318cc53e4767974631245188c6888bf117c5e285d91da20044647824327611cf6b1c81bd26451c6e8de910a8dbb05c4ad746bb860a01b233dd4211a4919c626a83111e29184e17986128ad715ac55b82f315e90fce32d83f28c270cdc1af45cb8c5a18e457545678ace30d22d9c32725f516063fd84d28aef2ca4216c33725650b0e2e583a30ee21efc21688fb058515ae17d8de48acf59145ee455ba9f2589c4434483a5f6120a2a5c3051f2d131697d928b15e912ee0109542895b1784138449d91ea4164039927089072c3c31c8c6888a345cc3d0880317550fce328865d16810fc66f08fd7031239a2177c61f09650b6e316867084b3057c9e440b38cb611c405941dd8ca253720bbd063077503d65a59645164901660ee80f50a6a0d3ca2b86c1017e26e40ee80f5138611c433e834f00a2066caed89d112f601644ea862d04b2253417983372ad60a2c2c040f5817e26e40ee899d138619f423883ef03360bbc4e8854b02ee1b04984897b01ea25920bbc0bf133a26e40ee89c307de0bbc4e883a3069e01440cd84710cfa2754316845123aa26344bd82f305b64cec2e0817685df0d3c0cd865500a2270c238867d18b62754228862d23822634b1b89cf0a9245e43f887eb0fa243cc144852102e20c7a16dc3a30cbe1a0c3f987f10f7e1e1cac582db058502fe0ee80bf03e70d3c360963882270dcca6740f58f7a1e74b2240bf83ba016408980bf18aa0d3c0cd82d717fe07cc29a80f504b3500c30f86150a6a0d3ca2b90fb0182421c29585f9095a42bc22740f596ae0bcc07a41f396ae07741a7819b187a308c32f85d7179e0fbc1d185cb05e607cc55182590f3e1dc43df842d11f615da12ccbcf187a591461141f3893a0a2ca058afe81eb2d5c62a8aa3066e07f43dc8fa4817f07741778621151e0774177819b0c5a1854089834f0d0a1fc43bf83f105de07740cd862d04b214d41a786850fd643cc3f88113017e11c40f9854b08e2066c30e86790bae0fcc3de940b1da243fc07a8ac687e7175c1f942bdabfa42bc15e43f38c3a3b4487f80f5162907ce29a834f0c3a175c0f98a9f220243ec0b89567172507ce0cd8b5305e60cdca058ed1060a14ac7d140bf8efe077429a819b05ae18542eb805911ce2fb461c8b4705e653e48f3858d186e15942b387ad238a42bc578852b017e07cc48e939e84b307741a782ef033618b430a81130d0a1fc43bf825907e3307c59e82f323ce30743d6940b15d10bbe0ee834f08a207740cd862d05ae500c08983f104b2305460f8b3d176a52fc17987f10fd61dfc87991e72342307423586472b461eb4574425985ae0fc43168259297e1fc43f5877f21e659142d9848317960bcca7c91e70ab5096616b83f10c5a30e45a38bc107460bcc99d82590b1a163c2958c37297e)) (q (ReplayFast.packedGroup 6 0x40598535069e0c148978f0305ee15ac0c796450fd21e7c87984530f7e1e9c51492270b1a1f74584418d81ea02cc1a790e301660e741a783210716016400080f50322344c79f852b0bae12641828171037606dc0be818c873b0e2c07a80b325561d3c0008af715da0164059853515ae591487987a7244e2c321c5c0f501660d3c871834f034e0c7c3108f58839b159c3a7414785e62aca07ac0b30d8203d405f80010166051c1a7852b071613b479d939d0e9a4e7c1ce414781ea02fc00080b3069e236c22e9545039a13b42eb83050022185430f85bf028e12742948adb0a1e3cca0a3c5d7028e09fc37f449d893a0ff49b18fe488bb0d3c3fd81cd273a13b42eb874d0022185430f85bf07fa0e7656d845c85ef2ad41798aea81eb02cc36080f4831f2ac456a40f5816614d405f800101ea063c1938aed15ee2b2c3e88ad6831f02fc05980f50a56000435786ab0d4e14d40c78171224a06ec0db8d0d1bfa39fc2df83e9299e13141b987a91e5215142a384bd084e2b3a0c7c0b30a56000429a818f063e1654182861b0c4a189c17b875d048609fc6c384d485ef06c40d6939d0b06120c89b84b104162b6c7b68e9f1c563f7c12b82dd14b9063e0008f0d11ee06b49ce850281eb02cc35786ab0002063c1908327112e2c1c94380f50635063e05f80b30d5e1aac0008191060a12640b89125037606dc0be839d031b10042df83e9098a1ea42a28b7f15b6147c3d187a10e261fd40c6818f0222026417b953d297e45e497d862b11262c142b68c52893310b43fd8498898b428c366851f098a2bda281cf9b1f863a4c7e982d3156a13e455e439d9a0633fc0088ccb05a621f207ac01118a50006059800101ea0e74191850321c60c447874503834a438a07ac0f50b561a3428180011e7516ae28180010abb0c8c78742f9860a3bc207ac503073a000407a8323060a3c3c1889545002242e417c8efe8a0702cc360839d0e9a02cc00088f7034a1fec9ce81a301ea13b42eb9181002216fc30a861f05f20ff42948fba87fb12c420684b2873b0004059838b8bae0d3c87f41cd89da1a9421640c791ea058c1ce81cc800302cc29a80bf018e000428181bd060a0e2c8978f590c9e3c0c17d83fc87170c140008503284206dc0dd81bd0166031c05f853501ea0c8c0c886ab0aba0e2cb20450381660d3c2814499a56e10b2000c0c7016614d407a8305000246dc17c8f02800302cc36080b3064603d4063834f0a06064429a81bb036e0c1435386ab0b564164032807b23d200042408401062600442df82f9093241b473a8efb1dea3bdc25e92fd1dfa102400b45ab8d82157620082f919fe0bdc9dd8efc85f30bac17d81190ad654f42d68b2485ef39d47798dbf1c7e37cc05086e50dc21c1c3758cc506d9000666d848108023c1477883571bea39dc17c82eb05ee17e478585f501a63c441e88001084e3c249098f07006e47f4a4d800d0e12223a281c0c7016603d495b85d70859031e05980bf01ea23dc0d381b3018e140c2ae85ab0bae42dc30a861d27761a3a2d5d42311ee0e2c2bbce5b1d86060c6eb455d8a523efc1c5c2eb05f604642d58b34818f02cc3fd81b3034e03d406386b10859031e05987fb036606c40d3939d0a6a03d42ae86b90b720c7c2ca94a70c36189c14d838b0906031a2aec0b301ea069c0d985038ff61aac21640059c2a3a340028f568907058c8ee442d863e1654312829b18a503d607a80be87fb0bac08c8b25166a1f245b143f9962e115459243bb85d60bec59a43679e7609a63468f0e81eb0d9c07a8269064602cc2eb830502323c0c7cf81170c02090c83b8dd702c63f0472d81a703063b0a1bfcf2f0d1a3c2a07ac36704d203d405985d7060a0dfc78186b9273a19947dc8fc1035a3ec4a3e83bb07b628a21bfc2eb05f615ac59287d1162d0d9e07a86c1016509a605980f50a6a1b041a790e2822f3b4ca6d40f580b214ac07a8117064602cc1a78269171230646188bbd07da115417d86330a8e1eac3d487352146147c28d917302e211ac305861117d20c7c63582a90c3643d2134c0b3069e016429580f5022e0c14a9e8efd1f4609a419b86631f7606c43ad9137155509a658c8b4d0fa22c9a07ac0590a564a2c3fb86d10fe21cd431c80b30bae045c19180f5060a2214175935b06ce3bf46b581e504ea1eec12440f580b214ac94587eb21e61fc43bf8639022e0c8c80c830501ea0a2c17586632a9a11c45c78b311785045e0598535022e54f4182852b1f75045e295811682330bac17d8b40822f016494587f70da21fd438887eb21e61fc43bf87350c7202cc191834f28061854310861f0c9e54e418f8171031a063c01981110232045c134837f05d610b49ad836710d22a5410f80d5202e140c397437f96562d0425884f1202d09a680c8e2f169610b454d40b386fe02cc1348b11064e2bbc1fc8ad915f259143d087f509061a121fcc37f016609a45778b11064e22c45888acd14622be2134c0b304d20dfc02c8323183630d494587f70da20ff45c587eb21e623942ae8bbf09a605c448583f88abb02cc134837f00b20c8c61a928b0fee1b441fe8b8b16160fe21fecc3516622efc5a282eb085a0d9c4a28a9687f32a5c2168b4484d30dfc02c80b306460ff494587f50d9e489c3b3837f01660ff494587f70da209a445883f92516) (q (ReplayFast.packedGroup 6 0x1d3460485830ff606443ad85ad0416084401586690c96366c23a95f1028e0e6c3dd44db843a107c22684bb000a06940dc81b503961272268c1d50d2e57c43e4449d9a62075433d444d89760014000820f01c64e440ec813f083e1f241988696883f083c25d8005034e1cc2107c20f066212ea10ec4bb000a1cc2107c005060a31ca0efc7c924c5050666d8def0e8e37e208bd2052b26084a047c5ed114d00be9ed84e8802f107c45e831e800b0874047802f0002050434686890a4e11d424e8005002e05f40bf8ff50ff60694943802d117221b200bc47529ae50dca2d94e5048e113c7cc8941113a1132002c49d000200bc0a0852708ea1a24346821d011e005c5dc81a1000a153c33485d5270a18a4a6982990da500160a0838b043a127434680171772000401781170a4e023c0d08c0903be461406681a3034a160c182817103220dcc943820f000a13446ea40059d1a39540a7800489a3062472c4017800200bc0a0852708ea1a24346808f29ae4dbc0518075048e005c33496012701005e0a0868d005e023c000838b043a4dbc03980a328b63694a6b849d0a4e0c140b8837306ae32ac23a8689097206440da83150f6a18a44a084d1002d12760a083050d1a0874047874d08cd0d8e2b58ac119ce54c41b14499a5861c3a00bcef71c7e39d46f980171e3a36da10ec02f011e341410e437395821d9c328865d0f5109f61b98ef083bf11d427384e904fa19a40ef8940816711d4059439da32216fa1b9c7f91b7d077e47a84e3246247b4273408f910a023c3468141805e14aa07ac56b1582063c6f5953c811f023c2f4802f01ea04b62c18c0901c61914ab240f5805e14ac0008689011e17cc2f4858d28b650dc07a814111ea0e7469b9565288e12742df8247025a02ec73281df09b504b60e48335005e14ac000852708ea1a241c584b9032204b207ac02f0a56000429384750d12023c2f985e90b1a516c1c584b9032207140e18531066a03d41ce8d37288e16fc123812d87fe55ec1b984b31ca213c41378499060a1b8435c856b1582063c0cd8a810d424294328880c81eb028cab280730252465c2df408f805e149c0009437071604b407a858318124e44a21877728e2347409f808f1412432444b40f5825a0004017852b0a4e516c1c581c5039234dc07a85ed26bd03d619a88f5060a3da41ce94e514120c7407a84f1192a1c6c778818f17fa387a096c02f0a562194017852b025a12760df9020825b0004298802f025a17b4073963511165592096c02f28b6070c19a80010a6214ac293838b097206442ff85b927720c74310812d073a1274278849b075a126438dc3050dc21ae467346e1aaea38fa35cc56b1bbe2b0224ec475128209f4275412d8d12129c8ee870f00f233da017c12d005e06d40d0849c805f0e2c65b802f0be61ae4647812d0bd20e2c00086c30a46534ca10821d02fa3fd43fd8c09034a522c37092871932139a10ec1a7037a08721adc07700ea0d6a002cf7519f20012096c885005e04b460485830bd20d6e32293ba825b00bc2f9838b00021ae4647871b11ea0d6c36186890a4604b4acb80270cd20ae238dc38b06fd0d6e35c838b0d861a342919029216a1ae41c586c306ce0c14346819103820d6c7728ed51cee1c6cb20435baab634cc1ad87f9830e3aa235cc4bb0d1a104401785e910f900be1c5802f0ff21b0c20c868d239e544a017c38b005e22240d081ab0d712226017838b0d861a346ca8305037e0d5a017c38b0d8600bc34685a6805f00bc20b888587161fe6361868d049500be00095812a7e0e2c0178583181222243fc93910832139c3e48565076e32dc6ae82468ff354fc3fc857b09ce05ac442489798124e446b18cb727ad222601781b3034e0e2c35cd11d0d8513162628ef0805f00bc25d83050d1a119a25dc38b0d8500be01781bd093b0e2c361868d043b0c141ab402faa7e0e2c01781c3285e1fe41bf84a7025a12ec097402f871600bc3fc821d06ff40a4361421d894e14a4346846c805f07040228cab066a17fc2e3953f07161064361868d0a4611b41bf8305191200bc778856b1582051c0c78b7b22e500be182821d1c9a0f4435c849d06b600bc39748858bfe1fe42ea87b59ace1ed243ec2471c6a16fa434c4e90cd20eda3fccf6908391fa66b28316895b54dc13584ad20351f467048dcf089d1f2630a861909d11eee73389031ffd0eee7b083d12001051e1dd814715c51d6e182875b02420b443d5ca5d05f629ca3d4c65916c51d9e2b58ac10b02063a3adcf851c463e8c74c8ca71ecd1d3e16988e089931344264418f831e2ac4684471b994e37d2347cdfd1db639fc77e8ca71dd50d9e1b38eb5030e37222d5cc9d1c8e054c71b43cd8d1e16ac7fc83cd1fcd1c4673887cd1c75127624e8ea6873b0e7478546ff8dd63cb41e58f1e8dd70f3c1e48f208d1f0f3c34746e1883a0c5c45e86210c4e2bf2369c6691b751ae601980371c851a3e1e483d11fd516b6115907904e116ae1e583d31fd115b601980371cc5140e19d865d228a116a262ca711c7d0c26033806506110dfe1ce837e893b061471e44999d5637d478386f51e111176597833b18010e7675881851c890e2e39c8000831b448434b413d91ea138c27440f588ea25042bd8f36816704bc09693210279000605f838b01ea3d041c5818d01ea) (ReplayFast.packedGroup 6 0x4dda100c0e9296907ae29c94c50a79000e79c80031b963ae47018d5b1f6e3a120e3c5d70bb214f20dbc61505dd06ae83183b6834714a468e93ba81fb16fc937956481f70ecc63d40f5899a40aa063c5d90c3a13749e38cb52ac902be18d817f0059004632893f70ce900061828000800b2ce419b8a90800300140009639000a000400881a52645004600880ae80db0b747b14017873a3ef4a104011800a1cf4000c001000a004400b813f20ee3d0400b80010a6606b422f8017037e06dc18d402fa1220c5a00bc017000200148ac801100da00bc82e8c09200a139c2958529116211d41c58868815f00147a0406d80222aec017c0051e82005e0028011002e00bc892806d0a520d9c1218d7080db005c01781b3224a1fec008905d000214c418f80fb21f210b4295402f800a3c0c79f8529000214ac23a800522b214c407a8ce706420e542d38419005e0c6c18e83350c36351c35c401780222aec03680170a5101b60028f3e802f000400291590952129c22f800500223c0c000852b0b4e138c00291590a6203d46738017005f14c40b881bd02fe05f41b992870baa241200bc0051a2600042b58531031e0fbc8ac8ac10b9e0a0425c819127720c6c18e9075066a0704310829b008a0e0435c91dd09d61dcc0ac8eb900ca0e84214818702ea314c37584571d0a3c946e581390bd600dc12080fc802300140009159083e0c8401787fb0b0601b400b81a10346004405790e9121207ac864842f29d1005e036802f1812160c3fd841f00020c840029159002e0c7c2ca80c70c42189431387c701ea15dc9c88bdb0eed005e1a5802f035e06ac000800522b206440e385d9116217f4295812d1aa2005a0e3c41f00da0004190800522b202be07a8fc080db00bc2c1841f00020c8400291590a6244940d881b301ea44dc2ca8ec31f023e9c70e820b01a2095464586f3015d00be20f8005005e0c44036402f883e0004190800522b2117c017916f1e7e076c30085d9089900be002800111ea071c0e5834b094a3cfc05984e30cd2139c100802f0a551296841945a88bf000419080050a62113607a8f02883f107c22681a30e9a06940d080050ace064412385ad1a99113620f844d000a508c2948366889b000420f856708ea0004125831b27220c740d5961e883f001465843f9a9ae0e721d6c1851d710e7678983959b960624727439188ea0f5c1ee84e50c2a14321c5c4750f9249f4273437f872a191c25943679cd23b2c0c28fd686c705443a7420f841e3e32140c6190c3e188c23a9596841f3e2c7098f890dea3af20f5c5d90c0106367bd8f791d76383437a8f7681f711d42dc85d5063e186c31084eb09065562017c603072237c200bcea31ee23efc7c88ca71c610016182838b000a0cc436140058002001407d905d002e00bc0d087c90716063434b86c2831b000400280fb20ba005c01781a109ce06940d185f90bde0e2c65b8c09009e05f40bf8011250e1f44479839c81f7005c79d80fb11ea107c0c640fb883e03ec271818c83871c4473781eb1cf506361c586c3002e3fd207dc38b0d86107c00b8ff5002e0004273838b0d861a3420f802f02e200142fc85ef2842416405984a700f6188430e8669062e16fc19a81b907d2464421283631df236fc6f9843d1de900be0c6800501f600bc00b8abb17a5063600280fb01d200040c6813f03b106360008005002e00bc07d838b0d86090c26840fb805e005c79d402f8002001400b80fb01d241742c187fb181201fc09f838b0d861a349eb802e81f703ec1c5837f071600142f7813d196e34da09ec0e5041d02ce059813c81f7001400b88f50716071407d83670d8503ee226845f28b5005e1828001002e449425d8efd02e214c400285f5071603ec26683ad294a0dca07dc18d01f6000400b912509763bf469281b702e214c4002838b02de17d42f786c30d160dcc2a786690b0a263c39394a5252a0a04901905281f706340008017224a14c40b884bb0716415ca1090590d8611d43218065093a366c33484a4802f12ec0c680fb000214c400285f90716070c26a905d0ff61e6caa986c3180e005c560856b031e051c44f85cf182624544a9865d07f1070e07d80010a6200141c588f51576070c36185ef04fe028c8cf44bb860a063407d80010a6200142fa85ef07161b0c34684bb02e2449426d84c506e619a439394a507621fa226dc5f50d861a24346942120b2403c2538079250e51d438744bb87161b0c34680fb0635063620f800501f612ec121818c894b0dcc77e444d84fe50ba20fc0050bde0e2c36183bb843a028c9dd421d81ca028cab240fd8e123b3488740fb860a00142fc81b30382087466681bf037a0cd400085310bea0e2c25c8191083e3bf469884d50ad62b040c783ef1cfe3cbc87381510ffa428c8d0851f01f604e438480fd07920eec04b84cd094903f677e81511a62128411f82231b9a03f4702441f883e1a34648441f843a06f400281b3000217d41c582b119221a2420f95af2126565c8ee84750a46129c03c85650aa61c3a20fc1bd27ad087610e81bd0e62324210ec0050486001407281bd0bde0e2cad79093041f4eecab2400589760014000844d083e087426d820f0342134434581a109a2068c3a683050972064432596051cae38647478f7d1ba61f3412a8dbc8c97068c0d084d1226a)))) (q (q (ReplayFast.packedGroup 6 0x10242954003802e189400183170146324413e4003802e028c00b80970b7218942a6854f0006000412181d3004e0394357831f282a0b3c00580f529ae14ac29485ff0346100424094071c4e38a464485a5042a00d207ac0170002383a072c0030486000c00b800103a634342dc81db0c01009e00081d30855005e00b802701ca03d407ec31b0d5e4c8a07ac01701ca4ee4013800300020c6c99193c706a6228429d808f04fe09bc2ff8e5d048d0396198802781ea0394013801700060c6c35a93bb0a5503d600081d301ca005c00193c70d86105c47a8cc900020c1407a40e58006090c00081d301fa009c07284110b7e1aac35a86ba81fb000c00081d30d86090c35d80030002009c0728411114216fa072c52b004f000c0008017004e117c18d86af06ce36a479f4027802e000c00093c70486009c1ce8c910d861aac216804b009a0c2411140c78bae3902013c0030486005c00093c7073a324436186ab226a165418f88a72aca0a6c08b8073267a050c11140178002000c00b8027261e043414d8c272a1e535c0e3813d0c0217fc36086890d1a14f429d9385098e031c1ad88a50a4e538c4a04027802e000c00080fd0d2a1b0401380e50bf217bc207828081cb03f400081d301ca3dfc78640e5804e005c07e86950d820004001808f050222842074027802e03f434a86970c36185400080031e024dbc18b870f01ca228401340fd8662005e0008003002e14ac0e393ba802f005c00081c3073903ee9c48f00802f000c15180a704860c4c046800121720ac407d80170d86175c35385ff0b7e103c07e952f07ee45f4a878c27095e235c1f581050c9a13acb0085a3076d03ee0018243062203ea158c0030486000418881d30d76005c36185d70bfe0c0c3ae42238002074c11142a380064dbc99e8f0104860c4400081d3011a4f1c89a90d72a1e045c1114281a22214f2013c5ff0fde009c4389384802f3acc7804003802e000c00081d30c4a0c7418f828120aa3242140c00304fb00040e98d1282eb1944610412f825e12a48ee40a18b7e13fc67e4003802e000400185d703a6028435786a7063e165430d829b060a05d405c8efd1ff609f48ee806518a634120bac01700060284357831f0c361a9c00081d30bae05d447a91dd0d8e01cc65d85be82eb005c00180a10d5e1b0418f83050c4e186c00081d30bae13547fd8ce70b7e0fa4294852b0ad642e493783fd085a05cc550818f099601245cf40a18002074c18280a101eb3c0c05ccfaf13e60bcc4fd40a18142005c00190fd000202e427f838a8173028447a80170002074c66440a18002074c050403f941613e45024003802e000400181d305620c7430d862123ba019444c853c8007005c000800303a61b0c3469029007e16541828efd158202e47f7831f05461f1c29e40b9860a3bf400080b91f5e2d9c78a40b991ea005c696403f800600040e980170d8640a447a868b0d1a0cd4187853b09720a0407a8629060a22841a9864f1dfa16fc56083e90a7a005c1828efd049e109427f844d0ad645fc6fe8ccd007e39fc1be80b902ea4d62168c2d10cae197452c42d194161944507423b9c52324a001c0010a7a00040e9801722de23d479f84e30006176429d8281063e16fc31092f481f700040e986ba8007000429e82d10002074c00b8f3f22de23d427184250bb213fc2df8b650a7608ec140934901f6411c00142d1800214f42ec85bf086218020a0cea91be6064c73a40a1a2de005e00b80a30141031663a8d01031232ba050c017077e00040e980171a1a025c1bd852b2bfa323c3a094e70a521204200831103d617e41248ca10fbe4fec03c821520b2457464480358e46341a00bc017014200040e38140802f031401a80170d120284000950f22fa074c0b883350d5e14f40e389070b7e03fc9c283e90c9e0c142628ac106fa15aa00bc0c5014200040e98016818b028400080c50387324436186ab0283534c0c0829b062d031601a8001018a14ac85c81ea818b00d4294852b01420004a8781c721721fbc29e86b31ee64d72050c331006a14a4240852b08020c4418980012a1e45f40e390b90b7e314c22b94d30a7a07ac29c88c1081a03bc08280ff0d4e0fac21182d1050a03142fa823f04fe0c141e6800103a633342d58cef0972082c0228c850dae1b64887871f0dca1c24050813903863a0a050c8af028202846e181991b710b467b48871049100d601a800103a6127400081d3006a349407f952f070a3a9213dc5d7225500d6188803504f64a349f7427b862200040e9917d2a1e071c29e853b0b7e109427f88b90972041407f8d4913a5088e6a4868e806b0c44189800103a6117c2eb85bf29a645f4a878181118203bc08280ff0ce210f40f58539232e12e41f5827b0bf20a14062823f04fe17d47978ccd1e7a0f441828e7f006a322477e822311c2082c168427baa1e074c775824910e217fc79e94e7044e37f46a48ca104aa09ec73f8e491b821cb221ec45f0bae534c00085bf030203fc08283110626074c212852f09fe10c421f8dfd1a923cbc79f86a71b8e274c21e8c0d1e461244287445f8002074c7524457881216fa226c4311d0d10a601180190042241a20fc1d31e25105e3618394875b3dac6a58e9c873b0004b0943959e260eb4727438b819659340644373882e232a177c07500f2) (ReplayFast.packedGroup 6 0x16e401a905d001900d600580fb1bc64612005c00b01f6025c1bd803708360174620800b1b46025c1bd8421083610046cc80fb0b7a153c2a88cc3090e055cb2981ab1b1600d42fc80c501b606a404587d680bb025c1bd800b016d00de00583fb01f6025c0968da3006e33ac643810f080631046c940378016368c04b8d9907960fec07d80371986121c0ab809f00ba321c2018d9301d600d42fc93a31a9e1bec9a980d511a226cc9758183049612e467a80f50c922204403405d8016368c1fd8d99012e330c243809f02ae0f2c07d803701c63694a2d80a319ea328c020805d006a17e49d18d4f01b64d4c6b58227181e2fcc0798a3125d5017607d8da50b72189402e85fe825b002c1fd80fb1bc604b466193b52846048c0ec412d801604b4643809702a2100c3368d9282a3002c6cc8097090e04b46438de307f603ec30e862316f2261c5ba8189030635ec67a80f5110213a2096c0fb0b7204b2087c00b07f603eca808cf52846025c1bd854d0ac6061c6bd82b705824d4c6268b9a81f7002c68640c58016025c39185f9044e353a05bc66d0835027e2a6854f16f900d66d3800b806a1fec00540358146002c01a835b009e0134025861d0c46153c57e8b95100e451c46f4035813e002c00c8035283602da04fc00b0a9a153c41c8837106620d404f862d2472194c2c784f127c502de005862501ea0ff407d409f99c60d6c027804b0a9a153c4148837106620d42c7829e806b002c1ad80690b72027c2cc803501ea03142ff40358092013c605835b0a9a153c41b8833106a00d4410409f813e002c1ad80650b72338c2ff80b7192250c421640b78092013c605809706f6153c07a8cd7047e20a441a88311042207c215876e813f002c1ad80b6806b163c3c9400b806a002c55d809e806b002c04f8c4102aa097a005c0a3021e027c005809706f616f4295841d0bf21e6c31288790592417401a410f813e002c2dc852b20ba068a005c0a30016092c2dc81db0bfe027c005862502a20b1c71a82468017043c005868d1b55043e04f800b0c3a16e4087815514ce32dc1c581d282ab124404f410f8b72076c24885fe813f002c68740359a3a025c1bd8d77198e051a005c00b0c2e043c01a81c30016027c001803502aa043c659879b077e05b4a0d82a5004248c204fc035001605543cd810f0c4a310416340358016055407487c30f3632f408780350a9a153c04f8003196608044b5896712d225642c78d73089a3392100c79b15760a920b6c54d0a9e25b44b5896712d225643d8827f127d027e051800b0c4a043c0aa879b058a090464782c7040206c404f88c5024a14b20aac16d0146043c01a8155016e3244216415582aa043c00586250c2e50d422b41c38bf21a420aac15502db15c400541558146002c087803502aa09041894155812e0dec06286250a9a0b2c0aa82a521ba259a0aacbd5054503163128003018a0904165410f8016043c83b81d3224a058c121843c821f002c2b880350b72043c34685fa821f0e140054035801640d403d90770bea344a005c0a3001600d4620810f04bd05462a6854f274601dca24410f892200d204fc6db062500d668980351922447a01ac00b006a344c648809f1a26324400589130db6092204fc09706f61874311854d0c2e0b042a980791a5100d6689800b192222cc312824907a20c7a005c0a3195a002a006d4d50bfd002e006800b0b7217fc0ed824a801b002c22f854d0a9e0f9ca24943a8017117c7138035078203d404b80370a9e299c0b6809f1a0a14a49c584010902002c0a893b3021e4124a1591fd0e4600346af8155197d043e9d981510016087c68f8d10813f117c01a816d1c4e0f0407a8097006e18742dc86230c4a185c21185ff0386091400581512766043c46680811c221c7420086d50dc6027c63a44238b7209240ed85fe82db299c2dc816d084632443618e290bfe145ca348373049100d622f83e70c8a4a04240854d0a9e51240e181510016085471380971a2634142008034892330242c1864488bf028c151445784724d02226c2d51a7910f630e81b1035a3562216cd0319fe0d54680442b8a9a153c02688350f0220ca1e8c3d11a1d108e04b837b0c3a188c2a68617046a0ad42a942a39a3a14a210fc2a31b5a087c68c4417867625d2207c00103a5103611b82c487fb00bc8be43d181fe5054756930e8717244435f42a39b5a350a07dcd0118ea061c674402780060e2c0139573000603d42eb80fb05460bfe357940a85470a4c2eb80ad0c020904142952080e3066c16b82fe804f0ff407a8003052600bc1c58c2728be000c14980ad004e1034a6b853b0a7a149c82984112c11009e07a8003096a090443d8293011a02b403882a329ae14ec0e3802706ba0f42206c0f5000602b477342a3896228bc0b682a28813066c16b94ec87170e2c1fec0f5264a000a1e8c4ab0bfd0eae1858cb0873b3ab4001438b81ea000c83981bd000602b40e3838b037a09fc3f793850d660d4a1c5c0f50495070e2dc81c2870b090c189435b80d20eaa189c09706f616f46a2415199fe05446654309882614aa181d3c10e024eb2167c4e109b221da158d3131b5d0a8e263851680db34e4169806c85030b4c751427d8bae08ee6fb85be8447127c28741c3899e08ea07ac32d000503960b693a70615009e2639186802f)) (q (ReplayFast.packedGroup 6 0x83c2b283c31b6e0e5a2b8c3e307be0f64107456799a601fc7aa826b04ae21822a7c5531d1603dc01d87050df203ac0b884f103b24e8c6048c411f02153c72993831b023e44240889b1e8e104c9ab8ed30bb217f22b2cc6d03623e4a21dc5831ddd0e5e1cb8e52885710ec215454f8a9e206a2b1c29d0001154e0e981ad1f250f1e11483c68aa304140d092568a172b849098e131afe10949a34415882a369202ac0552aaa142a2a7cf9106e7506c21483728a9b08f4454454b97c617044418a428a8701c46da44e3866a138a0aaca2b15ba0554596450d86a6228413744e5859a09ba09bc0f705ba04da261c5e70bc215ea22ec0ff05af0fec0c0407183360b5c03842b185621f32204c04b231509e6084814a82ef11d432183ea818f304c02ec187180201740388a2d135a0d3ca81800080e301741988191030e300446489ad03a601c405690732ae64c24a8e82f480e3017420483310a862b7a02ec187180201bc02e8a2c80df1ce402c405d80de1fdc368819b00ba502c56f82fb17fe05dc544833d2b3e26b202ecbff030e30040bb8a891192230c4638335069e2cbc516807104ea09e413b850d018e2b7c14582eb00de066c3f886570e761dfc80b92ed00ba589433940c78bae0a8c056832d2ae648cc12588c105ea031c6d281ab0a4a3cea037cbff00de07dc5fc877d22f101c65ff94ef033618b4038877d0d0501c65ff819b0c5a061c6008b2f02ee2a243f887f70efe1b44a7c86130b1a0c841928adf015a0a4c0fb80712b0e08ac261906914410d262998058830f061c51684e50526061c51681771512174402c834917fe2cbc197865d068a422c5f687fd2146117418e866902e21f4c1c8822b08d642ec29083ef175111760bb8a89165e0d142e8865d211620043df8bfb0aea07dc0384349830e28b4597865d135a00040bb8a8903ee2fe431a910c80df53bc0374187830e26b2037cadf00de4e320c3c45d15be2fb40bb8a89069206440e983230006061a22ec45d17da05cc81f8bed02ee2a242e894ef215a2ffa22ec52717da05cc22e87fd2146134c1cf8ba888bb05dc54492c70ca2066a0bbc177165e117460083210e92066a0bbc177135a000456f8b2f03a60bac2a1c32305f111760bb84e5145a074c1a6817715be2cbc175833925cd05dea7782930336150c5ff81771802579419089ad237203d43fb92b90da2199c59780592b4a28b20bbc5430d321b0c5ff819b135a2fb42948177145a0d2c22e8fe28a8757546008b2f0cba0cbc149831d02e211745f6837d07d20f02286c62d0335139600089ac89c705c463e41558c720c94342834725b9032e5c389890196138c5c58a13068248d43fe90a30ca22e0c0b9815506fa0fa424e44e381962e2c3288989116a000414984e30a560cbcaae8a7914821ff48519573114a05c40be81ef170610742698b6e89c7000481f8b890d860c9c7eb80f52009032e27181d3019626240138f3a819726242718a1303a6032c2868b8909ca29e45898339069a3c6a065c0cb1712143631689af297d032e272868d14f20d3406544ff834a55ca272c4e50d824c2458980db060a0cdc7d3834f03a513965c38b1305e61b04984902289c7262426dd6150001032ea0584db1586262419180ca89b70ce458940cb970e2b0c17d854a8127024c06544d98ff6009a26ac027000206cc0d3928e89a33c9c60289c08013034c2138008899f18b49ff44c9870a0602263c0ad2a4113161e09195226d024e04982a2897725ac4ac833b25e1043e4da810f13c912a619884a8896b4dd443d44a9aa3a4c8cab1876307f301d41198542872b0fe41ca42cf81c24732005c00b059d10a60058428827b002c09e423b801608ea13ec00b04f9031e00580c6825f002c09740a180160282013c00b004d129600584c88907002c241408f8016023a12cc00b04b10ace00582b28267002c099449d80164322248c00b1b89122600592ae88bf002c50144578016349a226c00b1a2910f60058c5284c3002c13044398016229a1c1c00b070510ce00584fe885b002c925442b801610e21f5c00b07d5026e005809a8847002cab2442180163afa20ec00b120d106e0058ed087fb002cacb43fb8016534a1e8c00b27890f060058fee877f002c8cf439f801642e21c8c00b10ed0e2e00594468713002c219438580164e12156c00b05590d6e00589228627002c96841098016042217ec00b278d0bde00593ba85eb002c46742c180161f9a081c00b02050ade0059052854b002c3f742a3801616fa14fc00b0c51099e0fb8bee84bf280414589f4848b07f477041ff82e60c9c1a081ff0f5d087e005940b278a0d4a100c62d280907a619f93e483b7194432e89808387002c3548cec8357002c6b641a9932225c439b895a815f4a1c05741a38ca60bf42c98672832f221c0f492b0830f05cc92c41778ca218b480f909682db059415d911482af0ce4443415582e638bc269851f07da2dba0a8c61b0c4202cc8c3412d81fe4c3208ccfab0016037c1334117936a043eb28898481fb2494192893a81f73c5c75a81971bfd03ce193957681b7046417b40c59902045a05bd00d02ed00de145803681470cc407e409f87c60e4204bc2871c710106020838881172bf41cf40618786018202ec65705e900de1a28c76806b0644244400d80923632005c0fb0016) (q (ReplayFast.packedGroup 6 0x2f1440f8c4325c22064190932488c708c45c04449832245f2118c4490cfe08c4032806303b201240258d20889319fc41882310bba20d422488290cbe14d44168821074620dc27c8c5e8463019403181d9101245f4024804b04611126032806303b2006c00c804900961ce4404818104631b1c6648c910ec9058633085cc817b042c6b040bba59e0f9c85d82310cd2177c393844929ea058403f8463089e02ec05e884488c71124a7a8161259e19a42ef872707ce42ec118846300fd1126967847526fa11d423e8619259e42ec33485df0e4e05ac2b38449254622e42b285f50add15c62ad8efc8adf113ca2d95c68acf11d430c92cf129e17cc2b2d1c90a4a3cfa2b0c3f50bc60a8a2adc2f305d613a22a9c4f908e21dc46b787c08a9f13e48d7879d21e61e1c3d395df25a5148629a81210d82178c1a786bc8a2b02b4478829e847f25a44bf87b91375048646d81212c2a54e405a41218a56093c1a785350bc65854182945728061884aed831721fe12740be8515024208fc2fc8e091b2d0486127812110e61d7228ac211208a160c3ae451183a64aaa274c4e912d6142e000800321c913a657a850b12d600044fd817309d21ff48519097224e2c345648331201e4aec571450b961e142c4fd851115ea2af419c8331112625ac0e9951d000605cc78b8eb51e761a2417a451193f62c344b581d30a220c9c0018eb51e1e2af418883391e2d14468478af48a1700044b544e9a1b227ea270c4a7083233aa221c1d302ae13842218efe89c32d6c182444d83a63c0a221cb5b0ad50ef694d844d09d10d162b59022861f24e417d8924860f074c013415782ae190c9f781570c86183c0ab81770d1a0c3ca62415786621cc40ab829300060a6414d85230a7a0c1c04493f511720134a334307849e065e1a99020831f15d4a85896882af1cc429e84750c860a7c270831d0d1a0cbc0e983051e0602e42198cc880e3063c22a897105d6256a008c0111826017432192e4802301440cb86c113ae01c402c8157011225ec34e87fd21461ffc3bf873b0662403c4c689c307da0d1424085d1097206440cd82f3060e05c429086070c2211cc2ad8010860f20c444c41978d82275c038805902ae02244bd869d0ffa428c3ff877f0e760cc4807898d13860fb41a2865d090212e40c8899d03360bcc183851f214a19cc33a861107a6065a0abc0710d82275c19883bd13a2196422181571339110e0388059066220c421dc0c10a620d2c1019287015e0ebc66843bd80e2016436089d7066220c4106899d033619440abc9c32d061ff485186dd09a505063cf88010ea101c6360817500e20ef44e1843b27b6403c4c689d7033648d40e987ff0ffa1cec3bf90a3235a181c3088471137225ec18e82f302ae4ac43108293026213c418284e909d60504222853c877b1b040ba80710c86066c0b889c313ae19441de86970877066c4eb8321065e59fc4b243bd8a4626341f6837d068e25ea1cbc36d02ea01c4321832f0c1d0db60018ce706bf0c14194c1d31dfd09ae92b93170213199c084417582ea293c1af8a070cca18540cd893306521b043548a4d28160c9c97d89f904d638ca194c35f0c2a4b94194435f83a624cc013819b02ea293c2eb81e10d6e1afc52683350c5a0c9c97d87f10fee1cd43bf86d1140e56ec2fc84390496092419681e526b627e2194ca4d1266074c013819b0c5a52fc3fb86d10fe21dfc1938175149e175c8718335140e0bcca7c835f0b1a265a0bac36d03ee27e44998397149a0ca40cd86330d0a1fc43bf86510d321b0c0ba96712c1a27b21cbc19b06da07dc4fc86330ca20cc415081e5072e1f6c3fe9671148216344f685db04fe092c21c85fe872f24cc191873326b6281a1c5c5c1064e46e21b6ca470a86066c34c89331096281c1b68a4d0c86174c972833103a6148c179833b004e2854387951d03ca1ecc52485d5072e09fc125946708720e2c16685ff08ee15f41c8439786a6502c1828fa486db0db44f686a30d390db649983270cfe066c34c91790fe61fc43db877f06da27e4a85858d0d860a321b6c67f065a1b0ca95426b8f5a1fc210bc0591265083e30a8f44840b0ef408e41898312158202dceef00b6074a09bc57908864e8202dceef0322154c7458f93034e06c40d98ebd1c263e1c07b820f1eaa09ac12b82dd00b61bbc3838725111e0db410b8f811ca63d1c15d80b58002022202dc1910aa63a2c7c981b1034e3af40d98f87016a083c7aa805b1f1e05ac709825709721f546bf94551f19016e16e8e1304ae12e40a984bd026e3e2c38587090e521bc43ea805b1afe08147c6856f28f9083e7c981b3036244d421d820b1f26069c0d98594816b3e4c0d38ebd0362384c04385531d1603dc0d98f870322083c7c7803b0e121bc41cb8f8d1afe525ca2087d5016a3e2c7aa824f084a245c7c981a71d7a06442a98e8b01ee083c7c7803b0e121bc40d88e13072e3e346bf81b31f0e021ca208f550faa093c7ca8d1b04563d1a1cbcf930322069c75e820f0a9e3e3a107c5531d163e4c0d381b31f0e06c4709843b032205ac2b8820f01d6159a107c1911f26069c0d8857102d63af42a98e8b08763e34107804f121a132ca40851520ce37441cb8f890806355406543978996142c28886ef1b82394a107cf9303623e346bf85531d16069c70981911f16) (ReplayFast.packedGroup 6 0xb76006851485a7003421d42d1801a2262057c00d015d0b2600683a4857b003423042b5801a3b3a13ec00d08c909ee0068e0684f300346b24265801a0de2126c00d087908c6006889c841b00341064207801a267a0f6c00d083907ae00688fe83c7003447841d9801a23ba0e8c00d11d9072e00688dc827b003446b412b801a0bd2081c00d118103e600688bc80ff003445c4069801a22da033c00d08ed00b6006802c80cb003403f406380920bfc14985d700c6433495c806700ca4ccc99f904b0582460408183132226358c034800d0092019499f80630722040c23d8293062602b495c80f9073611f42eb82a3116e433435f93330582460482580670d820a74095858b2b02078c252854d07c217cc2fa82b5029a3c3c7768ccd008a372472586ff0312086476e412b801a150c999904b267e0cd414980ad0456081c9a09071062200dc3b28671126a24b4493892b0a9624ea081c5d700c6433495c804900ca4ccc1609181267e019c1c886c102060dd41da858b2bc608ac2fa8aa882070e44936810301ca4ccc160904b072202b40e883850279040e006829308f20a8c45b81e3056a5472034c2f71e75019603380632572175c35f90cd00921b040328069020646040f682bc820704ac1c880ad0126072c08181d186ee0a8a0e5c50f10f6074c188813d8eca1214adf412b801a0e4423c82a3116e543cab9406980ca018c95c85d707224334149839f054601a42c3822b03a60b2424b8f3a80d302b42eb82a308fe161c0818d3e80cb018c2eb90cd00921b04149831303a60192033c0630bae433402486c1052602b413c826b062601962948f3a80c70124354940a809f3bfc1698e80809b0034253812518c5012e02c854280930cb400e40378cce0c4c294401f81ea438a00ec01f0bae0a4c056801d22b20fac18e847d05ad007600685d722f617f430083e5003a438c7ac912f06364a1c30f93a107f600dca24838d005a05f40f5401d8bae17f43008293015a0d3c00e904f006e08f492f827d1e7d00de1f28293058a08dc25592530b49007630f801d2211007eab9827b015a175c1fd801f0cca115a00fc00d0bae0a8c1fb839f07f60a4caf28d8903ee547c21e8285050e03fc69a933f13ce16942468f3e803b0e7c29c401b8c7246fc19286850fe21dfc80c8a1680330e5479f400d8ff60034013801f006e003400c801b0302007433f80490096072c36192aa806f0124025812b006e05d43b28027001900de095801d003e003403280630092012c0338069006e013419a80270eca216c85f87fd0d9a4a2cab9883c809b04ac024804b0d8e20fc006804f004e0134417831e809b214c032804d009601a4423851709f2133c75082dd1edd00de00f812b003a0194031804f009a0124025806700d200dc363885b10a220fc9fe81d10baa167c32e88530b1a213c42385c104c900de006801f025600740328063009e0134024804b00ce01a419a80270eca0b4442d885110a64ff42ea859f0c5a16344238d69175d0076186806500c607645f384090bba013c024804b027a07143b2801d02ea214442984f91fe2210c01b854f109104f600d80190092012c6908180817f02fc0ba401f8092012c00f87fb061a04f41188856827b007c47c813d00920c343fd804b038a55141a58921115619740b88335009e012c43a94dd11d6200c7d486cf0a8a238c27884e6827b0c3400f87fb009a012402585dd19822f9c1ff813d049a3b62186c4d9001904ae006804b0092009c0e241298bae0a8a00fc00d00ca013c00d801f0092012c0338129000202b4197903f2612183c3fd8027038a0c2c43d812b185a403c24b8409072219ac5048463089e533a094c129003600640c08b5a825345f40949020839f0cc418e412980ce0194186801b001a04a403181cf0092012c450800322fa1d9405c8ffb1dfa0bdca1b401d8092012c00e456782ae14ea2b2d0390d35133e027804b1fba3a6c25e8fe0892312441a944b78cb65622231c04f009a17cc9fe43ff8a6610220e8c04f009a0742132c4f9099d093647c88e309f2246a0e8c59d27f904f643a890f03fa22aa01bcbc5108100760e28765108d0036032806303b2074419a803710720194031804f003a019c0348463103a0034820869126121d8c34a88330c2a20dc40a855b027a0a2c0448855163620d2006c04d009200342ed9628801b207401b883908c620dc17986c1107619740e880630032007c04483530ba21a740c887ff0efe2ab4413900f0152207c416824b07da2234a9985ef054605c441483ff0a62003209ec247049a099409e4463806e0cc441c41d180ca018c0ec81d11012551495b8171105a20dc231883b0ca212dc2c08820896f0134128853101123ea441444638bba14cc29a8835106220a441084498cbe075e27c8fcc83a30124025819103ae1124363403783a2012402587fb006e2024118d17d0ec90746118806500c600dc0e8423188c6202401bc67f046220ec2b2883522361ff436685c3178a208441b87ff0e761964032806300ce01a440e882d1bd642a425b83210b82209c2d38833204e022401b88148acb08c441d85d5106e167c3168829245620b2231c2311076013c026883108c620d49fe85d50b1a20dc2cf862d103a20a4965932d175d118e118883b0092012c88d87fd0d9a1124363833508c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe2ea9f853d10210de61a881470006074c79d85270716000c0e98379067e0e561a98f168717000c0e98f3b078210442858cb708da3fd21bcca5f151a3b7c4f54351828e2b9460882fb136a00041918351074e4cf4825837780063c3a1a8c9b50002074c001850b196e3cea0a3c3310d82448c1828147069e1132187d5632a3a0fe40fc430d992e0aaa172c4b909f23ce49398e8485c70bcc27c8f0301ca3ce2153c66703c214cc183426783e200b212cceb51c960614787404b80963d447a641e7a092091c8348d2b098d05ee03f93f482ab05ec28d40fd8ca24bc49968aac8017002c4d540bb8bae0a9a005c15500162a1c5f980bb17ee194452087fd0d9a03f45fa838b04cd03f618781548177055405680fd0c1e2fcc0aa829301fa2fd483980bb0639055607e8add00020c8c5f982fb03a60be207ec00b150e0c8407e8bf7065a2b742d48bf281fb002c54380fd17e605545fa873914560cf41968add1356070e1728a4a82ab03f433389ab01ea078207ecb2d17be2fcc28781e701fa0bcc4158bf5065e074c1828efa801726ac0aa8bf70016070c12c8a2b0bca0d340e980f50d7e44043338b2d17be0ae686a936c8387000c87b400b84b228ac0aa8bf7069a02b4aea829317ea55b40e18667006e0e1495c81d3261a002c6a4425982aa2fdc1a895cf17ea070e5ef80fd17e505564d58bf306f20c32086c5db20e60a4c05682a304fe53dc123923300fe040ca2c829f194a09ba07ec10d17ee2cb4179833b01fa28ac83e88050da20ae207ec10d0cfe0b8c07e8bf6821b175c25c81e714562cb41798339026a05541518b7704b20e3456e80ad052655cc196884d072a070c0868376872b0cb4ab98293015a175c1518e9124d2497c9a08f4103de040c0d5438d864a4bb48ba901c84b309641bfd40b0ed909665968135097220ac287838d1fc23e8474b80ad0d4e09620f3c37f10562fd43168b2d25621f6c366815503cd0e3641583051f410dfe1a786c10bae29ec1bf86bc86a31b041a8939914f60dfe07a89aa86f30c9c1918bf515ba0c3e81f81550a4d0c363a48b2c83cf2ddc0f391c682ab2cb40aa830d17ea0cc45f982f329e62b7418289ab00020c8c1d3430d80c62b7418689ab05cb1c543a5415597ee0b945fa80fd02a90b965fb8b2d073e2fcc5d38bab100a1b44186940b298e0b941a9430d93562b7400082eb064657445154155935600040aa42e5aae60cb43e981ef17ee0d2c0be8a8700d207dc5f7865d148220043df8a0917e6545c5f842b9ab3e26aa07ec0fd05ca2fd207ecbf501fa1fac80882b90a5226acab9832d2816069489942e3800226aa15cce01145503f65fa92fb17e502ee18880fd03a60ae436180bb255625d215cc0fd03a614a44a540bb8cae03f40e98311066a05c436192ab017503f61a781a50a523a9205dc9ab0f5e26d200ec3b30175006e07e893b003624f400e87eb2022101449340fd803624f407e82b901120c34495859b21ce1ffc3bf8331032e05c449c830f0ca22ab4496900f124e0b8c494430d9272006c49e82b9011217440ba859b0d421ffc3bf80fd124a1944b3890190b1a24bc967801b127a24dc15c808901fa24942cd90bf0ffe1cec39b892685730ae418643758496364413742b9866241042ed83c104fe53dc150808f1b2207c47b49601057209ba186c33101fa176c13f94f7048e364427240fd803624f449380fd12522d6c0b882e3911a24c207ec293065e403c0ba892d126203f419a831681fb006c49e92ef18f9007691c893503ee19fc49280fd2511006e00e801b061a0b8c07e401d80360074171d40b0d521ab4153d40b2ae602b4080c3fb08ad007649c8925061a24ec31c81010fe21dfc00e955506e900764928101003a0a2c4934101861a4bec49d401d925a249417d830d127618e43f887350e761dfc15482a703ca05d480c8c9702021634a688e892b0e07ec493865705c5006e00e85e308360e3400e8175061a24ec297892f126224a400d91bf124a18d40fb8934813b18b404e401d924e0c3449d89390c5a007449783a5072a1634495837929f21f843ed87bf0d9a01243ee80fd126e45e4b1b8934803b0c3449d83950b1a24e4316801d020353e4493401d803a13c4186893b06f211d41d287db0d9a48e449a85d70c8e0dfc40581f107d60404126401d861a24ec49c862d12620e941dd87db21461b3459f8321003a03f21ddc37512710e96495830d125205d42958ffd1da646cc79f4395872a24a41dd892f12720c341d2893a87770c3449d839512521714495837902ea14ac498893917ae49e4803862d09e21fcc3f8866f280a1dac39a861125fe0dec8e89209095e24d405681110aae0aac492439586f20c3449d91c5126a05d491c87f50d9e434c4a3438da7f224bc917893706f20eec49583a3071a3fdc80490af07290eee186893b0aaa24a449c93f9125e0e968e08930872b4744744438d925e24dc49593a122050de6186893b125a18dc1bc892f217a24c449591730f421fd449c955525f618ec6f6893506f6494c07e4379925a24e427a85d7061a24ec31b892725621f6c85186cd2c7624a420d892b22e624c2186c5d706190dd69588926861b53cc36081d325ca0cc418286410d2a32c41dd951d26b90bfe8d782f5a3c6406205ec305266640fc19985230846092a006c00d0179) (ReplayFast.packedGroup 6 0x11e023805315c23f3a0eed5ff270e098414b8125058d076e1e283cb1f9e0dbc7e441bd99aa4dca057c17d037a02ba0eac191085506a679893af097a0ea20d1c4b9017d06360738064830f0dbc21b857f23260a8a058c66709d9014639c854308ea199c008839106d900460088187031a0144044819b0c5a02c44eb86c3246a0a343ff858d0efe53e44bd40b180a2022413f85db031a06441a69541226e502cab484c505fa17fc8b182cd0abe1674a664051831a0cf402889d7030e066c0ee80110d86093c0c889c3211a26341cf853d201501462eb824f031a06440c3819b0c5a01444dc897b05e60a8c0588965060a0e344c6926f0ac226740498e1a8163061c031898d237e270a028c19b0cce014423a839112ca0bec0c385d7031a0cf41278191060a068c0588231108a0fac4e886471d5e273a058c24f031a06440e9899d012602c46f941a3849e064429780a1133a02c470b86af1c3906364e18175042e068c298899d0692275c25c81870cf2066c6098651175642343ff87fd131a1cec3bf86cd12f63ab44b2950b0ee216341e9818d22f2255c19084730b4e45445db92d68347085c0c381a313ae25ec028819b0c5a06a41ae89d10f0a16342c79299139d06a64bd819b05e6068c00886c3060a3f020d1c2170e7205d20cec05d032d06364c6868700a1062e19d8980830f00444ea4147865e5572087c3530505036629d8f4081330cc4807810e80e3015c77f405d8662001a02bc55b1302156c17d8958800f40840028fbd00ba01c413a8057000a001c04c95af0022403c06c80892ae60cd40ed94dd0ffe1cec0d4833503b6537440186cf0ffe1cec168903112e61cdc4ae40d9866a00147de80070132076cad7808929ba1ff485187ff0e761cd4807819112fe27744e3899105e646bc8d686070c2255cc387888712d2079418640718132001432193b92b5e0174528800701124c9419a80051f7a076ca6e88030d9e1ffc39d801103aa4f6c80780710bea47441c9838f09360b4418e82890c42456c1db81a901b240c44b940d983b653743ff877f0e76156c16f82e103fa04c44ee84eb047d01c60028fbd03b653743ff873b0022403c168824b063a023c144960103520c14038855b05be3dec0fe8455134101c61828959130225cc17d84551ef5017600395af03220174ab98001011217447de81db002207549dc93db201e0c14168870f063a07e4115862100fa01d403c8285046e456c097846904965164054802519b20edc4a084f10a2e159425c80710319017600383352b5e09d4ab980010112076ca6e88030d9e426400882752ae607549dc93db201e07e403e8075049602a4177802519b222b44a040078c86183cad78fbd201e001c02e809904ea4ee40448011132a55cc168870f0496269c0fc822b28b2023c22a858317c9017602e8006813355cc000405d8c864ee4ad78a510c1e3ef4807805d01324c94000409984ea022400889e5130a26544f082f303fa55cc168824b060a269c04784551eb5017613a8057ac02023c12540078c86183cad793b9201e001c52880572ae600044b78305158202244e689e5130a26541458d411e9e18cc32b964b03fa27047e389e080af190c9dc95af14a2183c7de900f0bea17e4ab995af00020c145608089002226144ca82d1063a269c310845522b659547ad4007866a190c30795af27723ef480780070bea41d4ab9800112de2b0404489cd13ca26144ca89db051618f42a4885516d658fa003c6430c1e3ef4ad793b9201e55cc000896f060a2b0404489cd13ca26144ca89db051618f46a0885f10aa27044f086690baa1262002c00500ae0cbc003955d0d8a015c056832f0d2e001c04c852702e20174002955d00160e043d084d3281603641cf8a7e81b302640b8800b00ae02b419786970a3e0fa426980070a4e1f4caae81a5037a08ac1cf8a09163a43c45d64099aae6015a002c0572ae6015c056832f0c1e017406c90f30f4e1e8c3688713000e26d40b8832f2aba2a4446988d5182206442a292270a8e141459c800505e60d9413a82772816092c7568759034a06d404c87031d021f340c540d98016015c19780ad0c1e1a5cab981710a4e134c1cf8bb2800f015c005800701b20cbc056860f146a2d6c59c81710672147c1f483c1136a074c1a980271e2d036602b805d065e02b43078007146a30443d190f30e321b443d385450a8e0afc2298b5b167205c417983392bae067413a80ab065e02b43078b5b20e60d4c450826f07f611742ff803910f621bc48f813d0559001e02b805d065e002c00387a10d260e02003c00b00ae02b41978697000e149cab9839f02e2134c50d40078016015c056832f0c1e001c0b981d30a3e009c1f483c10d8a0e52003c00b00ae0cbc056805d0d2e149c1a08007100a1b443ff877f07021b3c0a3846b072211c430586070802209441189b31352491c33485470a0a2d6c4ba89b102e20bccaeb94f90346134c06c9292828f14740b88b5a80af0d4402b800112be26cc1508147030d0a86328863305f6064425c841712ea4bc414587ff0e6a1cec3bf92d922c219cc64b81fb0b1a0aacac081e513620a848a041478c663d4c4a1897480af0de44d983510ca2257c00d92350ffe1dfcb38858d100a1b4417d8417028e074cb3c8365064209d4a8e82470716149c77e80571121)) (q (ReplayFast.packedGroup 6 0xc0a06ec0eb08d21354877408580123f540238e95097a0f140188e6101e2053c8a693b7040a10042cb91a91fb5020622980091faa00c47308481220a121c7eb841303ba2eea020c0251c4200247ea80471d2a00c4730814f084a02140408fcf097a36dc78981931fb203ac76280dd090244141ee8061082a3f5c6ec80e90081037602380091faa3a540408fcf097a10940188e61010a3c4c0758fd901e2053c021812f00c23f24390875f0df2047411b811e810b00247ea83c51f9e020621a8fd8804b00947ec406187ba0562012c05500123f540188e61008e3a5401283cf09ee13ec7e8805f03aa325a012c1151f9e04ec7e88f130362449406e804700623b1401284251aae37640a280f700aa00247ea80311cc2011c74a815901e2053c01980430306021412e815306d20182012c0dd00123f540238e95006239843eb9361004a02046ec8d53044205140a98159842a014c0b4806482a703c40a78033008653aca46414581ba43b209dcf13027306c421541159e26111406e94930362228c65d8dd9262a3b142158fd101ee130c15140f78012011c74a80311cc2053c7e49105080606f202ac0091faa011c74a801100aa3f6425e8fcf01ee3c4c0188e612926228c08a40f7808e3f647898e211d2a03bc02a81a30021015600880091faa011c74a80311cc203c40a7805f01ee015410a81390a0e1e4437c811f053a2544789413980223f5c24080e91fb10156008805f00123f540238e95006239840a780330086015207bc01100be00247ea80471d2a00c4730814f0066010c02a8f9f00123f540238e95006239840a780531f924414283878f0f221c0c37c8c9f05da4f0202fc0091faa011c74a80311cc203c40a7805f079e0f2c1e983c503b63f447e48fdb1f9e00641648f9f01ee04ec38587050e861be409c91771b5e14041804139a88a32a420983f081ef011c74a82d5030e3d92077c19901c754247e240099fb203bc07b80e31fa2011c74a80311cc2053c789816b19be3f3c0a28e21084e074c0c881a700123b1409c9482828b06c4579413985e203947cf40ef81ee03bc0718fd1008e3a540188e6101e2053c021812f07860f247e78fc90996051428740f781ee3c4a097c03304ba443c00186fd290903de0718fd1019a034caf481b11c4103be789948f0902038c0238e9500623984077807700f601f41ec83e71f9e3f5c07b94890f9903de7ed8fd1008e3a540188e61029e00cc38287090df23f6407b83c71f3e03a489f811a81ef00c402380d701a63c4c6ec8e212a0e06c46ab40ef8902522c7894009808e3a540188e6101e2053c25c84cb02723f3c38483c3001103a60ac80ad0005038ea6a8f1281373b140188e6101de0d9a035c5f71fb500c6789822d01363c4c0978ec502a6033407480dd01c6016c7108dd9006205747ea83cf035210942138fcf24263f2403587050dc64e3a035c09b025e3b140a980cd1e2603a402d80dd1c42038c6ec803102ba3f541e781a9084a01dc2138fcf076a00ac0238e95032601d407b803b00d61f54a16824f04163d92035cf1302a6038c6ec809b025e3b1406680e900b60374710803102ba3f541e781a9084a109c7e792131f92100c03b83b506d2011c74a81931b621bbc37687570dc601aca3684f3017d06a60238e95032603dc9a386ef0e0e53ac798822704323f3c0b1cfdb20de3d920aec15300ee16647eb415394ca3c4a097cf130e9a3f64a84907281373c4c0e98f130136069c7ec409b9fb23b140a98fcf1fae137426b80471d2a03dc10b8fc901363f541e584b91e26058c097823f015a0acc01d82b71e961c241578f9f0b2212820a9c0471d8a026c1d0856902a612040ae4153842e3f241b580471d2a03dc04d8fd50796054c25c8f13047e00ec8a881a90e0a1c2438687550ec21e5c03583870e421424200858f084a11547ed8fd101d646a204dcfed013508b66208fd08137026c7ec42179e26085c25183df02c6146210bcfd9042e37647ea84b91e2609dc130822d19e63b12116cf13008e3a540b180f7010a00ec38486f1045a46ca130cfd51fa23f5c1e784a704c108b67898163036206cc7108fc5019e21fca2082551eca3e0c074822d19a60f541ee8fcf287a3f4213bcf13047e3b146918fd684c3011c74a8f132a023b1407b80311faa054c25c816300863f4406b823f00761c2488782150616014a11fcf13008e3a540c88193296a037471042179e2613847eb41d980b205d20d6c159015a50820aecfd702b31a44294409b899a026a0a2c49b1fad011e0238fd8822b354c76240ef86e6354a023cf13035a13bc78981ad008e03bc6ec80d714ee3f42023c0471bb203be1308f12808f08fc7cf8fd502b20a0c13b8ec51e2605740d681151f9e137c10b8795028a00a40778e6126e23f440ec81bd08063f24023805304b907660188f9f1faa05642409105008e2b84029946f1c421b5420094d8822b0a0c7628031047e3e7c7ea827703b21d4c372811483b30a0c762808504ee08fc7cf8f1302ba06b411282292536014c7c18fdb044207647e842838aa23c4a13bcf13035a4a6c7308ec51aa6098607187c2847f3c4c0d6933900ea412a110cfc9220a1ba2029cf9f0442014c7a54237853a000a10bc3cf03b64dc47e841dda08214b2029cf9f043608941148f651f063f6c130802903b9) (q (ReplayFast.packedGroup 6 0xa9427340f181de176c163815f012209bc2fb835b0706139c5b2941c8123539c04883b909cd03be2ed90bb284e0b3c2fb826e81db0a4c18e80ad209219a41c2810c81d708ac1a99295005e464c27340e98bda10e42fc824a81c70a4c66783e302ce09ec123824b03ea063206fc2390d01037604481e9066e261206bc731066219dc18740d3800600040e9850b06463cec13486c2819f11d41f540cd860e006a064c001003903061588563192d02ae131842081430e6c8078398813b071c11d409b839203ec0ba408b84f617f200ec4e90116022400e895d013a25bc32896830ffe1dfc04d896d0c5a176c13f965d0b1a015c339409b92c602744b78651003a2574b4187fd2146026c8b9895f201e0c843a48958813702744b784e9003a256c4ae88bf0021022e00e895d12c602744b7809b12da022c855895a8117258c00e895d013a25bc04d896d028242a43df85c112ce13a42288bab12be1ffc8e296370efe1634045409b813a25bc19f824f003a25744b190e70ffa428c8b984d302e2067200ec963013a25bc008801d12c2196c23889190f4e026c97c895e8137258c00e896108e202744b7809b01420224055896d0a46256c8d690a30ffa12ea055c09b0cfe0f4429540a1813a25bc4b1801d12c2026c2e8953307da256c29180a112d9007604d801d013f0e7c295401d813e0074298809b12c602744b7852302ae256c0b8888d12b1027e00e85310036004404e896f12c6257c1a08ddf09fa13a200ec09d12de026c00e801b013e149c1fa842d03a6043a04fc09d12de004423a806112d2446c40186cf115a007400d809d12de25641a3801108ea01844b4911b10061c5c367854708a6027c1d084e7089e04c4055819e813f02744b7911b12b220043df87cb02c2163404485d904fe17fa00ec01d0136027c4b4806108ea203c293409f813a25bc4ac809f0742032204fc09d12de258c008911b0ffa428c3ff873b12b204fc47a81310322026c4098817019a52ec060908704a20fd422780ed0a4e027c66e40cd8cba02245db81fd05ce1844148828f02aa181200ec011013a25bc00e89690cb2446c40186cf12b203241d094e909e21504229844f015603040448bb7185207f42c6825b04ea5392064d11b10021efc57d816103f60944044401d87660074a7440a1980613a204dc5d9083602844b6867712c6256c1f6809d12de02844b684e90ca2026c1be81710e61026e04e896f066a026c89b827f220e516c6ce40a1813a25bc4b1839f12b64b5484691bd066a446c34d89690ba2022489b827f220e0e24a2d82492c020b3204ec4e9019202844b086550d8225b400884f9019a25744b1809d1f9a317c2c68a8b12d10336050896101921b044b6856112c647044ad40c98142258406489590cc60044290895d019a0224a61866509d225a40eb8962819b02844b080c90a4225744ac80cd12d207f43f18962819b03241a7912e81932564008801b0142258409a81d305ca13a2050c0cf12ba0284064896d27f24564a628963019a190c23a81ab02ad0336008895f09d255543cc40c98cfe02849fc9159298a033400d81d3129614a423a80c881430044067895d12c6199c2eb86c109d225b4069960703a644a44af84750546035c07c80a107d5035e00d92b90112024c87040d392c61b044b680cf12ba256c22a8bcd21d5033e297866703c251a419a839f0a5604840e98b36819b258c050895f002244a427440a1814213a2064c5d70cfe0fac4ac8339166e14ac07c82a28143004430d862b0c86191c4b689670b82258c91c87eb0fea43cc36780c90142256c8e089610a5e40c44ae40a182e225b42eb839f12ba503c4b08533003655b40e9831f0142022435792ac8193147c71783ef12c214bc4ae409b976e2562045c18f12b101be0378396810f03242ec82c0810b094c739408186824caa023c447008d01b63178bb080d700040794061803a4b3202fc13d011501561a584ac80a719f4633404781be117a020c895003500ee7f182811f7d00ce03683ac8063050c0848148804b078c16e8313026604f2004cf13001203340128e2101a6033c0688fd11bb23e0c2f8842308160a8a012c02505fa06c47ec40258012376406b8fd102723f62004c0331f3e01540048fd500be13cc7ec8f13004a38840238e9500623984078879b00b6107c0c881a7036600ec7628fc50e12021c12a82d8806700c4004805f220a01547ea84f300823f447ec83cf1e26011c74a8e6101e200cc174805306c6038a02fcf13008e3a540188e6101e2053c02f80091faa011c74a8061097a3f3c25c80411fa23f641e780311cc2053c01980430dfa443c0358f9f043608a47b28fdb0afe04dc83082a280d7011c74a804300623984019814f00123f540208fd1079e1bf48878061097a3f3c25c8f130f36016c113821902c501860048fd51fb23c4c0128e21008e3a540188e6101e2018437b870301de00ea030c0471d2a00c4730814f01e23c4c02fc11d023e0a7420740419fb23c4c0208fcf07ae017c25c947d20ce282202fc081008e3a540188e6100be523c64b405f80823f3c075808107ae011c74a80311cc203c40a7804300be026c09781a720963e7c112822900d63e0a020c04100123f540238e9500623984078814f00860f147ec8081025e3c4c07580611f92021406e8401046e) (ReplayFast.packedGroup 6 0xa74037800100ae00440308651032218cc07e9555013213e402589b712ee1a6c02e828b0ffe05c42818735111a030406595570551026603080fd2aaa0264037806101fa13c402e800502fe190c23a80af01f60a7c14c81ca81f702bc037805d02fa05fc25c829d0002018407e84f100ae0644319862101f60ebc01680ff0516116c28187ff01821cd439d82ab154e2d5207fc58d12fe163c4be81f1211103f632890170fb24044b3340fb8a62000402b830501f902be002806f00ba05f414e800100ae0c1403086510d361ffc3bf901709e202bc31080fb053a01bc000805d00ae0c1407e941d2bdd03f627381a11dfd03ee32184dd0af6461c9188efe815f001423a864300ba0a7c2448c83062a1a5c807857b022605440d383571f7a17bc1514099853a01bc000805700c21944334869b0ffe1dfc80b8aad09e20174002864308ea0a7c64183b104f1018614e806f0002045c14e806f000227342408099132a0fb4030858d130a542c3ed805d214649fa030c48100de017403080818ba60cc4291956280c30a740378001090201740be817f05f601844f081e50ba6148c4ca87b313b6473c1c7826680c31204037829d000201744e680110ba60cc4291899514120bfc4e0806118de5602030c17f092a0dc4abd80af00c101be037829d01020042068ce751be60664779406fa8fe01bc36082fb0899020618281d305f60c8cb21406f80de074c14e82fb06460202037c06f053a034419081d300360bec07d900f1f7a1c3c1f989c1060a261477f83390a7a3bcc24e8353087e3944a3340fb80de045a068c29d03a60bec040c3052c8501be0698edf05f6194431980d300de1a6c40286d11dd216340e980fb053a0d041b282750102114c07b81c70bfd01be0e980fb053a17242e885cf01120c14037899b138e3c642ce8eff04fe10c406840fb81a6194414e8beb000a074c17d80fb0b5e171c07e835f0ace05c43ba837c81fb000c7a096751e763bfc82b8523267a108c7fa40fb81a6599c17d86331dd2163440286d103a60a741a080812cf20d94229832104ea0c141ab88a10bfd034e00d829d01a501be037833101f618cc17d80ff00022714198897906764cbc4e385d50022250c07e84f9000a01744db8643201e19a423a9563053e0a6496140ff80de0cc407d82fb01fe004400d8341246a03f43ff80050efe403c80c830f088626da07fc33103a6000c2ae40fb9392000c19180791e1d01be07d8c3f00de004207dc0fb0006273400189c5139203fc1a785350a66266c4db84f90ae6316c4e340ff800625e42b583050036074c19c95cd068903ee07d800101fd03ee4e680fb01ff074c07b40fb869e4ea44bc89c51392271c2c78e2501120cc487b40f7860a15ac77f40f3a84e4f6410488f281e30bcc99740efa2761a7a075c65f1f99039e14a951f03de0b1411784c681c7000402b40df8bca09c206ad2b10f1649d204ec765013903462ed85fe813f0d5477f409d838a006a048d00f2a1a19ac0f685d51412044c2c485f5017a119a03ecc71199d01ee03d933f096901e60e980012a0606945ad40538c621944029846f18fe0a2448c82e9058e1decaca405b88e2198c36f8e2e809b01345af8b5112fa2d7491387ed0b6501360268b610d8225f4984850a809b2d745a884f90caa2d24021c4710c1900be2f482a2802f049400b829320e63234273812d005e1de4a9781c7089500f601e8043009a01e402d8293007a4c2479f8f41005e0274292405b8526005c18e86031cfa07dc3008247049648cc2ea84ab011a169400983db04c901361498017007a180c1d5807d00ea013451b40438526005c01e86031b1e010c0b3804d00ea4e4c01e8cb0809b0194103840c80870a4c00b803d0c0628dc69d403d9e7e00f414980df008605b42634043802e4c2401e8293058a55cc0f78241035a0134295403d85260b1c06f8017015a00f42eb9573267e07dc04885fb209e169201ed57320e64c247a08f3f013e507200cc02f0a75005e01e80e701d24c24075801906b6005c15a401981d603bc07480e7007a038c1498cb100320c7402182bb048d010e6589329053a16ac15a800900b6535c7a18f391c9e3a146e5822707a6010c06a8188803303a40758cb101de039c01e80e101e20aec6588293053a0ad402d80191c9e380c9948e8502361bf437380d11b96535c18e40d181a227fa078c0ef01d203ac658823d01ce00f414982cb057a14fc7a040ef81d20a4c839831d005e4342076c481000d03868ca80e10782021a075c2931882101a073c0eb01ce1aa483940e781da018c05680e681db0a4c0e69505080d03ae14980ad053e4f6c067c0cf20e5039e3078dda819f02b42eb8100807b038c14980ad007a183c031873907d6033c23d8525063a1f4c073887b253604a4a67842f0a5e139a073d333046a4cfc92f84690a5e3cea048c293015a0a8c08181ef0a26547a01ec293063a00f4048835b048e092c0fa80e704fa4dba048c0e903ee0a4c18e9073007a038c2dd8095012221ec16280ff03ea04341a981b501d607bc115890118c10246705830a807b00f4149831d20e603a498480e3012200bc0d2954f024e077c1898309036d024604886c8807b0a4c18e9073007a056c43d409185260c7483980e900f2038c2ed955d098e03b407780f102b6048c048826f0706)))) (q (q (ReplayFast.packedGroup 6 0xccca8680250a4e46bc14987a121e6219c40187a7002615142a384f908aa27944d18a4102f60222011c00d00162724afa8061003a0ccc5ce887a801b002c0088005000e003400a8019004627344e489b700c213e400e903f06664c24a868527011e22ec149899b10ce10a42ec80a9043a17fc03b807526c6169400981d08047002c008801500320fb4002800d28b6001c011801d00c226f44f291af2a6659ac3d085c70ba2268c1c0821d01120cd4ade40238016004400a801907da001c2688005001a516c01291af00461e844f288030702290419a9137011100964e09573281605c4a7d4023a46e004200cc0070016134400880050196264c4ca8863131500560028014801b0014006801586621b04245400d802a05c400b800b00c20074149833329ee001481f85272612001c2688011002a05c433f824b010257bc0748233050e17bc151833527ce00341f48ccd00323c3c19587450dce008c27c89b706fa2702011ce2d13fe377200bc00b000e26f44e489e5031612da00ac005000e005401180170a75008e0518015800a005400bc3310e6203b429340158016001c198824b039e0c6c08380ab0139004e01480a10025002e00a800500160ccca86903f0a4e4c2400394f3052655cc756814702fa05fc03c85b500ce02441c84015800a002c056940b2ae6228415183fb09922c0c012400d84464e4c43d400b801600040e98003000a001c19880d71e6a3c3c9b182231c962ee40c2936f1d69002e00081d300160c14001800101ee3bfc0b980b88017001400080030016003400a8335000e074c18290d501ee22841518eff1d020fa406d8ac1097e0df200ac1d306623c3c78b8305013d003636084a88017074c75a40058662002c03c900f001a0054aaa8004802b001c807850f0016009c79a400d802a003480780070a1e3cd2006c0150016403c0068f0e802b009c005400d818e0c8c274800d09e60012006c0c7000e305ca798293005a30ca005c00d00c20074a638089000e4c24360903f0a46004400a89cd136e002c19f9248802b001c0068061003a4c2436084d1207e148c025833300220054029839f0f32269a00ac9a9008626d2006c00d13ca53cc4e4802313460fbc00689e5000e26f400e80171366012c287863f22e637b46bc879d06f604443c3849313ba199436091091eb2025c00a8539036606fc045830502dd005e321800d002e2792011c00d0ac2279200bc52327dd0036006839f1345003600389c92cd626f2003c017001a03240308001000e573c299834f0112015c4c08305066e3e92003c0230662003400b80c900c2000400889e51392260419d85b104620e0400389a30f421f3a006c023001a00d400b81d300ae0c1477f82310a79003601186270c42186c017909f02161224972800d05ae02342f7824a805f008c00b861b0c42189c0178331006a186c34881d305360a6418d819702f61de412c40358046186ca78402f877a055c1fe402380460a9c0118667005e0a7c23e803506620c5c0e792e50d5a0b5a01ad665004500be0119665005e005c00e80610c822764011817700a226cc4e484590a5e268c3b4899306620c5ca8e86b5049900be00b801d00c219044ec802302ee01444d989c9004259940e9801b08b214bc4d18769132607ac044830500ae00d2011c0170072004400e806113ca272401186430059008e011847d0072005c14f8669005d00e601c8017000600040e983051dfe00042a1856b005a2b0201cc0170002074c011847d0c860a7c001866906be15ac05c8ac12cea0d0479d8f170a460cc404083532092519a011c0170046190c23a829f060a19a401780010006074c01c8ac11dfd00e60118643002e11d414f8669005e000400181d3060a3bfc00081d3000615ac05c967506823c5c45082d6805f0c1400e805700c227944ee898122360cec14587ff0e760b7c39b81fb011255a413f85db04de00bc1988374805f07040d78efe8047005c0118001019201844e480170192018400089e5002e0004008802d86620c5c00284e3039d008e0e78181012a0cc418b808d0922092a00bc333004653dc98486c1002e56c2011c023052600ba011c333207e187c23e847508f6008c01680a50a4d00be00b8d9126121b0419980ad053e19a40f38b5b184e502c01c82410a19005e00b819126120ccc81f84b90526051ca0595731d5a0a8c07381b9034a06d4074802f018a17bc1258247195607d402f85230832029c03d807d00ca0f340a6846702ca392c2b68eed008a416c365872f1b42021202fc1a526de4ccc2334017a6120ccc81f85bb028e502cab98ead01ce05f40bf81b500fe01a4482805f0a4e0094089849f002d009681f83330c42149c43385bb058e02f499f8239272651340db40238056008c012409981621b0a045c5d500ca1684045406f815a502c095957280c301840f9806e80c30a74037800100c2194404c96710fb2404452080891756015c3198ee92236101405780c112e502662c6829d00de000402b80610ca202642e485d10b9e02240578203018226844cd83c101e62fac04a805c81830834169908712fe0c8413a833b01dd02be14e806f000201842e880890b9e015c18280110c6602bc4bc897712e60bfc5858970815f1744044820306961724008833b12863e9427c8537137607b410482508133) (ReplayFast.packedGroup 6 0x21400b80211446195450f847123821a1442c8a1100c6097a010c085143a007c513922b143d007e042862d1445005e1928327002e007400a8321003e023c0069612803f55cc00380ce802f005c031808f001a074c7a0821f0a79005e19283270039003e00392b88017002c6cf8007219a148400b83050ab6003c19b800112c226f44cc89b7064a3e8c1f782a325f6005407c8179063d005e290800700c60e44065846b0b8a0e744de8999040226da007c5210002172c02c8961137a266404489b7064a003c97d83ef13521fc43f587350efe43cc04e92b10a3e04442788171063e16dc00a90f88017367cb0a80608013033435f80078cce001c0ec819103a6002435986a91e81002600f800700220c9c0c881d30016005c010800900523d040c881d3032a031c33286670d4a3a04278861f0c2a12f479590af08ba12ca004c0090d4e3c3a010c0070cce188430a928504d600c40a590d5005201cc010956d0186026a00fc0070086066c00b86670022016405f813503a60bcc19c80a52652009a005c01f0016001c0cd80170c9e00b4021813505e60ce493a80d50f1a182439f402d802e002c00380c703361994327862d238203545a98b15005a0b6c036858d005d00b600b80070336002c8e0862d01aa2c543328b5308e2193c3ec878309820e8c2b08b22804f3a143548e78803f001c5a3801f000e01a200fc00b000e066c179864f0c5a19d43f286d12b4a0042005c0070cce0762003c01f000e005c333802703a600cc01d84f9007e00b4193809f060a000c2858eff0d5233ec78b827f067a002a01dc007004e007c0e98f39000e007c01381d30d4e3cd2019c1d3130213e479a86a71e71009e00b86650a42136c4bc897312fe11244c0401f800e005c33284f1003e148426d897912e603ac4bf401f8cce4d8c8c2802701ca13c400380170c9e49cc00f86a70d52502c0198a0b003627cc6c2928a806701c477f967b0ad5007e2eb82a30c4200cc18b90e3003e32ec02040338d663d02013c667000e4d8c2788065230a009c029402fa38a0132003c02f000e19e400b86650cce00ec27c803300920d3c290940b060a156c00e85531f6a271c4cd8d17068501260198017007613e401780488067005c01d8033000e595cb1e40498cce074c00d807924e64db201dc033000e005c327803b09b60c9ca5f809f0fee13a42ad86d1051657443de8a42807700ec01980070cf2005c33289dd002a27242b08471134646843ce80632602007201dc033005e001c01d89c90cca277400b8667237e264c2b080b71fe6268a01dc00709b60c9c0e9809f060a15c2019c0070c5a18e4274802f002e199ca05832d2ae61aa41a7851103a60ae400d402f800e00bc019862d0c7213a40318014806700bc35386b3000e005c3278621002a00cc02484f90ab64092019c02f0d4e1acc0038679002e188400a8049060a000c18f855b003a35d44e481710516016a017c6a70cce00cc07a803b0a1e00ba01dc6a70d66199c310805d2ada013c0728cf1007501763598621063e1a9c35986650cce013c07293a719e20252027c6a7002e1994333820f273e42bc9e68f4880671a9c35986650cce1884af292870632326c1098033060a449401e404b8a1e012c7d9402f8096400a003c04f0a4200bc35986b1002e199403e80f500f601fc02f806700ba0fbc003407d8c422a1203dc0f500fe017c033805d0112217483f8272809f00bc35386b3002e199c0e9921d05c60282017c0170cce0234354804f005e13e4029c66700a6018c18280131f6a4e7477f4053802a3cec9ce8ffe805f148400b866500fe00bc029807b00021564031807c809f074c78b80a109f23cd40729273009d028619c8076811b438c1a790e480f3185400d81351d4209ac79a402981ea004200bc6650cce028403c808d00520bcc051961501160ce40e980a5267e07dca05801728921aa42c78f428147199c05080a300c3000403040a3860a199c050808d00f20bcc053808a8143199433386150142172c05180a901560c94056801b147a28eca5f8eaf0fe21eb451c40ad8cce028405480ab064a18841a78521000226dc18f8999137a4bec0b883ef24c102ae06489f68153064405083050cce036c05180a78672074c052cf030d523bca051c6670142036c18289770002000c19440a1814619943338621065a57946c480a128162a1435480891376074c12240a38cce02344bb80a1864e027ea05832d0d52002204ec28b2b51025e04780970011026627f940a812f03d47a04095842200ca002c005013100de002803680d700140354091800a3242047c0050d8502360028b428117001451f4085800a2892040c005141901fe00289e280fb00145d0407b800a2f6203cc005186101de0028a5680d3001461e4067800a272a032c0051305018600289be80bf00144ef405d800a2692029c005188d01460028a44808b00145194043800a2d5a01cc00514b500d60028a54805f0014632402d800a2da2014c005185d009600289fc8047001450c4019800a294a00bc00518550056002852a80270014a9e400da81655cc19681a50079002e2ad87aa800f0b0c3c48272800b005400681d30016004400384d10046001400e8061137a279400b84710c1a05c47a8805c800b002c008801900460fb400384d1001a30249cb8005207e)) (q (ReplayFast.packedGroup 5 0x5c1278013060a023c06e8fc106fe0d4c0d98f02800f005c0098305001e006c04785d702520d3c39c8033000e007c01081bb001200340118017011e1ce4008801d069e175c01f832102e204a41f480250032002a012c06512ee25e4024802d0d09008ea678015022600ac70c8fa329fe084c12b8f5e8043005c1828013063e165407c80151f461d7413f8c81077e00347af82571c31007e0d38c09272e0c7c30d862701f2120c00a84b10095006e0078017060a004c7e080311e06069c0d981b10b060c6c7618fa71c3a037412780550106090c6eb400f802e0c1400981d300363c0c0e98017060a004c04780910bae04a400282fd001e00bc04980e122c601d413685ff10d607e42ce9048800b0014068804306b1006e0e98017060a004c77f40198032019c03f82f512a9006602480191392470c4aa4019891e406200bc017065a0064919806f011d006600b832d20e609fc00c834f011d0066196907300760d4a00bc0170132074a00bc32d0079003e0948087231e10cc007400984fe00e2002c019000a023c285801a800b006400f84e9000a005c00989f3001227a419b836121be009a00fc0d3000e007c00c80050036010419a81c2803f00641828faf003e1a64047844c803f282c0028a59001227bc19b801e8013175c1a68008803f005c96e92888033006400287a50035006600c801f000a005c00d81d3012d007e1498036803300540e98063011e0362002c005008a020402687ff0efe00840ba4005808e00640408005003e0094027801a803f00a419d835d006a03c403b40058102008c02687fd2146007c045853b00a2014cb22800480a7023c2aa40238102006c0118025009f01ac6f480288047011c00c8081004600a419d807705e64cbc01a805106ba11c4045402380460204014833b02ea2ccc028404d880a00a2023c08103ee0094175801b0646011c39a8db3008a191c3d68076808f00a419d96108027013c0c880130ad6011c026401380262b0407180b900ae07fc2b540498c5a0122027c0e30171013605c800700ae074c001804106ee0c44b3a40498c7213a2023c01700250036023834f01120004047800c808f502c05a4043820a54ba020c00309d900fe94383170536093201dc007017500e61a680de8067001c8654031800e0d3c7ac402f808e0462016c72b0f8900a600f8038804f005c97d4021ac3201da00fc0cd003e018c00a90da803f006c0e9807701020bcc00384ed00a219f40ba85d7004a0c1403582f90aa63bf4188808b002a0bdc0598ffa800b280400f8085002e1a143fb86d11446008417980cd06c20cd419d8005298a289a010ca1d003e) (q (ReplayFast.packedGroup 1 0x4c0018efe800b005c0038009025214842b08013060a074c00a800b1f761abc22080048013001c004808907a2005c0098305011e002e00a8fbe8013) (ReplayFast.packedGroup 0 0xb80050002074c00b8005060a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34559 : (runProg 6 (evenMask 217) (s34559,get4 s34559 0) p34559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h86 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u86 Z1058 86) 93) 117)
  have good : Claims4 f s34559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7844 u46 46),(R u1 Z4 1)⟩,⟨Z940,(R Z4955 u91 91),Z940,Z940⟩,⟨Z1924,(R Z5773 u112 112),Z1924,Z1924⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z6944 u16 16),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z175,Z4270,Z175,Z175⟩,⟨(R u120 Z1215 120),(R Z5261 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7199 u16 16) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4682 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1418,(R Z5402 u112 112),Z1418,Z1418⟩,⟨Z2256,(R Z6310 u16 16),Z2256,Z2256⟩,⟨Z3420,(R Z7442 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4810 u78 78) u91 91) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1729,Z5670,Z1729,Z1729⟩,⟨Z2658,Z6610,Z2658,Z2658⟩,⟨Z3713,(R Z7642 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5005 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1975 u118 118),(R (R Z5799 u112 112) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2938 121),(R Z7000 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4346 u91 91),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1300,(R (R Z5295 u112 112) u124 124),Z1300,Z1300⟩,⟨Z2176,Z6078,Z2176,Z2176⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7284 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z466,Z4732,Z466,Z466⟩,⟨Z1500,(R (R Z5456 u91 91) u109 109),Z1500,Z1500⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,(R Z7463 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z732,(R Z4854 u78 78),Z732,Z732⟩,⟨Z1765,(R Z5705 u124 124),Z1765,Z1765⟩,⟨(R u120 Z2699 120),(R (R Z6690 u46 46) u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3739,Z7700,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4076,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z5029 u109 109) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2018,(R (R Z5825 u109 109) u124 124),Z2018,Z2018⟩,⟨(R u121 Z2977 121),(R Z7072 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z327,Z4546,Z327,Z327⟩,⟨Z1331,(R Z5326 u91 91),Z1331,Z1331⟩,⟨(R Z2210 u47 47),Z6146,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u120 Z3292 120),(R Z7349 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z532,(R (R Z4769 u78 78) u91 91),Z532,Z532⟩,⟨(R u32 Z1563 32),(R (R Z5478 u91 91) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6449,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3585,(R (R (R Z7487 u16 16) u47 47) u64 64),Z3585,Z3585⟩⟩,⟨⟨Z751,(R Z4875 u78 78),Z751,Z751⟩,⟨(R u4 Z1822 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z6783 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3792,(R (R Z7731 u47 47) u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4196 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1162,Z5199,Z1162,Z1162⟩,⟨(R u120 Z2062 120),(R Z5860 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3014 57),(R Z7136 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4611 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,Z5376,Z1364,Z1364⟩,⟨Z2234,(R Z6218 u46 46),Z2234,Z2234⟩,⟨Z3372,(R (R Z7422 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z581 68),(R Z4790 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5498 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2602,Z6510,Z2602,Z2602⟩,⟨Z3645,Z7586,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R Z4897 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5754 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3862,(R Z7788 u47 47),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3976 u78 78),(R (R Z7852 u47 47) u64 64),(R u1 Z14 1)⟩,⟨Z956,(R Z4960 u91 91),Z956,Z956⟩,⟨Z1952,(R Z5780 u124 124),Z1952,Z1952⟩,⟨(R u57 Z2918 57),(R Z6967 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4290,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1235,(R Z5270 u112 112),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z6018 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3196,(R Z7226 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z428 65),Z4692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5409 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2266,(R Z6326 u16 16),Z2266,Z2266⟩,⟨Z3427,(R Z7446 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z669,(R Z4840 u78 78),Z669,Z669⟩,⟨Z1738,Z5678,Z1738,Z1738⟩,⟨Z2662,Z6634,Z2662,Z2662⟩,⟨Z3721,(R Z7666 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5012,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),(R Z5804 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7021 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4362 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1311,Z5305,Z1311,Z1311⟩,⟨Z2181,(R Z6098 u64 64),Z2181,Z2181⟩,⟨Z3244,(R Z7296 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R Z487 u78 78),(R Z4739 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,(R Z5463 u91 91),Z1519,Z1519⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6398 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3505,(R (R Z7470 u16 16) u46 46),Z3505,Z3505⟩⟩,⟨⟨Z736,(R Z4859 u78 78),Z736,Z736⟩,⟨Z1789,(R Z5710 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2722 53),(R Z6702 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3759,(R Z7711 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4092 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 (R Z1125 u85 85) 86) u118 118),(R Z5037 u112 112),(R (R u86 (R Z1125 u85 85) 86) u118 118),(R (R u86 (R Z1125 u85 85) 86) u118 118)⟩,⟨Z2024,(R (R Z5836 u109 109) u124 124),Z2024,Z2024⟩,⟨(R u121 Z2981 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z332,(R Z4564 u112 112),Z332,Z332⟩,⟨Z1338,(R Z5360 u124 124),Z1338,Z1338⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨Z3323,(R (R Z7392 u46 46) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R Z544 u91 91),(R Z4775 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1573,(R (R Z5482 u91 91) u109 109),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6466,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3614,(R Z7518 u46 46),Z3614,Z3614⟩⟩,⟨⟨Z755,(R (R (R Z4880 u78 78) u109 109) u124 124),Z755,Z755⟩,⟨(R u4 Z1831 4),(R Z5732 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),(R (R Z6790 u16 16) u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3823,(R Z7747 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4219,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1172,(R Z5212 u91 91),Z1172,Z1172⟩,⟨(R Z2078 u112 112),(R Z5872 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3039 121),(R (R Z7169 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4638 u109 109) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5383 u112 112),Z1394,Z1394⟩,⟨Z2238,(R Z6234 u16 16),Z2238,Z2238⟩,⟨Z3380,(R Z7428 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z589 68),(R Z4794 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1659,(R (R Z5506 u91 91) u124 124),Z1659,Z1659⟩,⟨(R Z2609 u118 118),(R Z6517 u46 46),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3671,(R Z7602 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R Z885 u22 22),Z4921,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u120 Z2890 120),Z6904,(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3868,Z7806,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u91 91),Z4991,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1959,(R Z5787 u124 124),Z1959,Z1959⟩,⟨(R u57 Z2928 57),(R Z6978 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4303 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1251 57),Z5276,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2164,Z6034,Z2164,Z2164⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7247 u64 64),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4706,Z440,Z440⟩,⟨(R u93 Z1476 93),Z5417,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2290 u112 112),(R Z6342 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3456,(R Z7451 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4844 u78 78),Z705,Z705⟩,⟨Z1749,(R Z5687 u112 112),Z1749,Z1749⟩,⟨Z2670,Z6654,Z2670,Z2670⟩,⟨Z3726,(R (R Z7684 u46 46) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4024 u78 78) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5018 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2005,(R Z5814 u124 124),Z2005,Z2005⟩,⟨(R u57 Z2949 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z301,(R Z4367 u91 91),Z301,Z301⟩,⟨Z1320,(R Z5316 u91 91),Z1320,Z1320⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨Z3254,(R Z7301 u16 16),Z3254,Z3254⟩⟩,⟨⟨Z493,(R (R Z4743 u78 78) u109 109),Z493,Z493⟩,⟨(R u93 (R u86 Z1535 86) 93),(R Z5467 u91 91),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨Z2445,Z6414,Z2445,Z2445⟩,⟨Z3563,(R Z7477 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z740,(R Z4863 u78 78),Z740,Z740⟩,⟨Z1805,Z5715,Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R Z6730 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,(R Z7717 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4104,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1134,(R Z5044 u124 124),Z1134,Z1134⟩,⟨Z2029,(R Z5842 u112 112),Z2029,Z2029⟩,⟨(R u57 Z3000 57),Z7107,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4579 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,(R Z5365 u109 109),Z1346,Z1346⟩,⟨Z2223,Z6186,Z2223,Z2223⟩,⟨Z3339,(R Z7409 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z554 4),(R Z4779 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1599,(R (R Z5488 u91 91) u112 112),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6482 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7574 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4884 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1837 4),(R Z5737 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2821 53),(R Z6828 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,(R Z7758 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4242 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1179 u85 85),(R Z5216 u91 91),(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3073 u64 64),(R Z7189 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4654 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1399 32),(R (R Z5390 u109 109) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2242,Z6250,Z2242,Z2242⟩,⟨Z3386,(R Z7434 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z4801 u78 78) u91 91),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5656 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6522 u47 47),Z2623,Z2623⟩,⟨Z3684,(R (R Z7629 u46 46) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z897 86),Z4936,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1888 53),(R Z5763 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2895 120),(R Z6934 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩,⟨Z3876,(R Z7824 u47 47),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3988 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5000,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z5794 u109 109),Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z6988 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,Z4310,Z228,Z228⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5285 u109 109) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2171,Z6054,Z2171,Z2171⟩,⟨Z3211,(R Z7261 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4723 u124 124),Z459,Z459⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5452 u91 91),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6358,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3467,(R Z7459 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z722,(R Z4850 u78 78),Z722,Z722⟩,⟨Z1761,(R Z5692 u112 112),Z1761,Z1761⟩,⟨Z2690,(R Z6674 u46 46),Z2690,Z2690⟩,⟨Z3733,Z7691,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5023,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R (R Z5818 u109 109) u112 112),Z2010,Z2010⟩,⟨(R u57 Z2953 57),(R Z7053 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z306,Z4518,Z306,Z306⟩,⟨Z1327,(R (R Z5320 u91 91) u112 112),Z1327,Z1327⟩,⟨Z2189,Z6129,Z2189,Z2189⟩,⟨(R Z3259 u125 125),(R (R Z7306 u16 16) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z515,(R (R Z4748 u78 78) u124 124),Z515,Z515⟩,⟨(R u32 Z1559 32),(R Z5472 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6430,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3574,(R (R Z7482 u16 16) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z745,(R (R Z4869 u78 78) u112 112),Z745,Z745⟩,⟨Z1815,Z5720,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R Z6749 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3782,(R Z7726 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4118,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1148,(R Z5055 u124 124),Z1148,Z1148⟩,⟨Z2041,(R (R Z5850 u112 112) u124 124),Z2041,Z2041⟩,⟨(R u57 Z3010 57),(R Z7125 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4596 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1353,Z5372,Z1353,Z1353⟩,⟨Z2228,Z6202,Z2228,Z2228⟩,⟨Z3353,(R Z7418 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4784 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1611 32),(R (R Z5493 u91 91) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6494,Z2581,Z2581⟩,⟨Z3639,Z7580,Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4891 u78 78) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1853 68),(R Z5750 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6847 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3858,(R (R Z7767 u47 47) u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4252,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),Z5249,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7193 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4668 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1406 32),(R Z5396 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2248,(R Z6298 u16 16),Z2248,Z2248⟩,⟨Z3413,(R Z7438 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z614,(R (R (R Z4805 u78 78) u91 91) u109 109),Z614,Z614⟩,⟨Z1706,(R Z5665 u112 112),Z1706,Z1706⟩,⟨Z2645,(R Z6531 u64 64),Z2645,Z2645⟩,⟨Z3691,Z7636,Z3691,Z3691⟩⟩,⟨⟨Z914,(R Z4945 u112 112),Z914,Z914⟩,⟨(R u117 Z1907 117),(R Z5768 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2905 120),(R Z6938 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨Z3880,Z7835,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R (R Z7845 u46 46) u64 64),(R u1 Z5 1)⟩,⟨Z941,(R Z4956 u91 91),Z941,Z941⟩,⟨Z1937,(R Z5776 u124 124),Z1937,Z1937⟩,⟨(R u120 (R Z2911 u118 118) 120),(R (R Z6945 u16 16) u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z4274,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 Z1218 120),Z5267,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2140,Z6006,Z2140,Z2140⟩,⟨(R Z3180 u64 64),(R Z7200 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4683 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5403,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2259,(R Z6314 u16 16),Z2259,Z2259⟩,⟨Z3422,(R (R Z7443 u16 16) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4811 u78 78) u91 91),Z657,Z657⟩,⟨Z1734,(R Z5672 u109 109),Z1734,Z1734⟩,⟨Z2659,(R Z6614 u46 46),Z2659,Z2659⟩,⟨Z3716,(R Z7651 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4009 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5009 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1976 u118 118),(R Z5800 u112 112),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2942 121),(R Z7005 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4357 u91 91) u124 124),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1302,(R Z5296 u112 112),Z1302,Z1302⟩,⟨Z2177,(R Z6086 u46 46),Z2177,Z2177⟩,⟨(R Z3237 u47 47),(R (R Z7289 u46 46) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z469,(R Z4734 u78 78),Z469,Z469⟩,⟨(R u32 Z1512 32),(R (R Z5457 u91 91) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2391,Z6382,Z2391,Z2391⟩,⟨Z3500,(R (R Z7464 u16 16) u46 46),Z3500,Z3500⟩⟩,⟨⟨Z733,(R (R Z4856 u78 78) u124 124),Z733,Z733⟩,⟨Z1782,(R Z5706 u124 124),Z1782,Z1782⟩,⟨(R u120 Z2704 120),(R Z6694 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3741,(R Z7701 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4080,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1116 86),(R (R Z5033 u109 109) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2020,(R Z5830 u109 109),Z2020,Z2020⟩,⟨(R u121 Z2978 121),(R Z7074 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z328,(R Z4561 u112 112),Z328,Z328⟩,⟨Z1335,Z5354,Z1335,Z1335⟩,⟨(R Z2212 u47 47),(R Z6154 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7352 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4772 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1570,(R Z5479 u91 91),Z1570,Z1570⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),Z6450,(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨Z3586,(R (R Z7488 u16 16) u64 64),Z3586,Z3586⟩⟩,⟨⟨Z752,(R (R (R Z4876 u78 78) u109 109) u112 112),Z752,Z752⟩,⟨(R u4 Z1825 4),(R (R Z5729 u109 109) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z6784 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3797,(R Z7737 u46 46),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4206,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,(R Z5201 u112 112),Z1163,Z1163⟩,⟨(R u120 Z2066 120),(R Z5861 u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3015 57),(R Z7149 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4616,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1365,(R Z5379 u124 124),Z1365,Z1365⟩,⟨Z2235,(R Z6222 u47 47),Z2235,Z2235⟩,⟨Z3373,(R Z7423 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4791 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5500 u91 91) u124 124),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2606,Z6513,Z2606,Z2606⟩,⟨Z3647,(R Z7587 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4901 u78 78) u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u68 Z1862 68),Z5755,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R Z6886 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3863,(R (R Z7793 u46 46) u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3981 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R (R Z4963 u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z5781,Z1954,Z1954⟩,⟨(R u57 Z2921 57),(R Z6970 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4291,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),Z6022,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3197,(R Z7237 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z430 65),(R Z4698 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5411,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2267,(R Z6330 u16 16),Z2267,Z2267⟩,⟨Z3428,(R Z7447 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4841 u78 78) u109 109),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1743,Z5679,Z1743,Z1743⟩,⟨Z2665,(R Z6638 u46 46),Z2665,Z2665⟩,⟨Z3722,(R Z7672 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4018 u78 78) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5013 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),Z5805,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2946,(R Z7027 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z281,(R Z4364 u91 91),Z281,Z281⟩,⟨Z1312,(R Z5310 u124 124),Z1312,Z1312⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,⟨Z3245,(R Z7297 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R Z488 u78 78),(R Z4740 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1525 u22 22) u29 29),(R Z5464 u91 91),(R (R Z1525 u22 22) u29 29),(R (R Z1525 u22 22) u29 29)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6402,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3540,(R (R Z7471 u16 16) u47 47),Z3540,Z3540⟩⟩,⟨⟨Z737,(R (R Z4860 u78 78) u109 109),Z737,Z737⟩,⟨Z1790,Z5711,Z1790,Z1790⟩,⟨(R u53 Z2724 53),(R (R Z6706 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3760,Z7713,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4096 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 (R Z1126 u85 85) 86) u118 118),(R (R Z5039 u112 112) u124 124),(R (R u86 (R Z1126 u85 85) 86) u118 118),(R (R u86 (R Z1126 u85 85) 86) u118 118)⟩,⟨Z2026,(R Z5837 u109 109),Z2026,Z2026⟩,⟨(R u121 Z2982 121),(R (R Z7079 u16 16) u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z333,Z4567,Z333,Z333⟩,⟨Z1339,Z5361,Z1339,Z1339⟩,⟨Z2220,(R Z6174 u16 16),Z2220,Z2220⟩,⟨Z3327,(R (R Z7394 u46 46) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4776 u78 78) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u93 Z1593 93),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6470,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3615,(R Z7530 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z756,(R (R Z4881 u78 78) u109 109),Z756,Z756⟩,⟨(R u4 Z1833 4),(R Z5733 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R Z7750 u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4222 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1176 u85 85),(R Z5213 u91 91),(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z2083,(R Z5895 u16 16),Z2083,Z2083⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7171 u47 47) u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4644 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1395 32),(R Z5387 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3382,(R (R Z7430 u16 16) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4796 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R Z5507 u91 91) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6518 u46 46),Z2610,Z2610⟩,⟨Z3675,(R Z7604 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z887 u22 22),Z4927,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1874 53),Z5760,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2892 120),(R Z6916 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3873,Z7810,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3985 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z4993,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,Z5788,Z1961,Z1961⟩,⟨(R u57 Z2929 57),(R Z6981 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4304 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5278 u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2166,Z6038,Z2166,Z2166⟩,⟨(R Z3207 u125 125),(R Z7253 u46 46),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z446,Z4708,Z446,Z446⟩,⟨(R u93 Z1479 93),(R Z5445 u91 91),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z6346 u16 16) u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3458,(R (R Z7452 u16 16) u64 64),Z3458,Z3458⟩⟩,⟨⟨Z716,(R (R Z4846 u78 78) u124 124),Z716,Z716⟩,⟨Z1752,(R Z5688 u112 112),Z1752,Z1752⟩,⟨Z2675,(R Z6658 u46 46),Z2675,Z2675⟩,⟨Z3727,(R (R Z7686 u47 47) u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5019,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,(R Z5815 u124 124),Z2007,Z2007⟩,⟨(R u57 Z2950 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z302,(R Z4368 u91 91),Z302,Z302⟩,⟨Z1322,(R Z5317 u91 91),Z1322,Z1322⟩,⟨Z2186,Z6118,Z2186,Z2186⟩,⟨Z3256,(R (R Z7303 u16 16) u46 46),Z3256,Z3256⟩⟩,⟨⟨Z500,(R (R Z4744 u78 78) u112 112),Z500,Z500⟩,⟨(R u86 Z1544 86),(R Z5468 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2446,Z6418,Z2446,Z2446⟩,⟨Z3564,(R (R Z7479 u16 16) u46 46),Z3564,Z3564⟩⟩,⟨⟨Z741,(R (R Z4865 u78 78) u124 124),Z741,Z741⟩,⟨Z1808,Z5716,Z1808,Z1808⟩,⟨(R u53 Z2731 53),(R Z6733 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,(R Z7723 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4112 u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,Z5045,Z1135,Z1135⟩,⟨Z2030,(R (R Z5844 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3001 57),(R Z7117 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4585,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,(R Z5366 u112 112),Z1347,Z1347⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨Z3341,(R Z7412 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4781 u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5489 u91 91) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1838 4),(R Z5740 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2822 53),(R Z6835 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3840,(R Z7759 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4246,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1181 u85 85),(R (R Z5219 u91 91) u124 124),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u57 Z2102 57),Z5966,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3074 u64 64),(R Z7190 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4662 u112 112) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),(R Z5391 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z3388,(R Z7435 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z603,(R (R Z4802 u78 78) u91 91),Z603,Z603⟩,⟨(R u65 Z1698 65),(R Z5660 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩,⟨Z3686,(R (R Z7631 u47 47) u64 64),Z3686,Z3686⟩⟩,⟨⟨Z899,(R Z4937 u91 91),Z899,Z899⟩,⟨(R u53 Z1891 53),(R (R Z5765 u109 109) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2902 120),(R Z6935 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨Z3877,(R (R Z7827 u46 46) u47 47),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5002,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1971 u118 118),(R Z5795 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2934 121),(R Z6989 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z243,Z4312,Z243,Z243⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5289 u109 109) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2173,Z6058,Z2173,Z2173⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7262 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z461,(R Z4724 u124 124),Z461,Z461⟩,⟨(R (R u93 (R Z1497 u85 85) 93) u125 125),(R Z5453 u91 91),(R (R u93 (R Z1497 u85 85) 93) u125 125),(R (R u93 (R Z1497 u85 85) 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6362,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3488,(R (R Z7460 u16 16) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4851 u78 78) u109 109),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1762,(R Z5695 u124 124),Z1762,Z1762⟩,⟨(R Z2691 u56 56),(R Z6678 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3735,(R Z7693 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z5024,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2012,Z2012⟩,⟨(R u57 Z2954 57),(R Z7069 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z316,Z4520,Z316,Z316⟩,⟨Z1328,(R Z5321 u91 91),Z1328,Z1328⟩,⟨Z2193,Z6130,Z2193,Z2193⟩,⟨(R Z3260 u125 125),Z7332,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z517,(R Z4749 u78 78),Z517,Z517⟩,⟨(R u32 Z1560 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6438 u47 47),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3575,(R (R (R Z7483 u16 16) u46 46) u47 47),Z3575,Z3575⟩⟩,⟨⟨Z746,(R Z4871 u78 78),Z746,Z746⟩,⟨Z1816,(R Z5722 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z6764 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,(R (R Z7727 u46 46) u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4120,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1154,Z5056,Z1154,Z1154⟩,⟨Z2045,(R (R Z5851 u112 112) u124 124),Z2045,Z2045⟩,⟨(R u57 Z3011 57),(R Z7127 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4598,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1355,Z5373,Z1355,Z1355⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨Z3355,(R (R Z7419 u16 16) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z574 68),(R Z4787 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1617 32),(R Z5494 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,Z6498,Z2582,Z2582⟩,⟨Z3641,Z7582,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R Z4893 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R Z5751 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6870 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3859,(R Z7768 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4254 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5251 u112 112),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7194 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4670 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1407 32),(R Z5397 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2253,(R Z6302 u16 16),Z2253,Z2253⟩,⟨Z3415,(R Z7439 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨Z2646,(R Z6554 u46 46),Z2646,Z2646⟩,⟨Z3707,Z7637,Z3707,Z3707⟩⟩,⟨⟨Z917,(R Z4949 u124 124),Z917,Z917⟩,⟨(R u117 Z1909 117),(R Z5769 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z6940 u16 16),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩,⟨Z3881,(R Z7838 u46 46),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R (R (R Z7850 u46 46) u47 47) u64 64),(R u1 Z12 1)⟩,⟨Z942,(R Z4957 u91 91),Z942,Z942⟩,⟨(R Z1945 u46 46),Z5777,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2914 57),(R Z6955 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4280,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5268,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2145,Z6010,Z2145,Z2145⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7201 u16 16) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5405 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2261,(R Z6318 u16 16),Z2261,Z2261⟩,⟨Z3424,(R Z7444 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z658,(R (R Z4812 u78 78) u91 91),Z658,Z658⟩,⟨Z1735,(R Z5673 u112 112),Z1735,Z1735⟩,⟨Z2660,(R Z6618 u47 47),Z2660,Z2660⟩,⟨Z3718,(R Z7656 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4011 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5010,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,(R Z5801 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2943 121),(R Z7008 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4358 u91 91) u124 124),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1305,(R Z5297 u112 112),Z1305,Z1305⟩,⟨Z2178,(R Z6090 u47 47),Z2178,Z2178⟩,⟨Z3242,(R (R Z7291 u47 47) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z476,(R Z4735 u78 78),Z476,Z476⟩,⟨(R u32 Z1513 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6386 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3501,(R (R Z7467 u16 16) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z734,(R Z4857 u78 78),Z734,Z734⟩,⟨Z1787,Z5707,Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R (R Z6697 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3756,(R Z7702 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4082,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5034 u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2021,(R Z5831 u109 109),Z2021,Z2021⟩,⟨(R u121 Z2979 121),(R Z7076 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z329,(R Z4562 u112 112),Z329,Z329⟩,⟨Z1336,(R Z5355 u109 109),Z1336,Z1336⟩,⟨(R Z2215 u47 47),Z6162,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3317,(R Z7361 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z541,(R Z4773 u78 78),Z541,Z541⟩,⟨Z1571,(R Z5480 u91 91),Z1571,Z1571⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6458,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3602,Z7490,Z3602,Z3602⟩⟩,⟨⟨Z753,(R (R Z4877 u78 78) u109 109),Z753,Z753⟩,⟨(R u4 Z1827 4),(R Z5730 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6787 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3799,(R Z7740 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4210,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1164,(R Z5205 u124 124),Z1164,Z1164⟩,⟨(R u120 Z2068 120),(R Z5866 u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3036 121),(R Z7159 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4620,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1366,Z5381,Z1366,Z1366⟩,⟨Z2236,Z6226,Z2236,Z2236⟩,⟨Z3375,(R Z7424 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4792 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5501 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2607 u118 118),Z6514,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3649,(R Z7596 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R Z4902 u78 78) u124 124),Z864,Z864⟩,⟨(R u68 Z1863 68),Z5756,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z6900 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3864,(R (R Z7795 u47 47) u64 64),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3982 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R Z4964 u91 91),Z966,Z966⟩,⟨Z1955,Z5782,Z1955,Z1955⟩,⟨(R u57 Z2922 57),Z6971,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4294,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1245 57),(R Z5274 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2161 u46 46),(R Z6026 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3200,Z7238,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5415 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2270,(R (R Z6334 u16 16) u46 46),Z2270,Z2270⟩,⟨Z3430,(R (R Z7449 u16 16) u46 46),Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4842 u78 78) u112 112),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1744,(R (R Z5680 u109 109) u112 112),Z1744,Z1744⟩,⟨Z2666,(R Z6642 u47 47),Z2666,Z2666⟩,⟨Z3724,(R Z7677 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4020 u78 78) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5014 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),(R Z5808 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2947 57),(R Z7028 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R Z4365 u91 91),Z289,Z289⟩,⟨Z1316,(R Z5311 u124 124),Z1316,Z1316⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨Z3246,(R Z7298 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R Z491 u78 78),(R Z4741 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z5465 u91 91) u109 109),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6406,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3547,(R Z7474 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z738,(R (R Z4861 u78 78) u112 112),Z738,Z738⟩,⟨Z1799,Z5712,Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z6710 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3761,(R Z7714 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4098,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R Z1127 u85 85) 86) u118 118),(R Z5040 u112 112),(R (R u86 (R Z1127 u85 85) 86) u118 118),(R (R u86 (R Z1127 u85 85) 86) u118 118)⟩,⟨Z2027,(R (R Z5840 u112 112) u124 124),Z2027,Z2027⟩,⟨(R Z2998 u124 124),(R Z7080 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z334,Z4570,Z334,Z334⟩,⟨Z1340,Z5362,Z1340,Z1340⟩,⟨Z2221,Z6178,Z2221,Z2221⟩,⟨Z3331,(R Z7398 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z546,(R (R Z4777 u78 78) u112 112),Z546,Z546⟩,⟨(R u93 Z1594 93),(R (R Z5486 u91 91) u109 109),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6474,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,(R Z7562 u46 46),Z3616,Z3616⟩⟩,⟨⟨Z757,(R (R Z4882 u78 78) u109 109),Z757,Z757⟩,⟨(R u4 Z1834 4),(R (R Z5735 u112 112) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2819 53),(R Z6802 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,(R Z7751 u47 47),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4228 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1177 u85 85),(R (R Z5214 u91 91) u109 109),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3067,(R Z7173 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z379 68),(R Z4650 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1396,Z5388,Z1396,Z1396⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨Z3384,(R (R Z7431 u16 16) u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z592 68),(R Z4797 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1666 1),(R Z5508 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6519 u46 46),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3677,(R Z7623 u46 46),Z3677,Z3677⟩⟩,⟨⟨(R Z890 u22 22),(R Z4930 u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1879 53),(R (R Z5761 u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2893 120),(R Z6917 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨Z3874,(R (R Z7812 u46 46) u47 47),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z4995 u112 112),Z970,Z970⟩,⟨Z1963,(R (R Z5789 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u121 Z2930 121),Z6982,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),(R Z5282 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2167,(R Z6042 u16 16),Z2167,Z2167⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7256 u64 64),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z447,(R Z4721 u124 124),Z447,Z447⟩,⟨(R u93 Z1485 93),(R (R Z5447 u91 91) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2292 u124 124),Z6350,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3460,(R (R Z7457 u16 16) u46 46),Z3460,Z3460⟩⟩,⟨⟨Z717,(R Z4848 u78 78),Z717,Z717⟩,⟨Z1755,(R (R Z5690 u112 112) u124 124),Z1755,Z1755⟩,⟨Z2680,(R Z6662 u47 47),Z2680,Z2680⟩,⟨Z3729,(R Z7687 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5020,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z5816,Z2008,Z2008⟩,⟨(R u57 Z2951 57),(R Z7036 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z303,Z4480,Z303,Z303⟩,⟨Z1325,(R Z5318 u91 91),Z1325,Z1325⟩,⟨Z2187,Z6122,Z2187,Z2187⟩,⟨Z3257,(R (R Z7304 u16 16) u47 47),Z3257,Z3257⟩⟩,⟨⟨Z512,(R Z4745 u78 78),Z512,Z512⟩,⟨Z1553,(R (R Z5470 u91 91) u124 124),Z1553,Z1553⟩,⟨Z2447,Z6422,Z2447,Z2447⟩,⟨Z3566,(R (R Z7480 u16 16) u47 47),Z3566,Z3566⟩⟩,⟨⟨Z743,(R Z4867 u78 78),Z743,Z743⟩,⟨Z1813,(R Z5718 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2735 53),Z6734,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R Z7724 u47 47),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4114,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1137,Z5049,Z1137,Z1137⟩,⟨Z2032,(R Z5845 u112 112),Z2032,Z2032⟩,⟨(R u57 Z3002 57),Z7118,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4587,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,(R Z5370 u124 124),Z1349,Z1349⟩,⟨Z2225,Z6194,Z2225,Z2225⟩,⟨Z3351,(R Z7413 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z560 4),(R Z4782 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1607 32),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,⟨Z3633,(R Z7577 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4887 u78 78) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),(R Z5744 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6836 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3841,(R Z7762 u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4248,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5220 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5970 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3075 u64 64),(R Z7191 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4663 u112 112) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1404,(R (R Z5394 u109 109) u124 124),Z1404,Z1404⟩,⟨Z2245,(R Z6278 u46 46),Z2245,Z2245⟩,⟨Z3390,(R Z7436 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z606,(R (R Z4803 u78 78) u91 91),Z606,Z606⟩,⟨(R u65 Z1700 65),Z5663,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6529 u64 64),Z2635,Z2635⟩,⟨Z3689,Z7633,Z3689,Z3689⟩⟩,⟨⟨(R u86 Z901 86),Z4941,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1900 117),(R Z5766 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2903 120),(R Z6936 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3878,(R (R Z7829 u46 46) u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5003,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1973 u118 118),(R Z5796 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2936 121),(R Z6991 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4322 u91 91),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1288,(R Z5291 u109 109),Z1288,Z1288⟩,⟨Z2174,Z6066,Z2174,Z2174⟩,⟨(R Z3233 u64 64),(R Z7264 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4726 u124 124),Z462,Z462⟩,⟨(R (R u93 (R Z1498 u85 85) 93) u125 125),(R Z5454 u91 91),(R (R u93 (R Z1498 u85 85) 93) u125 125),(R (R u93 (R Z1498 u85 85) 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6366,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3489,(R Z7461 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4852 u78 78) u112 112),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1763,(R Z5699 u124 124),Z1763,Z1763⟩,⟨(R u120 Z2693 120),Z6682,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3737,(R Z7694 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4060,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5026 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R (R Z5821 u109 109) u112 112),Z2013,Z2013⟩,⟨(R u57 Z2955 57),(R Z7070 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z317,Z4530,Z317,Z317⟩,⟨Z1329,(R (R Z5324 u91 91) u124 124),Z1329,Z1329⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨(R Z3261 u125 125),(R Z7342 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z523,(R Z4750 u78 78),Z523,Z523⟩,⟨(R u32 Z1561 32),(R (R Z5474 u91 91) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6442,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3577,(R (R Z7484 u16 16) u46 46),Z3577,Z3577⟩⟩,⟨⟨Z747,(R (R Z4873 u78 78) u124 124),Z747,Z747⟩,⟨Z1817,Z5723,Z1817,Z1817⟩,⟨(R u117 Z2747 117),(R Z6781 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3787,(R Z7728 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4190,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1160,(R Z5193 u91 91),Z1160,Z1160⟩,⟨(R Z2053 u56 56),(R Z5852 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3012 57),(R Z7133 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4602,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,(R Z5374 u109 109),Z1358,Z1358⟩,⟨Z2232,Z6210,Z2232,Z2232⟩,⟨Z3357,(R (R Z7420 u16 16) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),(R Z4788 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R Z1627 u16 16) 32),(R (R Z5496 u91 91) u124 124),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2585,Z6502,Z2585,Z2585⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4895 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z5752,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z6875 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3860,(R Z7779 u47 47),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4256 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1211 86),(R Z5255 u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7197 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4672 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),(R (R Z5400 u112 112) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2254,(R Z6305 u16 16),Z2254,Z2254⟩,⟨Z3417,(R (R Z7440 u16 16) u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4807 u78 78) u91 91),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1720,Z5667,Z1720,Z1720⟩,⟨Z2648,(R Z6598 u64 64),Z2648,Z2648⟩,⟨Z3708,(R Z7639 u46 46),Z3708,Z3708⟩⟩,⟨⟨Z935,Z4950,Z935,Z935⟩,⟨(R u117 Z1913 117),(R (R Z5771 u112 112) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R Z2907 u118 118) 120),(R (R Z6942 u16 16) u46 46),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩,⟨Z3882,(R (R Z7839 u46 46) u64 64),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3963 u124 124),(R (R Z7851 u46 46) u64 64),(R u1 Z13 1)⟩,⟨Z947,(R (R Z4959 u91 91) u112 112),Z947,Z947⟩,⟨(R Z1949 u46 46),Z5778,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6958 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4282 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z5269 u109 109),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨Z2151,(R Z6014 u46 46),Z2151,Z2151⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7223 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4690,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5407,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2264,(R Z6322 u16 16),Z2264,Z2264⟩,⟨Z3425,(R Z7445 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z660,(R Z4839 u78 78),Z660,Z660⟩,⟨Z1736,(R Z5677 u124 124),Z1736,Z1736⟩,⟨Z2661,(R Z6626 u64 64),Z2661,Z2661⟩,⟨Z3719,(R Z7659 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4012 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5011,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z5802,Z1984,Z1984⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4359 u91 91) u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1310,(R Z5300 u124 124),Z1310,Z1310⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨Z3243,(R Z7295 u16 16),Z3243,Z3243⟩⟩,⟨⟨Z482,(R (R Z4736 u78 78) u91 91),Z482,Z482⟩,⟨(R u32 Z1516 32),(R Z5462 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6394,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3503,(R Z7468 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z735,(R Z4858 u78 78),Z735,Z735⟩,⟨Z1788,(R Z5709 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2721 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3758,(R Z7704 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4088,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),(R Z5036 u112 112),(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨Z2023,(R (R Z5835 u109 109) u124 124),Z2023,Z2023⟩,⟨(R u121 Z2980 121),(R Z7077 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z330,(R Z4563 u112 112),Z330,Z330⟩,⟨Z1337,(R Z5356 u112 112),Z1337,Z1337⟩,⟨Z2216,(R Z6166 u64 64),Z2216,Z2216⟩,⟨Z3319,(R Z7384 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R Z543 u91 91),(R Z4774 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1572,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1572,Z1572⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z6462,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3613,(R Z7511 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z754,(R (R Z4878 u78 78) u109 109),Z754,Z754⟩,⟨(R u4 Z1828 4),(R Z5731 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R (R Z6789 u16 16) u46 46),Z2806,Z2806⟩,⟨Z3806,(R Z7744 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4214,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,Z5207,Z1165,Z1165⟩,⟨(R u120 Z2072 120),Z5868,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3037 121),(R (R Z7167 u46 46) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4624 u109 109) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,(R Z5382 u109 109),Z1367,Z1367⟩,⟨Z2237,(R Z6230 u64 64),Z2237,Z2237⟩,⟨Z3376,(R Z7425 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z587 68),(R Z4793 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5502 u91 91),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2608 u118 118),Z6515,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,(R Z7601 u46 46),Z3651,Z3651⟩⟩,⟨⟨Z879,(R Z4903 u78 78),Z879,Z879⟩,⟨(R u68 Z1864 68),(R Z5758 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R Z6902 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3866,Z7803,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3983 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),(R Z4965 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,(R Z5786 u124 124),Z1957,Z1957⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4302 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1250 57),Z5275,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2163,Z6030,Z2163,Z2163⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7244 u46 46),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨(R u93 Z1474 93),(R Z5416 u124 124),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z6338 u16 16) u47 47),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3446,(R (R Z7450 u16 16) u47 47),Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4843 u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1746,(R (R Z5684 u109 109) u124 124),Z1746,Z1746⟩,⟨Z2668,Z6646,Z2668,Z2668⟩,⟨Z3725,(R Z7681 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4022 u78 78) u112 112),Z35,Z35⟩,⟨(R u68 Z1004 68),Z5015,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2004,Z5809,Z2004,Z2004⟩,⟨(R u57 Z2948 57),(R Z7030 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z291,(R Z4366 u91 91),Z291,Z291⟩,⟨Z1317,Z5312,Z1317,Z1317⟩,⟨Z2184,(R Z6110 u16 16),Z2184,Z2184⟩,⟨Z3247,(R Z7300 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R Z492 u78 78),(R Z4742 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z5466 u91 91) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2444,Z6410,Z2444,Z2444⟩,⟨Z3550,(R (R Z7475 u16 16) u46 46),Z3550,Z3550⟩⟩,⟨⟨Z739,(R Z4862 u78 78),Z739,Z739⟩,⟨Z1802,(R Z5714 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z6716 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3762,(R Z7715 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4100,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z5041 u112 112),Z1129,Z1129⟩,⟨Z2028,(R Z5841 u112 112),Z2028,Z2028⟩,⟨Z2999,(R (R Z7081 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z335 4),(R Z4578 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1344,Z5364,Z1344,Z1344⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨Z3337,(R Z7400 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z548 4),(R Z4778 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u93 Z1595 93),(R (R Z5487 u91 91) u109 109),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,Z7567,Z3618,Z3618⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4883 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1836 4),(R Z5736 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2820 53),Z6807,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,(R Z7753 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4230,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1178 u85 85),(R (R Z5215 u91 91) u112 112),(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3072,(R Z7188 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z387,(R Z4652 u112 112),Z387,Z387⟩,⟨Z1398,Z5389,Z1398,Z1398⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨Z3385,(R (R Z7433 u16 16) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z595,(R Z4798 u78 78),Z595,Z595⟩,⟨(R u65 Z1689 65),Z5654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6521 u47 47),Z2613,Z2613⟩,⟨Z3683,(R Z7624 u47 47),Z3683,Z3683⟩⟩,⟨⟨(R u86 Z895 86),(R Z4934 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1885 53),(R Z5762 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2894 120),(R Z6932 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3875,(R Z7823 u46 46),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3987 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4999 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,(R (R Z5793 u109 109) u124 124),Z1965,Z1965⟩,⟨(R u121 Z2932 121),Z6983,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z225 u85 85),Z4308,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u121 Z1271 121),Z5284,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2169,Z6050,Z2169,Z2169⟩,⟨(R (R Z3209 u118 118) u125 125),Z7260,(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R Z4722 u124 124),Z452,Z452⟩,⟨(R (R u93 (R Z1495 u85 85) 93) u125 125),(R (R Z5451 u91 91) u124 124),(R (R u93 (R Z1495 u85 85) 93) u125 125),(R (R u93 (R Z1495 u85 85) 93) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6354,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3465,(R (R Z7458 u16 16) u47 47),Z3465,Z3465⟩⟩,⟨⟨Z719,(R Z4849 u78 78),Z719,Z719⟩,⟨Z1760,(R Z5691 u112 112),Z1760,Z1760⟩,⟨Z2681,Z6666,Z2681,Z2681⟩,⟨Z3732,Z7688,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4040 u78 78) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5022 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,(R (R Z5817 u109 109) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2952 57),(R Z7038 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z304,(R Z4502 u124 124),Z304,Z304⟩,⟨Z1326,(R (R Z5319 u91 91) u109 109),Z1326,Z1326⟩,⟨Z2188,Z6126,Z2188,Z2188⟩,⟨(R Z3258 u125 125),(R Z7305 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z514,(R Z4746 u78 78),Z514,Z514⟩,⟨(R u32 Z1558 32),(R Z5471 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6426,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3570,(R Z7481 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z744,(R (R Z4868 u78 78) u109 109),Z744,Z744⟩,⟨Z1814,Z5719,Z1814,Z1814⟩,⟨(R u53 Z2736 53),Z6740,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,Z7725,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4116,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1146,(R Z5054 u124 124),Z1146,Z1146⟩,⟨Z2039,(R Z5846 u112 112),Z2039,Z2039⟩,⟨(R u57 Z3003 57),(R Z7124 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4590 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1352,Z5371,Z1352,Z1352⟩,⟨Z2226,Z6198,Z2226,Z2226⟩,⟨Z3352,(R Z7417 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z561 4),(R Z4783 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1608 32),(R (R Z5492 u91 91) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,Z6493,Z2576,Z2576⟩,⟨Z3635,Z7578,Z3635,Z3635⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4888 u78 78) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1851 68),Z5746,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6838 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3854,(R (R Z7765 u46 46) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4250,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1187 32),(R Z5221 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3078 u64 64),(R Z7192 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4664 u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1405 32),(R Z5395 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2247,(R Z6294 u16 16),Z2247,Z2247⟩,⟨Z3412,(R Z7437 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z612,(R (R Z4804 u78 78) u91 91),Z612,Z612⟩,⟨(R u65 Z1703 65),(R Z5664 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,(R Z6530 u64 64),Z2639,Z2639⟩,⟨Z3690,Z7635,Z3690,Z3690⟩⟩,⟨⟨(R u86 Z908 86),Z4943,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1903 117),(R Z5767 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2904 120),(R Z6937 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨Z3879,(R (R Z7831 u47 47) u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4004 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5004 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1974 u118 118),(R Z5797 u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2937 121),(R Z6998 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z250,(R Z4330 u91 91),Z250,Z250⟩,⟨Z1299,(R Z5293 u112 112),Z1299,Z1299⟩,⟨Z2175,Z6074,Z2175,Z2175⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7283 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z464,Z4730,Z464,Z464⟩,⟨(R (R u93 (R Z1499 u85 85) 93) u125 125),(R Z5455 u91 91),(R (R u93 (R Z1499 u85 85) 93) u125 125),(R (R u93 (R Z1499 u85 85) 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6374,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3495,(R Z7462 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4853 u78 78),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1764,Z5700,Z1764,Z1764⟩,⟨(R u120 Z2698 120),(R Z6686 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3738,(R Z7696 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4064 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1113 86),Z5027,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2014,(R (R Z5822 u109 109) u112 112),Z2014,Z2014⟩,⟨(R u57 Z2956 57),(R Z7071 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z322,(R Z4542 u124 124),Z322,Z322⟩,⟨Z1330,(R Z5325 u91 91),Z1330,Z1330⟩,⟨Z2199,Z6142,Z2199,Z2199⟩,⟨(R Z3263 u125 125),Z7348,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z526,(R Z4768 u78 78),Z526,Z526⟩,⟨(R u32 Z1562 32),(R Z5476 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2452 u112 112),(R Z6446 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3579,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3579,Z3579⟩⟩,⟨⟨Z750,(R Z4874 u78 78),Z750,Z750⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R (R (R u117 (R Z2752 u85 85) 117) u118 118) u125 125),(R Z6782 u16 16),(R (R (R u117 (R Z2752 u85 85) 117) u118 118) u125 125),(R (R (R u117 (R Z2752 u85 85) 117) u118 118) u125 125)⟩,⟨Z3789,(R (R Z7729 u46 46) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4194 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1161,Z5198,Z1161,Z1161⟩,⟨(R u120 Z2059 120),Z5856,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3013 57),(R Z7134 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4604,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R Z5375 u112 112),Z1363,Z1363⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨Z3359,(R Z7421 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z580 68),(R Z4789 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5497 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2601,Z6506,Z2601,Z2601⟩,⟨Z3644,(R Z7584 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R Z4896 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R Z5753 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3861,(R Z7787 u46 46),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4266,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5258,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R Z2131 u109 109),Z5994,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3158,(R (R Z7198 u16 16) u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z418 65),Z4674,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1413 32),(R Z5401 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2255,(R Z6306 u16 16),Z2255,Z2255⟩,⟨Z3418,(R (R Z7441 u16 16) u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u93 Z639 93),(R (R Z4808 u78 78) u91 91),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨Z1726,(R Z5669 u124 124),Z1726,Z1726⟩,⟨Z2649,Z6602,Z2649,Z2649⟩,⟨Z3710,Z7641,Z3710,Z3710⟩⟩,⟨⟨Z938,Z4951,Z938,Z938⟩,⟨(R Z1919 u109 109),(R Z5772 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R Z2908 u118 118) 120),(R (R Z6943 u16 16) u47 47),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩,⟨Z3883,(R (R Z7843 u46 46) u47 47),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34559 ok34559)
