import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 6936723457217891975200) (lf 90117)) (node (lf 720663361889681550) (lf 963886874261880860) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576148527) (lf 1035940071327170636) (lf 34638576148527) (lf 34638576148527)) (node (lf 7584145449) (lf 5460875833932270125068) (lf 7584145449) (lf 7584145449))) (node (node (lf 1384601) (lf 95666437472284) (lf 6936804530807277813808) (lf 1384601)) (node (lf 11342766245) (lf 8486285994806401679404) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 9372026973210245202010) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 7674737324360576057356) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 112161863598126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080978823225868432) (lf 124809334865934) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783959) (lf 936826793187852302) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 16107044871) (lf 14563877015) (lf 14563877015)) (node (lf 31339772796951) (lf 12482723894) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691760790363645214744) (lf 1022418281489170468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335429) (lf 3342681) (lf 7231970441589584003104) (lf 1335429)) (node (lf 11208532131) (lf 139646433263644) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 983118) (lf 1548465) (lf 1548465)) (node (lf 909355) (lf 7231790286609372577804) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 837756401169678366) (lf 7674737344151785357360) (lf 13624369291)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 17046683768) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 95665565499438) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 1022435872601735188) (lf 14698569875) (lf 14698569875)) (node (lf 1711436586065756220) (lf 693635710636474388) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 102815008776331) (lf 1080990363332509798) (lf 102815008776331) (lf 102815008776331)) (node (lf 94300641405253634983526424) (lf 16107044918) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510733439179) (lf 124809335062566) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326245) (lf 792716001950433302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3539307) (lf 6789194542823244169252) (lf 1220741)) (node (lf 99517413499043) (lf 810734797969588254) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 14228062292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056395) (lf 7305631306099873546252) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 1080958476085460999) (lf 972880879511126076) (lf 1171471)) (node (lf 103915460059277) (lf 139649520484396) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1022399588180606988) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 6125039686479826386958) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 13691297868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771093) (lf 124809334931478) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072817) (lf 990882087907393556) (lf 2072817) (lf 2072817))) (node (node (lf 18143888187405) (lf 94561624227868) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 12482887738) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297895628) (lf 1022435875017654328) (lf 138553297895628) (lf 138553297895628)) (node (lf 3424565) (lf 720660606935629850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3441021) (lf 990906278237306916) (lf 598033)) (node (lf 783718705347707014) (lf 9371927861033094037534) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 131955757547606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 792710504392294412) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 95666438078510) (lf 990900782826569796) (lf 1187857)) (node (lf 34637904994343) (lf 954858784151748654) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465167) (lf 124809334849548) (lf 5436465167) (lf 5436465167)) (node (lf 16980549845) (lf 990883187016384526) (lf 16980549845) (lf 16980549845))) (node (node (lf 963857191877664902) (lf 981902375571374166) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995749) (lf 131953475846196) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 846758097967349780) (lf 3260685) (lf 3260685))) (node (node (lf 2214846479) (lf 1035926877187244060) (lf 2214846479) (lf 2214846479)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 124809065988158) (lf 6778560549) (lf 6778560549)) (node (lf 3195197) (lf 990895282449776666) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 90119) (lf 3457357) (lf 6789194540624220913696) (lf 90119)) (node (lf 87971601760398) (lf 1035945568885194780) (lf 87971601760398) (lf 87971601760398)) (node (lf 69823216705583) (lf 1135023662652096590) (lf 69823216705583) (lf 69823216705583)) (node (lf 7584129097) (lf 6493893502061884063756) (lf 7584129097) (lf 7584129097))) (node (node (lf 1138699) (lf 102263507337244) (lf 990893084902883376) (lf 1138699)) (node (lf 12416524453) (lf 7527082324569524437036) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 16107044964) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 990910674673270796) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 954858785225736238) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 7674728318260832927758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 16912523388) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 13690830902) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601361141784) (lf 1022425978070679588) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3490077) (lf 7674566193072293806102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3473755) (lf 882793492458749984) (lf 1204363)) (node (lf 12013854883) (lf 131949449314332) (lf 12013854883) (lf 12013854883)) (node (lf 1515681) (lf 126451891093582) (lf 1515681) (lf 1515681)) (node (lf 109412288176133264657432618) (lf 6936651388628737638412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 1134993976576671774) (lf 7674692312553558081592) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 1144040757645852772) (lf 14698504331) (lf 14698504331)) (node (lf 111830139851395718072385586) (lf 6789077437138304417806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 102263507501114) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 9371981913024715604014) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 1022401787874983958) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549821) (lf 6493974571253223391252) (lf 16980549821) (lf 16980549821))) (node (node (lf 120409073868939) (lf 1144046255673950320) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 126450683117622) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 124806381420592) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260711) (lf 7231952421693516349462) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3391859) (lf 990888686051000356) (lf 122887)) (node (lf 810740302977712260) (lf 963857187447685150) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112713432342723) (lf 1080980466318475348) (lf 112713432342723) (lf 112713432342723)) (node (lf 7584194661) (lf 6936714439023520940044) (lf 7584194661) (lf 7584194661))) (node (node (lf 81604190059559036492267526) (lf 95661135872005) (lf 7674737350748855124028) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 1035922480349102124) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 720654009865863182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832447049751) (lf 117656804573262) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 1035926877187457076) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1022408385213284378) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 990883187419037716) (lf 3416479) (lf 3416479))) (node (node (lf 10478020867438799962132) (lf 1080958476085461020) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126003273486450842) (lf 8855392020763685584954) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523571279) (lf 1022424880169648188) (lf 8523571279) (lf 8523571279)) (node (lf 3178809) (lf 6494001596149522546714) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 7969786164642314584102) (lf 79791760605869320014184452)) (node (lf 1035923583015338118) (lf 10604183582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 1035945568885309526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211047) (lf 6936804511016068513804) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 5435957263) (lf 5435957263)) (node (lf 61027123601455) (lf 1035923578652377134) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 1022401787338113038) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 7305703364793423233038) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 1035926877187637300) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022420480244023328) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 990895282047123476) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 102258474139676) (lf 2080595991) (lf 2080595991)) (node (lf 11658900734476825231388) (lf 9298239979323086733370) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309887) (lf 990900780007997466) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 7969786161343779700768) (lf 155659)) (node (lf 10625473221738958618640) (lf 15435874332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672799) (lf 1035945568885194830) (lf 69823216672799) (lf 69823216672799)) (node (lf 8121098313) (lf 7969633027961332547596) (lf 8121098313) (lf 8121098313))) (node (node (lf 9597722763) (lf 126452897726492) (lf 7674692308155511570480) (lf 9597722763)) (node (lf 3154485291) (lf 8855247897879028072492) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 131956831289446) (lf 14564335817) (lf 14564335817)) (node (lf 16175177937) (lf 6124985643284297842702) (lf 16175177937) (lf 16175177937))) (node (node (lf 3422724115) (lf 442373) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 9371927869829187059758) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 1130500273425743892) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 5903633724897170210836) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 14227767350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 1022413883576811558) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244321) (lf 6936714444521079078934) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7305793446681575456800) (lf 1597587)) (node (lf 29140078338083) (lf 94568603549726) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 8486466160781729382484) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 6936669403027247153164) (lf 1941707) (lf 1941707))) (node (node (lf 95117487743115) (lf 837764097616855084) (lf 972878680487870520) (lf 95117487743115)) (node (lf 33538393350157) (lf 8855392013067104190508) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 9372026979807314968678) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 7969669057857863204878) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 12483338298) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 1144009971320422446) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237843) (lf 1022413882503069718) (lf 121510599237843) (lf 121510599237843)) (node (lf 9335178535360133824700) (lf 7674566191972782178324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981886983952621706) (lf 139647037456504) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 33539064487963) (lf 126451891093558) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733455565) (lf 1022435874480783408) (lf 121510733455565) (lf 121510733455565)) (node (lf 3457325) (lf 7674692293861860409366) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3408249) (lf 7674674287159932289060) (lf 1171591)) (node (lf 56628540203047) (lf 963857187447881758) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1035944470581657684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501029) (lf 7969732107153134878732) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723245044522893318) (lf 95666437734446) (lf 990906279847919676) (lf 81605370723245044522893318)) (node (lf 8707709976289488486564) (lf 1144008871808794668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 1022418279878557708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121131093) (lf 990879888481452046) (lf 8121131093) (lf 8121131093))) (node (node (lf 84023517546408279848181766) (lf 8926298190) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538930286613) (lf 116560312827956) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 124804905025562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761))) (node (node (lf 18144022454295) (lf 11677319196) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548349) (lf 119859250413626) (lf 1548349) (lf 1548349)) (node (lf 5839118367) (lf 1022435875286089788) (lf 5839118367) (lf 5839118367)) (node (lf 3309881) (lf 792718200973688858) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3473791) (lf 7674674288259443916838) (lf 1646727)) (node (lf 3825541159) (lf 86869472477214) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1035945570093285462) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7231970430594467725324) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 98964972617780) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 837765193437495342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226405969936) (lf 1022413881966198798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147447) (lf 6936804512115580141582) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 1089636) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8855473082258443518004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1022425977802244128) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227925) (lf 990906277163565076) (lf 3227925) (lf 3227925))) (node (node (lf 34636696838159) (lf 1080966172666970140) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665325) (lf 117661435084876) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 1022431477910601798) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 7674674284960909033504) (lf 548899)) (node (lf 10805829785) (lf 17046683676) (lf 10805829785) (lf 10805829785)) (node (lf 12685090993) (lf 1144034160575987790) (lf 12685090993) (lf 12685090993)) (node (lf 893027) (lf 6051198665889813790732) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 774706006386376734) (lf 972874282441359408) (lf 10403045515)) (node (lf 11611234467) (lf 11543167020) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 16107110512) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 666610814337318926) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 8926298166) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 11677925422) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 124804502372372) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 7674521155976508391444) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707979) (lf 131950321729636) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772813353) (lf 14630469686) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311240331416) (lf 1022424878693253158) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3457383) (lf 7969930276531855818784) (lf 172037)) (node (lf 88255274378863047984037892) (lf 7822203200455068467230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 9298140914424935563348) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 6125039685380314759180) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 981879285692973100) (lf 990910677626060856) (lf 918813498284261508)) (node (lf 90673421238057828838834188) (lf 126455380754476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 124805710831654) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023635) (lf 6493947546356924235790) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 1080966174076698682) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 1144013269854765108) (lf 3959857203) (lf 3959857203)) (node (lf 134705007239381) (lf 1022424877619511318) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204511772910) (lf 6936714443421567451156) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 33537319477275) (lf 10603446300) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 139646433427510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703500) (lf 124806918291512) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3211569) (lf 936831191234363414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 139271) (lf 3219847) (lf 7969840206738331500580) (lf 139271)) (node (lf 88859811120685952419553286) (lf 9298113863140357341214) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 981902374564741206) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 747674508118507532) (lf 8389500973) (lf 8389500973))) (node (node (lf 711647915559436422) (lf 11677319175) (lf 936857579513495614) (lf 711647915559436422)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1022424876948422668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 6936723447322287325198) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 14228168788) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 119858847760436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401671) (lf 1022435873004388378) (lf 5973401671) (lf 5973401671)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449))) (node (node (lf 18144022421519) (lf 98959670804508) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 12483067962) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 124807723647038) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 828746997992718362) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 9060515845) (lf 936839987327385638) (lf 1646725)) (node (lf 335909) (lf 1144001175227400222) (lf 335909) (lf 335909)) (node (lf 598087) (lf 14630715482) (lf 598087) (lf 598087)) (node (lf 8523735087) (lf 990895281510252556) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 12080685108) (lf 10805715087) (lf 10805715087)) (node (lf 96218744414351) (lf 8486340039101441851438) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 1022424877082640398) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 7674692289463813898254) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 15435874311) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 124809335013408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162391) (lf 693636810148102166) (lf 3162391) (lf 3162391))) (node (node (lf 88521357615255) (lf 112156897542172) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 131955086458956) (lf 16980091061) (lf 16980091061)) (node (lf 6913040457) (lf 124809335406672) (lf 6913040457) (lf 6913040457)) (node (lf 3342661) (lf 7674584212968361459744) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 747685503234785312) (lf 155653)) (node (lf 720663361889681550) (lf 14227767324) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576148511) (lf 8855473095452583051340) (lf 34638576148511) (lf 34638576148511)) (node (lf 8121016393) (lf 5903597691702104670220) (lf 8121016393) (lf 8121016393))) (node (node (lf 1646745) (lf 98964972404764) (lf 828759092620623920) (lf 1646745)) (node (lf 11879653543) (lf 783720901215895596) (lf 11879653543) (lf 11879653543)) (node (lf 663625) (lf 1144034160576233562) (lf 663625) (lf 663625)) (node (lf 16040911023) (lf 7969885229540465754124) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1080962875541815348) (lf 14026940557) (lf 14026940557)) (node (lf 1071953480082866318) (lf 954858784151945262) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728595) (lf 138003474399246) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 972855590743687182) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 16107233392) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 102262634922038) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900403601495457816) (lf 1022420480512458788) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3326231) (lf 6789122477532624715798) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3359067) (lf 7674692299359418548256) (lf 1138823)) (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 16912449614) (lf 1548449) (lf 1548449)) (node (lf 811083) (lf 7674512144379207122956) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 10604290078) (lf 990900781484392496) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8855274919476792344620) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 139654889193596) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 139646903238710) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 1144009971320258606) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 120956211978260) (lf 1744981) (lf 1744981)) (node (lf 1711436586065690684) (lf 7231817312605183361044) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 120407194820747) (lf 126451891093509) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289750265880) (lf 983094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733439131) (lf 1022418282294476848) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162407) (lf 7674638250666331865110) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3285391) (lf 6936768495413189017636) (lf 1351813)) (node (lf 99517413531813) (lf 98966650126366) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 138552693194836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056363) (lf 7674566187574735667212) (lf 2056363) (lf 2056363))) (node (node (lf 43432789811215) (lf 94566926450732) (lf 120958896029756) (lf 43432789811215)) (node (lf 103915728511141) (lf 1080958476085919788) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1130485979237498892) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 112159112331340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 134705007206597) (lf 138003474464790) (lf 134705007206597) (lf 134705007206597)) (node (lf 17047716080) (lf 6494001592850987663380) (lf 17047716080) (lf 17047716080))) (node (node (lf 33537319477269) (lf 837764092583575580) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 1135009369000886330) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107619407) (lf 124809335210040) (lf 6107619407) (lf 6107619407)) (node (lf 3473717) (lf 990879889286758426) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335897) (lf 3473789) (lf 6789194543922755797030) (lf 335897)) (node (lf 8486285992611741450374) (lf 10604019742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 14362280022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484269) (lf 7674638245168773726220) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 1135002772535476270) (lf 7969930296323065118788) (lf 1140973581)) (node (lf 26941189316623) (lf 981880382318624814) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214727) (lf 138003474382860) (lf 5302214727) (lf 5302214727)) (node (lf 16980549813) (lf 6789194530728616263694) (lf 16980549813) (lf 16980549813))) (node (node (lf 963857191810515078) (lf 14362386518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996995733) (lf 12080578612) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 7231970434992514236436) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 98964099989532) (lf 4228128799) (lf 4228128799)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 14764761150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244349) (lf 972862187813453850) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 6936768493214165762080) (lf 155655)) (node (lf 87421510402190) (lf 117655797940252) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823216705567) (lf 981902372551442510) (lf 69823216705567) (lf 69823216705567)) (node (lf 7584129065) (lf 6789041407241773760524) (lf 7584129065) (lf 7584129065))) (node (node (lf 1006739467) (lf 117656804573212) (lf 846773491130138672) (lf 1006739467)) (node (lf 12416589993) (lf 7822230229749414133804) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 983140) (lf 14564270279) (lf 14564270279)) (node (lf 7583965233) (lf 5534689832924518449166) (lf 7583965233) (lf 7583965233))) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 1022407285298987028) (lf 5839151171) (lf 5839151171)) (node (lf 1024123) (lf 990899679691046926) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 16912449543) (lf 14563942553) (lf 14563942553)) (node (lf 34638307680295) (lf 116553870327862) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441764553) (lf 1022431475628900388) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522845) (lf 7969714098252183502870) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3490139) (lf 936836688792502304) (lf 1335435)) (node (lf 12013887651) (lf 1135039055815114780) (lf 12013887651) (lf 12013887651)) (node (lf 1450145) (lf 139646433427534) (lf 1450145) (lf 1450145)) (node (lf 1958125) (lf 675616914080448524) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 783720902088310828) (lf 990895284463042616) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 11543363628) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1144046255204073572) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 6936651389728249266190) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 954865384510095418) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1080959576134516782) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 1022405086409916438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980484317) (lf 6789122476433113088020) (lf 16980484317) (lf 16980484317))) (node (node (lf 837756402512576650) (lf 138547391594616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101716906541208) (lf 131948912345142) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820175514) (lf 1022424879364341808) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3309863) (lf 7674674279463350894614) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3424627) (lf 6936804524210208047140) (lf 188423)) (node (lf 810742502000967812) (lf 10603642910) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289283) (lf 116556286427220) (lf 117111747289283) (lf 117111747289283)) (node (lf 8389533805) (lf 738667308863750156) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370651179753903570950) (lf 95666437537838) (lf 7969885255928744820796) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1022408384273760268) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 7305631307199385174030) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 1089614) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 837768498751226002) (lf 1080962874132250676) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8117540287063797563540) (lf 1022413882771505178) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))) (node (node (lf 10478020867438799962124) (lf 94566053412892) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126003273486385306) (lf 9298113878533520130106) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6107553823) (lf 1022425979681292348) (lf 6107553823) (lf 6107553823)) (node (lf 3211577) (lf 747682204699901978) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3383707) (lf 990888686185218086) (lf 1187975)) (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 1080981565830103126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523751535) (lf 7231952416195958210572) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 98964972421172) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 1080959575597170734) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 1022405085873045518) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 7674638246268285353998) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 119855693725786) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 1080962874132430900) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130506871300915232) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 882786895388983316) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870927) (lf 442396) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 131407143297191) (lf 1022431477776384068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 990906277566218266) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 990888685782564896) (lf 286731)) (node (lf 1297054836638056472) (lf 16107044892) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 69823216607263) (lf 1080981565829988430) (lf 69823216607263) (lf 69823216607263)) (node (lf 8121098281) (lf 990869992742436876) (lf 8121098281) (lf 8121098281))) (node (node (lf 10403029131) (lf 131950321729564) (lf 7969840213335401267248) (lf 10403029131)) (node (lf 3959791659) (lf 9297969755648862617644) (lf 3959791659) (lf 3959791659)) (node (lf 972891882211819716) (lf 15436021862) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175177905) (lf 6493920524759159963662) (lf 16175177905) (lf 16175177905))) (node (node (lf 5570207763) (lf 1089590) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 11677761582) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 1022418280415428628) (lf 14698586323) (lf 14698586323)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 32437673631771) (lf 17046757502) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104703966975552176150) (lf 116554944118838) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374647448) (lf 1022418281623388198) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277089) (lf 738672806421889046) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7674737335355692335136) (lf 1597603)) (node (lf 55528357404707) (lf 9371720695450234617886) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 8855401042256591503444) (lf 5033730115) (lf 5033730115)) (node (lf 1941675) (lf 693631312589963276) (lf 1941675) (lf 1941675))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 120958627594296) (lf 112711552835723)) (node (lf 33538124849165) (lf 117659287601196) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 1144040757646000230) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007219) (lf 990874390923231246) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 12482723847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530437) (lf 1022418280549646358) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 7969714097152671875092) (lf 2089087) (lf 2089087))) (node (node (lf 981886983751221386) (lf 1144052852877934716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115755) (lf 1144040757645852726) (lf 34638576115755) (lf 34638576115755)) (node (lf 139103053766869) (lf 124809335144496) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359023) (lf 7969840199041750106134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3424633) (lf 990893084097576996) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 10603839518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954873085387358340) (lf 1080980466855444564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693645) (lf 990882087370522636) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 954858787440328750) (lf 990910677894496316) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 1022420478901846028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121131061) (lf 6493992582353198022670) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546408279781031942) (lf 8926462030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638464533) (lf 954862083760619572) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1022424877887946778) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 990888684977258516) (lf 3211529) (lf 3211529))) (node (node (lf 18144022454287) (lf 1080959575597105180) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 8855419042361449857082) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523538463) (lf 120958896332860) (lf 8523538463) (lf 8523538463)) (node (lf 3326265) (lf 7674638252865355120666) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187973) (lf 3506559) (lf 846767993571999782) (lf 1187973)) (node (lf 335911) (lf 1134993975838277662) (lf 335911) (lf 335911)) (node (lf 4899528773) (lf 14630551642) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 7305757406889440149516) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 98965106835508) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510351) (lf 7822257252446690033710) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1022418280012775438) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800679) (lf 828740400922951694) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 819207) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 1035926878395613236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 1022431475360464928) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277077) (lf 990910675210141716) (lf 3277077) (lf 3277077))) (node (node (lf 2080563215) (lf 1135009369000722460) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021045) (lf 9371927886321861476428) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108012517094375590) (lf 1022435875957178438) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227973) (lf 6789140497428692369440) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 7969822190140798730272) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 126450683117596) (lf 10805829777) (lf 10805829777)) (node (lf 12685090977) (lf 819278) (lf 12685090977) (lf 12685090977)) (node (lf 893003) (lf 6493920523659648335884) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 783713205641134110) (lf 120958090723376) (lf 11476787339)) (node (lf 12550774955) (lf 1135001672419295276) (lf 12550774955) (lf 12550774955)) (node (lf 5302214723) (lf 138554572243056) (lf 5302214723) (lf 5302214723)) (node (lf 958563) (lf 7231790287708884205582) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 131950321729590) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 138550143057966) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 1022424877485293588) (lf 14430134467) (lf 14430134467)) (node (lf 2072701) (lf 990874391325884436) (lf 2072701) (lf 2072701))) (node (node (lf 85232590831888008332066826) (lf 8053882885) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339772813337) (lf 1080983764853276726) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 1022425978204897318) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3309929) (lf 990906277968871456) (lf 303109)) (node (lf 88255274414891845003001860) (lf 8043564129339985739806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 14227898452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 11543830572) (lf 882808885621538876) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 124807724097604) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 6789095451536813932558) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283283) (lf 102263507845178) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 837768491972378676) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 1022425977131155478) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114833137) (lf 738671706910261268) (lf 17114833137) (lf 17114833137))) (node (node (lf 15944730714125) (lf 86868129726492) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 1144052852273938486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338508) (lf 1022424879901212728) (lf 121510666338508) (lf 121510666338508)) (node (lf 3244337) (lf 972859988790198294) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598023) (lf 3375485) (lf 990895283120865316) (lf 598023)) (node (lf 96218610196643) (lf 117658348077086) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 9371927891819419615318) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315497005) (lf 990883186882166796) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 11678048302) (lf 120959567183934) (lf 783705509597364358)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1022425976460066828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564565) (lf 7305658328797149446158) (lf 7852564565) (lf 7852564565))) (node (node (lf 711652314142883974) (lf 14227767303) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93091568025196665124454420) (lf 981883681524891700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401623) (lf 124809334964250) (lf 5973401623) (lf 5973401623)) (node (lf 3326217) (lf 7674674278363839266836) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121431) (lf 837768490630152220) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570860077) (lf 126456320278586) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 124807857881150) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 990893083426488346) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 972868784883220518) (lf 1253521)) (node (lf 3825606697) (lf 783720896786710572) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 138553095848026) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 936825693676224524) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 12080021511) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 837765196256067630) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823225868432) (lf 1022425976594284558) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798647) (lf 990895281644470286) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 15436144742) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 1144013269855305780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 138003474546720) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 990876590483390486) (lf 3211543) (lf 3211543))) (node (node (lf 88521357615247) (lf 1035940071326973980) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091053) (lf 13691191372) (lf 16980091053) (lf 16980091053)) (node (lf 6913040425) (lf 138003474939984) (lf 6913040425) (lf 6913040425)) (node (lf 3162439) (lf 990882088712699936) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7674593220167616217120) (lf 286725)) (node (lf 87971601793174) (lf 14362001436) (lf 87971601793174) (lf 87971601793174)) (node (lf 69823216705591) (lf 1035940072535146572) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121016361) (lf 6051171644292049518604) (lf 8121016361) (lf 8121016361))) (node (node (lf 1646761) (lf 98959536390151) (lf 7231952435987167510576) (lf 1646761)) (node (lf 12416524455) (lf 9371729710346070769708) (lf 12416524455) (lf 12416524455)) (node (lf 729161) (lf 9372081016405773746266) (lf 729161) (lf 729161)) (node (lf 17114718383) (lf 7969930265536739541004) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 98964972961844) (lf 14027071633) (lf 14027071633)) (node (lf 1071953480082833550) (lf 11677581358) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 1022399588717477908) (lf 5839167571) (lf 5839167571)) (node (lf 8121131065) (lf 120955809021966) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416393365) (lf 1089656) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 1135009369000722486) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048106303450790821912) (lf 124805576114212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162395) (lf 6936696430122569564182) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3391835) (lf 7969840204539308245024) (lf 1204359)) (node (lf 12013838499) (lf 126451891093532) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 17046683726) (lf 12416589985) (lf 12416589985)) (node (lf 811051) (lf 990873291277369356) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 10604306462) (lf 990906279042613296) (lf 1155085)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 126451891093604) (lf 13758980235) (lf 13758980235)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 139647037456438) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 8855473078959908634670) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 124809334915092) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020088513050675347516) (lf 7674539170375017906196) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120409073901723) (lf 1144040758115811430) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 16912449590) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733373595) (lf 1022420481317765168) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 6936804516513626652694) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3482023) (lf 7674638258362913259556) (lf 1613957)) (node (lf 6641602578041397330052) (lf 9371756724247253647390) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 139652204838996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663147) (lf 990879888347234316) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 1135001673023848492) (lf 7305793462074738245692) (lf 43433863553039)) (node (lf 97318390243469) (lf 1144008871808630828) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1022401787203895308) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 6789122473134578204686) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813060) (lf 1080976069681348684) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170899) (lf 954862082686828596) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1022405086678351898) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 6936723450620822208532) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 11543085084) (lf 33537319477261) (lf 33537319477261)) (node (lf 102816351084699) (lf 116560715481146) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523571287) (lf 138003474743352) (lf 8523571287) (lf 8523571287)) (node (lf 3408183) (lf 6936714446720102334490) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598041) (lf 3506557) (lf 6936768496512700645414) (lf 598041)) (node (lf 1035920284480454790) (lf 126454441230366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 138552827412566) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906480301) (lf 7969786150348663422988) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 1144009971319816197) (lf 990906280519008326) (lf 2214731791)) (node (lf 61026184060967) (lf 11677384750) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 1022398488803180558) (lf 5302181903) (lf 5302181903)) (node (lf 16443416757) (lf 6936768483318561112078) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1130500274231050272) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7674692292762348781588) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 1135006070465789980) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570745373) (lf 1144016568390025274) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 15235514430) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 120956614328346) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286727) (lf 3178833) (lf 792721499508572192) (lf 286727)) (node (lf 1318945) (lf 14630469660) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 14362001486) (lf 34638307647519) (lf 34638307647519)) (node (lf 8121000009) (lf 6936615359831718608908) (lf 8121000009) (lf 8121000009))) (node (node (lf 1812045835) (lf 1105948) (lf 7231970450385677025328) (lf 1812045835)) (node (lf 828759099802173604) (lf 8043591158634331406380) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399365) (lf 16912449636) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 5903624714399380570126) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 8926117942) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 119858445107246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151123) (lf 1022408384810631188) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 990900779202691086) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 17046683653) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 639030) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 1022435873675477028) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178785) (lf 990879889018322966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3539291) (lf 972865486348337184) (lf 1597579)) (node (lf 8338730055520019054755) (lf 139646433427484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103366442483872) (lf 117661971955796) (lf 103366442483872) (lf 103366442483872)) (node (lf 1941731) (lf 990874390789013516) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 810742499852582956) (lf 882806686598283320) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 138546787582052) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 675618013592076302) (lf 2056437) (lf 2056437))) (node (node (lf 46731190509587) (lf 963872583899070522) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686381) (lf 9372026949020989390894) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063486623764) (lf 1022407285433204758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980484285) (lf 6936696429023057936404) (lf 16980484285) (lf 16980484285))) (node (node (lf 981871590588432522) (lf 138547525812344) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1531963) (lf 8053882934) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1022425978875985968) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375405) (lf 846759197478977558) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3539315) (lf 828752495550857252) (lf 319495)) (node (lf 810742502202318980) (lf 102265185058846) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 1135023662652227668) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584194637) (lf 7231862344203410636812) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 990900782289698876) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 9298239971626505338924) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1022413881831981068) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389599349) (lf 7674566188674247294990) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517438318590189256710) (lf 1105998) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1135006070466002996) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1022418280818081818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 1135001672419213340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224218816401005428890) (lf 117660227125306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571231) (lf 1022431477239513148) (lf 8523571231) (lf 8523571231)) (node (lf 3227961) (lf 990883187821690906) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3408255) (lf 6936804525309719674918) (lf 1253511)) (node (lf 2751782949) (lf 139648580960286) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 117655798054998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 990893082486964236) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 95665565122606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901283135817486237712) (lf 1022407284896333838) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7969786151448175050766) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 119855693889626) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 98964100382772) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 124805307678752) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178773) (lf 936830091722735636) (lf 3178773) (lf 3178773))) (node (node (lf 2080595983) (lf 138546787041308) (lf 2080595983) (lf 2080595983)) (node (lf 12685107373) (lf 1144016568390189114) (lf 12685107373) (lf 12685107373)) (node (lf 135805189808295) (lf 1022435875822960708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 990910675612794906) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 6936804522011184791584) (lf 548875)) (node (lf 1297054836638023696) (lf 983068) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11732412989545260630046) (lf 1144031961552699470) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13282196221107966115880) (lf 5682263784414951669772) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 11476770955) (lf 8926461980) (lf 990895283926171696) (lf 11476770955)) (node (lf 3959808043) (lf 9371756731943835041836) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 138553901154406) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 6789068429939049660430) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812127763) (lf 442375) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 126455514972206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916739) (lf 1022420479438716948) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 6936651393026784149524) (lf 2089211) (lf 2089211))) (node (node (lf 32437539397643) (lf 126452763508836) (lf 32437539397643) (lf 32437539397643)) (node (lf 93696104730988573316399126) (lf 1135023662652096566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 977398781112287384) (lf 1022420480646676518) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326241) (lf 6494001593950499291158) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7969885240535582031904) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 6641611579735509680158) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 963886876543598676) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 7674539165976971395084) (lf 1958115) (lf 1958115))) (node (node (lf 112711552868493) (lf 94566926106668) (lf 7674728341350577111096) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 119858310889516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 9372081023002843512934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056439) (lf 5903651735997144842254) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 12483354682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 837768490630168628) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1022420479572934678) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529086) (lf 990879888884105236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236565) (lf 86866653331484) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 131949449314358) (lf 34638576050203) (lf 34638576050203)) (node (lf 139103053766861) (lf 138003474677808) (lf 139103053766861) (lf 139103053766861)) (node (lf 3457327) (lf 990895282181341206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3449251) (lf 846766894060372004) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1144001175227056158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284410613892) (lf 1144030862041350228) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315693613) (lf 6494001588452941152268) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911371) (lf 981880385204600878) (lf 972885277557686334) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 810743594062610478) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1130506869958737932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566565) (lf 6936714440123032567822) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 138547525812302) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661720085) (lf 8855392017465150701620) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1022425977399590938) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6936804515414115024916) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121435) (lf 1135002771930857500) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 9298140900131284402234) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523472927) (lf 124809335242812) (lf 8523472927) (lf 8523472927)) (node (lf 3359035) (lf 990888685379911706) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3539327) (lf 7674692302657953431590) (lf 1253509)) (node (lf 3288670245) (lf 1144001175227236382) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 126458467762266) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 7674692288364302270476) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 954862085975212084) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 102266258800686) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 1022420479036063758) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 846754799432466446) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1106020) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 9371981916323250487348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 972865487086747680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293461) (lf 5903651740395191353366) (lf 3293461) (lf 3293461))) (node (node (lf 4228112407) (lf 1144016568389681180) (lf 4228112407) (lf 4228112407)) (node (lf 139100906021037) (lf 13691027532) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584145509) (lf 124809335324742) (lf 7584145509) (lf 7584145509)) (node (lf 3260741) (lf 6936714450018637217824) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 990893083829141536) (lf 1138821)) (node (lf 88521290481808) (lf 131948912345116) (lf 88521290481808) (lf 88521290481808)) (node (lf 1548473) (lf 15435874382) (lf 1548473) (lf 1548473)) (node (lf 892971) (lf 6936642381429482881036) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 810734803405406238) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 11611234443) (lf 1144008871808253996) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 139654083887216) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 7969660050658608447502) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 8926462006) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526737) (lf 139649654702126) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1022425976996937748) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 5903651739295679725588) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776339) (lf 138547391594596) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 819254) (lf 66524279136309) (lf 66524279136309)) (node (lf 6107521051) (lf 1022431475763118118) (lf 6107521051) (lf 6107521051)) (node (lf 3260709) (lf 6789194535126662774806) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3359083) (lf 990910676015448096) (lf 565253)) (node (lf 88255274414894044227608580) (lf 95668115193886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 6936696424625011425292) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 94566926286892) (lf 891816085010497596) (lf 918828891447050372)) (node (lf 103915460059301) (lf 11543707692) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1022395190134030348) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 693632412101591054) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 1135009369605242938) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (node (lf 134704738771141) (lf 1022431474689376278) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089213) (lf 7231862348601457147924) (lf 2089213) (lf 2089213))) (node (node (lf 33537051025429) (lf 1144001175226662940) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 112162668904506) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297944788) (lf 1022425979412856888) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3391869) (lf 972867685371592740) (lf 204817)) (node (lf 127005338443943) (lf 9371909846634584522782) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 14362116182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 6789194529629104635916) (lf 16175177933) (lf 16175177933))) (node (node (lf 783713206245908614) (lf 95666437914670) (lf 120960775290942) (lf 783713206245908614)) (node (lf 26941189349415) (lf 9371756733043346669614) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465223) (lf 1022431474018287628) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 7674593210272011567118) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 116557158842452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 12080414772) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 138003474497562) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7969822183543728963604) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 12080021532) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 124808529051710) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 846761396502233114) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 131950455947269) (lf 120957419634726) (lf 1384593)) (node (lf 401449) (lf 6862972516317008347180) (lf 401449) (lf 401449)) (node (lf 5973286981) (lf 139652607492186) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 972854491232059404) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 98964972798004) (lf 14026940559) (lf 14026940559)) (node (lf 792729753094504590) (lf 9297996778346138517550) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131955422757008) (lf 1022431474152505358) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986667575) (lf 882783596854099982) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 16107044869) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930803) (lf 9372080995515052818484) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426882133) (lf 1022408385884373028) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 6051252714582900473878) (lf 3227927) (lf 3227927))) (node (node (lf 88521357582479) (lf 112158239719452) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 138552156323916) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121098343) (lf 120960775381080) (lf 8121098343) (lf 8121098343)) (node (lf 3211591) (lf 6494001599448057430048) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 990883188224344096) (lf 548869)) (node (lf 87971601793166) (lf 117654455762972) (lf 87971601793166) (lf 87971601793166)) (node (lf 34638576082975) (lf 14227767374) (lf 34638576082975) (lf 34638576082975)) (node (lf 8121098341) (lf 6124958620587021942796) (lf 8121098341) (lf 8121098341))) (node (node (lf 7379454317793767374980) (lf 98965106622492) (lf 7674674293757002055728) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 6862999537914772619308) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 15435874404) (lf 13490512069) (lf 13490512069)) (node (lf 1144046262788341934) (lf 990906276626694156) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 1071952929991475342) (lf 116559910174766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6107603027) (lf 1022401787740766228) (lf 6107603027) (lf 6107603027)) (node (lf 8120901689) (lf 7305793436785970806798) (lf 8120901689) (lf 8120901689))) (node (node (lf 14563877013) (lf 1106040) (lf 14563877013) (lf 14563877013)) (node (lf 65425170178103) (lf 1144016568389681206) (lf 65425170178103) (lf 65425170178103)) (node (lf 12691900403601495359512) (lf 1022424878559035428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3375389) (lf 720658407912374294) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3440987) (lf 990895282852429856) (lf 1597575)) (node (lf 11476983971) (lf 1144040757645852700) (lf 11476983971) (lf 11476983971)) (node (lf 1515697) (lf 8053882958) (lf 1515697) (lf 1515697)) (node (lf 614443) (lf 5903633720499123699724) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 86870479274014) (lf 846777889176649784) (lf 42334217805837)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1135033558256894052) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 6493929531958414721038) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 918836587491065914) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 1035923579860729902) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 138003474448404) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549853) (lf 990876590349172756) (lf 16980549853) (lf 16980549853))) (node (node (lf 120409073868947) (lf 1144040758250029158) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 17046683702) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 1130506872374657072) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227943) (lf 828744798969462806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3359091) (lf 7969786163542802956324) (lf 1105927)) (node (lf 774711505958748292) (lf 954849988058726430) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943860034904068) (lf 1035944469373681748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224444023323630321834) (lf 6789140486433576091660) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43433863667727) (lf 810743599364210734) (lf 990899682778054716) (lf 43433863667727)) (node (lf 103915728511117) (lf 8855473077860397006892) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1022405085738827788) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 6936696425724523053070) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 112159112495180) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 12080234548) (lf 12550824099) (lf 12550824099)) (node (lf 134705007206549) (lf 1022407285701640218) (lf 134705007206549) (lf 134705007206549)) (node (lf 3326211) (lf 747678906165018644) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 1035922479140667420) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450858) (lf 954865382295502906) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6107619359) (lf 124807186726972) (lf 6107619359) (lf 6107619359)) (node (lf 3424567) (lf 990882088310046746) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3539325) (lf 7674638259462424887334) (lf 598057)) (node (lf 1035923583082487942) (lf 131951999451166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 990888684440387596) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 1144009971319816199) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 95664222945326) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1022399588314824718) (lf 1712209) (lf 1712209)) (node (lf 138554908508340) (lf 792711603903922190) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1677910037) (lf 1035945571099918422) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1022418281220735008) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 7969840197942238478356) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870935) (lf 1144013269854748700) (lf 34636696870935) (lf 34636696870935)) (node (lf 11658900734477227950124) (lf 1080966173204283450) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6912794663) (lf 16846127166) (lf 6912794663) (lf 6912794663)) (node (lf 3277119) (lf 990899680496353306) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 7674638256163890004000) (lf 548871)) (node (lf 10625473221738958618640) (lf 819228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216672815) (lf 117654455763022) (lf 69823216672815) (lf 69823216672815)) (node (lf 8120999977) (lf 639588117061419020) (lf 8120999977) (lf 8120999977))) (node (node (lf 1812062219) (lf 9060515868) (lf 7305757426680649449520) (lf 1812062219)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 17046683748) (lf 14564270277) (lf 14564270277)) (node (lf 16175194289) (lf 6051198666989325418510) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812111379) (lf 116557158711350) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 981880384332185646) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6107586579) (lf 1022413882368851988) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 990906276760911886) (lf 1007707) (lf 1007707))) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855654) (lf 981901273039798326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374647496) (lf 124809335046180) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211553) (lf 6789140491931134230550) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3318163) (lf 120957016981536) (lf 1335443)) (node (lf 1351717) (lf 1144052852273938460) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 963886875201421396) (lf 1597507) (lf 1597507)) (node (lf 2056429) (lf 5903651734897633214476) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 94566925910060) (lf 936849882932035640) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 954857685714108460) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 139646433427556) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 7305586271203111387150) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 981886982274367546) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686377) (lf 1135002771931463726) (lf 16174686377) (lf 16174686377)) (node (lf 12544308434414017740820) (lf 1022408384944848918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980353213) (lf 720657308400746516) (lf 16980353213) (lf 16980353213))) (node (node (lf 981886983952621714) (lf 139646903238776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399003) (lf 139646433263670) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 1022431476434206768) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440941) (lf 7305757412386998288406) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3252619) (lf 7231952429390097743908) (lf 581639)) (node (lf 1368103) (lf 9371783745845017919518) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1144030862041186388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584194605) (lf 7674584201973245181964) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723245044590043142) (lf 918829990421299246) (lf 7969930291925018607676) (lf 81605370723245044590043142)) (node (lf 6936768500368374268044) (lf 9372026947921477763116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 1130500272888872972) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121131109) (lf 7969714093854136991758) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546404981246148614) (lf 6711525381) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286629) (lf 7896161325630509187124) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 1022420479841370138) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 792714902438805524) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 95661135872028) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 963872582892437562) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523538511) (lf 972880880249536572) (lf 8523538511) (lf 8523538511)) (node (lf 3277113) (lf 6936768489915630878746) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3441023) (lf 828753595062485030) (lf 1384583)) (node (lf 3288670247) (lf 1035914782559731742) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 8855473100950141190230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 846753699920838668) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 1135002771930923054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540187664) (lf 1022408384407977998) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 990888684574605326) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 819205) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 1144013269855141940) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 1022424878290599968) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195157) (lf 120956211675156) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 12482723868) (lf 4228112411) (lf 4228112411)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 1108016365720846534) (lf 124809335308356) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178821) (lf 6125057710773940551712) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 828750296527601696) (lf 286739)) (node (lf 1297054836503805968) (lf 16912449564) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11732696719070564040734) (lf 14630469710) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 909421) (lf 5903624713299868942348) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 138547391594524) (lf 936845484885524528) (lf 13624254603)) (node (lf 11745468587) (lf 837764092583657516) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 139653412798566) (lf 5302231115) (lf 5302231115)) (node (lf 1085498367919390896) (lf 6936642382528994508814) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1105974) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 131953073193006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916691) (lf 1130506870495608852) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 675621312126959636) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 126452897726564) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 14362001462) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 124805710331942) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178789) (lf 6936723451720333836310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3408231) (lf 990900780410650656) (lf 106501)) (node (lf 88253503491431971867082756) (lf 6862972508620426952734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 119860995244116) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 990876589812301836) (lf 2056431) (lf 2056431))) (node (node (lf 774698310208405636) (lf 954857687928700972) (lf 990899682509619256) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 11543543852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 124805308178464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 6125012664882062114830) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237060) (lf 102263507681338) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 12080037940) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 124804636590102) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783983) (lf 6493992585651732906004) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888236557) (lf 981871586225405980) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 1135039055815114806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717709) (lf 1022420481854636088) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178801) (lf 882787994900611094) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3187075) (lf 7674692301558441803812) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284611965060) (lf 119861129461846) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389501005) (lf 6936723446222775697420) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 11678031918) (lf 120959432949822) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 6862999539014284247086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 124803965501452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566549) (lf 6789149494732342476814) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171548823) (lf 14227767301) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 1022431474957811738) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260681) (lf 828743699457835028) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1144009971319816220) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 9371927876426256826426) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 138003474776124) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 6936804518712649908250) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 9060335621) (lf 990895283255083046) (lf 1384581)) (node (lf 3825541157) (lf 1035914783767707678) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 131956025983066) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 7969840193544191967244) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 981883683739484212) (lf 9731956877) (lf 9731956877)) (node (lf 131403519221903) (lf 837765194913890350) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955422757064) (lf 124804099719182) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800631) (lf 7305757407988951777294) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 15436128358) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 1080962874669400116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 1022435873407041568) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326229) (lf 6936669408524805292054) (lf 3326229) (lf 3326229))) (node (node (lf 4228112399) (lf 13690830876) (lf 4228112399) (lf 4228112399)) (node (lf 12685058221) (lf 126457528238156) (lf 12685058221) (lf 12685058221)) (node (lf 8121016421) (lf 1022435876628267088) (lf 8121016421) (lf 8121016421)) (node (lf 3293509) (lf 738678303980027936) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 846764695037116448) (lf 1204357)) (node (lf 2617548835) (lf 8053882908) (lf 2617548835) (lf 2617548835)) (node (lf 12685025441) (lf 16107044942) (lf 12685025441) (lf 12685025441)) (node (lf 909411) (lf 666609714825691148) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 86870478733342) (lf 990899681972748336) (lf 11476885643)) (node (lf 11745452195) (lf 8043618180232095678508) (lf 11745452195) (lf 11745452195)) (node (lf 5302214667) (lf 16912449656) (lf 5302214667) (lf 5302214667)) (node (lf 974947) (lf 990873291411587086) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 138547391594550) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1080959575597547566) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1022431474555158548) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347516) (lf 6936669407425293664276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120407194820755) (lf 139646903238756) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511025036863824265240) (lf 15435874358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 1022435873809694758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309861) (lf 6936768487716607623190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3457387) (lf 6936723459416915230756) (lf 1155205)) (node (lf 99517145063587) (lf 9371729702649489375262) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 131955623329876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859755) (lf 720652910354235404) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 1080958477495304236) (lf 936852081955291196) (lf 918828891648401540)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1022398488668962828) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 990876589946519566) (lf 2056403) (lf 2056403))) (node (node (lf 810731505810817156) (lf 1135009369739460666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840787) (lf 9297996781644673400884) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 1022435872735952918) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089201) (lf 7674584206371291693076) (lf 2089201) (lf 2089201))) (node (node (lf 33537051025421) (lf 810742494416699420) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 963872580610670650) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 1022431476971077688) (lf 138553297944780) (lf 138553297944780)) (node (lf 3309873) (lf 6936696432321592819738) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3416479) (lf 120957285416996) (lf 335889)) (node (lf 127005338427555) (lf 119857371365406) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 6936768482219049484300) (lf 16175177901) (lf 16175177901))) (node (node (lf 783713206178758790) (lf 1080959577006932014) (lf 7674737355146901635140) (lf 783713206178758790)) (node (lf 34637904994347) (lf 837765192095285294) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523106831) (lf 1022435872064864268) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 7969741115451901263886) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 116557159006292) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 126455917625396) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839052823) (lf 1022407286104293408) (lf 5839052823) (lf 5839052823)) (node (lf 3244301) (lf 990893083023835156) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121423) (lf 98962757812252) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 12483231802) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 118753900298302) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 7674692296060883664922) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 94566925828124) (lf 990910676418101286) (lf 1646737)) (node (lf 466985) (lf 95669054717996) (lf 466985) (lf 466985)) (node (lf 598085) (lf 1035947767908565082) (lf 598085) (lf 598085)) (node (lf 16175194287) (lf 120955674804236) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 98962757812231) (lf 10805715085) (lf 10805715085)) (node (lf 1071953480082866342) (lf 9371783754641110941742) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131955422724240) (lf 1022435872199081998) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114783975) (lf 891790796243058702) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 16107217008) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796967) (lf 954865381221548086) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601495457864) (lf 1022413883442593828) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079))) (node (node (lf 87421577519247) (lf 639004) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135011022429913260) (lf 139651667968076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7584145481) (lf 124809335472216) (lf 7584145481) (lf 7584145481)) (node (lf 3227975) (lf 6789149504627947126816) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p35676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e31f863d014645da90ad06521020e247cf521181fa4842909d11b05a5484604e80d8a41f014402a830097ab1c3c3888bd4a41b015c2b84ca78bae1764653520b9846173c63252098a22153a903cc230b9231ea902ce7f1ede070481752038916123c21d5201836a070471b51ff804600940d651158e164452491c4090802248a8fec8af1156100445851c18daa0a543eac4090fa923b601f804307a247ec8e088ed07c222c28fdc32d05b11f5633c86a18e161a823a7c74f0fa9444e3859112a3f31b54328871f8e161c7a8fbc32d05360b4a3d8c8450f61457e0dd8d448e431c2c39050fb852a43ea41ac041007e010c41a46a18e3e457c35051f58bc242ea7dfd1f31c7a06ec7df51f3836a07047185115a22a1f522b0c5610d9147c668c8cd7038235b28f7c34b0d91392e388829508020eda41acf3b1fee070472547c3906a21143e151dba3b601a21e7c2f3079d47b603491db015d47ae33e85f0a3d3211441a4755909e1d540344795902208443f58794a3cf13bc8dad1b500d1479619d8ba6a3c705fc04351e18ace082242fc8170ef3215c3bc484990be212435451c9842247243be51df90321dbe42c876ea3bb2a541eb8aa6a3b71d743a951d98f22085a8ebc31501921da63df882f0ed14756086814ca3a7474c61285c318cd474e2e285c91819474660b85cf18ad473e0c0815aa3872e148e18bba8f8f21543e351cd8dba212e42a884b0d51206e427881aa3971e343b1c8570ec547264278790a38f10045dd475d90b21d728e2c4052387102457751c187b60f5c45651bf820a021a8dec5c50b92303a409c8130a5946ee4b88975010d1f163eb87c4a37316243abc0690eae20728dad1b50ea946de40d91b5909e203a8d9c051060d1e6e427879aa36303f404341b1831a021a0d7c1b1005206ba8d7c331065e021a8d6c29307b60eea8d5c31f0aa719fc181454b8a961ac42a951a386920d1c8be51678dfa468a419c711032e20ca3efc7ed0fbd21a618d82fe9073211441c47358e2210148b346a190d21f5438687350d420eda8d4d10f10b545a62ec9168a34f03ec06c51a58c7a1b0c2d651a382920e528d0c6b3068e15242258034a1db128c28985b10b5943ae38c90eb079a43b41a3834923051e1642b8784a33f1e4c8cec75700d143ae38c8645054a0a9c87547cd909e1f323e8c81f0f5b20bc3e8474f8e9e1eb241fc83f0c5145fe33f82fe90bb1c643638347069245fc2d747498e9221728cdc71905420f2a8ccc2a10c8d465e3628347069245f432351958e320a8434283c70d761ce28c9c57b0a99208e4358822a3231c6415381a90799463e03f80830439441638c9104a2af01a48ab83a4a31b047c0b145938e661d0a2c7c6e10a99145e2c780830b25145628a85170069462e38c8738a2db1c641e747b3a2be1eca2bbc71922d915c62bb86b90ae1462633c870d0dee103c39a471d8e1a1c748c3d16b0de71c3437986710e6917a62ec85e8a30b176c2ef8262907b1d3c41e86288e4b1c94415c62910b621ac41e474d8e9a20aa412c85f1049460e254917ea30302840d3917f894e00d28bec4a5094200d28bdc031035945e61fa866305a145de2ee85df006920264228808a26b199489a51758cd645ce3868734a2e308a4134516f85420c0a8b6c1a521ed45ae8af886885db0a4418582eca2d3116c2f4516786760eda8b2c29506760efa8b1c70b0e39439e28990e6a2c3208c8afc86b10b51ed642287b4a2bb09843418264a2b701541308683223545661d1806922af1f3c3abc8430ead455621a846a86f7010c140822104910dc61b886b306f502de01f82c7016d084e0b7810f0262084c8a9c76f10b21e3a8a8c5190b51047608e811b0d91453e1a083c6a29b19fc05f80b70cba025c1518646a2971aec8a4c6c70add40d68a3903508ea40e28a3c477090240ca8a2c041030a021a8a1c221048d44ee02b913aa2831774228513f85060a04168513d9ae211d46b9503188f211fc818513b887211a289cc227055144de243848909a13fce13e827920120b147f951358e320a6c3234fef84de09d47f74ff184fa09e47f8513380aa0a140435131823204fa897c27b073d44b608c8185027d44ae14b86652253128c3235127891213fa892c5db0e2a1bfc364512382320da409f5121a23e02e433282d0a23f00fc05b479990b21e6288dc28122354476212841b2115446e02a822104c9446602a828504ca00840435117802a0024000806908ba1d443fdc8570ff544563a7911390b61c92419c3bd0d4e167a3a5c23507be1d2a403c6d70e1a1bd428286198c321c9442d874f0faa211c1db86250d51186630c861d0d520edc42588550fb11ebe0d2910a8e9710fc36d80a70bae178c419874b0f5e201c87e8627096d44460cf81a30069443e43587d489fb1c3419d86f7077e43fc39a44f789ee01fc27e50e9a1d216ba886d0bb1cde12c485f510b8e320a6c1f683caa1fb196c87e51098cc60fec16a50f98bae1b7432a90f8a20f0d041bc510587920f2c35986330e61440e1ef8235025e3ce2880c6d90cb20f8438f50ff90da1f5e42f87d6a1fb029c15c50fb86720eda87cc2350bc520363b18857101943de28c85aea1eb0cec1de50f3868e0992878c86b10d143be3708730a1db16b436383cca1d716b4874c51f0a4200d2873c5b30b4d) (ReplayFast.packedGroup 6 0x403a973c08f01954b9607980e91d853a6e01c803d1d354b8e6f985e71b3d4b863cf8752a5bf17dc2be8c3aa5bb48642b952db825200d2874c48721d14b6610f8236a5af0b1412352d58e4e1b8422984d0a5a7011401f84d4a5a30f9432c8722a59f061c0a252cd85360f2a965c34907994b2607f80bea58f04c4962c76f0ef54b0e3e08358a58309e48ce52bf8d9a1c8295ec3e525771b5c91145e38ca6178a95cc7610ee54ade150916c896f126425b521ba4360f1a95ac11f02b90bbe14882eea5671b9436452b1866e212a957c3d710894ab61f6925ea5571bb442552a9852e0b52953c29706054a9611a83569587194432c8ac28bc710fc2f152a387821b22950c7030d914a7e3de8312a53b024401a529b8d0a1ce294cc65922c5490636c9240a52f05ec0ad52958e0617c2949c5d90df6212a948c341079143d633d90f4a51f0a9c1e5528d88463f72945c2a124a94a261f186d90e414a1e0a48fba85df031c33d82ee8fc71f8c3b88130a50b1d6442d519fa33e083a941c7550ec94a0604280810b3149fe32282d4a4fb06040b0527b81fe135293cc28504cd49de03e8081043949d61289072a4e701fc22852718a221532937c44b0a9149b603d8500a4d7064c1dc526986820dd2933c7010e7149969198738a4c705f40ad526180f6166230dc61b22c5497e14d83c6a36b0d0436444eda36a13b292ec6510daa458a92dc29b24a9496615282a70a29495e04a911ea4ab0fac8a752538dbe212a928c02b0695493e436924d8e92458a925c5130a9145ae8b5871ea4931a0c2f75247886a11a2922c71f23520ee2921c5110a91034e15180d3060549061f1871ea47f11043f58068a47b026406b523b8e92214291cc4970e4948de08f923582fe056a919c63b079548c61818305053e0992917c185027d48b615083c681bf026406f522b823a04fa914c0f1244f1d4c912c7bf0629488e32c871ea443053c90fc7790e8d47ee04c80d88647047c0d5432186460c8404351f78b6247ce28985a6a3db195c8b151d7852a0f7438f91d5a3520eea8d6c10504391c96385829507ba1c928d0c5b708a545961958327010d453608f815aa2471d4c3df8316a24314642d350fb81f6037287ac291105d43a621a846c9fe70d248d0486b81ce475a42cc03723d91866385861890af014490f4833893220ca109c1b50425215601f914c90a71c5c874484f807e4482426c27f1fe513f620284fc879f1c641e74847838647ca422c71121f5210e02591d49083197c8fd483f8cbe47da337c71123590bb633782ec907710048b24831830a448a1ddc711077504c601c8130847300ec11c423b807608ea11bc03b046d110e01e8442888300f42204445807a1112056c037015902a601b80a8815700dc05540af806e02ba0a7c04b029d0536025814c82a7012c0a94151809605420a5c04b029504d601c81348193012406440cd80920332065c0490195034602480d0819f01240674255809a095212bc04d04ad094e0268252826f00e409b4447807a111a11ec03b047909660268258826700e409948018e2243d222fc04f08bd1186027846088bb013c22e4463809e118a3acc86b0eb11fd642187f48f53210c3d4479d90861e723b0c8430ec11ef642187bc8ecf210c3b347ff908620023f9c84f0fe51e9e42787a68efb213c3be4771909e1dc23f6c84f0ffd1e2e3f6878a901720c4405478990621e22417c845107d205642a88528f8321543e047f990aa20523f5c7eb0ff120863f5882090231fac40848058fd620123f8c82f10751fa641787e88f7f20bc3df47ab905e1eaa3cfc82f0f3d1d1642c87448fcb21643f847e190b21f823d1c8570fc91d6e42b87a28d5321343544759908e1aa2314c8410c5101a63ad80688ea71d6403447518ea601a23a3c75100d1006e3a3801a8e8b1d1400d43b78e220eda1dfc711077d0ee638883b8877b1c441de47238e161c8a2cfc70f0b3d178e2eb85e28e97196c3a552038bba480a8e7c053239d469e02891a6a3d7176c8f551ab852e46aa8b8c05522e1456e140915aa2bb01548ae40b7820202da877c71321dd455602b9154a2f30a6c8bc518d80a6463287bc71721ed454638b9150a29f1c648a751438502450a896c041225944c6020913084c30154130426380aa098a132c05504c909a602a826888db015c236446f80ae11ba235c05708d511a602b84688e731c5439c426780aa099a123c043048d43ce02a90f28b571c5c2d545a98e2e16a22d7c7170b5d169e38b85a68b5b1c5c2d650e78e2e439a05ec03f017902e601f80b8845b177c116443b8bba10ea0a1c041028505060208140827f010409f40db80a2036a06fc05101bd0576029815c82bf014c0af416380a6058a0b0c05302c1037602880dc81af014406b40d980a2036205dc03f017502fe01f80be82b7014c0ad4145808205122f9c5db0be517c62ed85f08bdf176c2f7424580860912126c0430499092602182488497010c1254451808a1142227c045089d1156022845488a701142294457808a115a1e3c719078d0f2638c83c887971c641e543cd8e320f32880c70b22011cc63898730a42301449084bd58e162f52876c71721d9469638b91a4a30b01548c25141808a450290fc0d70136027604e8646a43b1b240949216a43718fc15382a50d92486628d851d0069)) (q (ReplayFast.packedGroup 6 0x176ca278c7128b23474687945b8bce1a2c6485459809a03cc01c816f143a120c0e18da528171a2c891497d804601ac05c49738cc61abc1fd87310c7e25f44b9842705a230c61b493fe92fb015c31f85db0bba1224236934105ae0b540218289020e502c618808692e7176c2ef85dd08d6021413286630c7e0fec21382d50bb617742358487091611bc3578731055625cc059809312f931c66ca944d1a19314e026804919dd25f636186af0a9e18f487b85ba92e7176c2ee846b0c7e18d417f94510d86122c35784870a9e11bc2aa847100f2015c35b91770ae6047c4b9897d1a1235846b6941f1ac60b84583497da89e25f463880f3007205bc3ab87550a56314c3c88d53288e075410854578122036aa2ad13f04c9514e0e28cbe910f1a2c443545184fa09cc6c8497d81e63484687945102ee25cc34587bb12fa1d52a28c0f31a1e1a2c18b544f9b9a347ca26c1c31439512e0c6944989161662a23cd6f036a354aa22cd1d0aba3412638cd211ab206d450e4c6f9bf21a2c6d94c698bb631a4638860718dd28762ed8a1ca88705a40b78d3f27c23482629cd190a563762628c1830289312e2ed8c53189617d46285441829a217c2c04a258232050a50eca25143a286e2fe8607143550fe5b98b6d16ef17d45bb4b718bee2dc2a1ec81d0b1150ee2f08b6ca7c305ec9f054398ec603229ffc5df27fd50de2ed8a110bee283aa1acdc30e0e37faa19d433190e181c64854338bee17f464454319a9a351c1a98d06a85f0b8c435542d93c217dc4ef542b8bc235baa14c1690299509e027804b1a7550960789122986305fc5114c2f8bb630c42fb8c2e94471adc36185db0bba11ac2ba4a1d8bb6288c2fb8a1c8163021c0589176a847176c2ef8264a843189c2cf541f9ade14ac6bb541d8bba14dc229488785c60c42441c883110e021aa0dc4c32833123422853f7871234aa514c04127ed28962ed8a1f943e28a42fa8a24a82f06140a2541580d21fac2235413891a040c2628500a82321b43eb83b8a81f1d143dc497999c2070469249738bb625cc4bc85f513014d060819340a81b1d549ee540b831a021c145828905a5502608184f8a80f173c52954058346067c8bb54038baa3032a00c6b70d86014c02b857912ca173c4a653ff851209229fec86f0de54fee0b7827326a1474639991d323a14fe66b38d5f06a634229fbc11927eb024c8bb53f38a764b3a9f8c5ad18f14fbe08384fea7db19ac3759172a7d717145e647578eae16029f4c7530f5a44ba9f3c62b0c660c0a9f2c477086214ac23085850ffe20729f1c22906954c460c09310a7c3045c09f45958302159c2458594a7bf17b4132456b8ad615b436453dd8f2208529edc28504c94f6608b817b02bd4f5e1108244a7ab040488f53d385d641929e8c2830be54f3e1bd85f0a79b0d1c15283c69f8b060c09f4f399f8a39240dd8f38a797199416b503fa0aa40fc1c68f90a79306a494753c7830e44c293dc10524f54f1632e84f3089213529e1c69508594f0607c923ca77f2c142ea8a3ca77b014c028820aa777069442e93b6a7734ed41e653b7834a4ed48b6485d8d8e21729dac645054a0a9c42953b3851209329d8c5db0e064aca9d7c54f09961532959c51125654eb60f88ec6a75705f40ae5161a2c2167a9a3c6ff268d21762d784a910b94ea63a4871ea3b31d548ec53a78aee0694322916ca74b16dc87753a381260f2a9d0c1a507914e7e2d990ee90eb1f7c43a9172a73b128c87b539b82923eb29ccd1730c420eda9cbc7c1102a212c1ac85270e114e5638185eea7270cdc3ac539190ca1c8a9c7c293076d4e3616882d7065602e29c5c6bb06e54e263258722a70f0d048838373030a05029c2c5110b2d4e0e16c82d504820a7401a538187ba1c8a9bfc6d907ae1c7a9bec02f0052055496e537b823a4d8a9bcc2eb04a54dde0af812382460484364537588ba4dce402876aa6e30a7c9b7c25f0d060bfa9b6c53b26c54dae9aa8746a6d314ac086813489b718ac31c84d489a7136c31884d2a6cf133c26086468f2b03cc3ca84eaa6cb0d1c15283cca6c7060c0a053618f3e1fda9afc5e704a94d76079879104224d6e0e792f6a6b305fc14283aaa6af0e342f38256a6ab1de43ad814b04a6073c16d80d6a6a700dc0778746a6a303ac01b804b021a1d443b7934f838204ca9a6c10f036a04ca9a5c8050f054d26295843108814d1e340873886231d4c3df8310a68b02042cb5343820e14029a0c4c70a014cfe08184fea67b052c00b8252a3ef128c8fb533b8d561ae42a653398c5618e426b53378316165a99ac08500fa13fa999c11f239d4cc623c8754a65f18c432282d0a65b0e9c216532b8cc64ca63718730899312f42648646a64f05cc086855d029d4c9602e805f0e0e0e8229ec5330a7a1b22991c12501260f040d953218ee21d9298fc1250d914c760188468a637089412453198ace165a98bc28104c14c5629f8140a62704c400880a8a623159c0af530f82320502986c4c308a14c2e08781bb02654c2604980b8a60f027c0d653058712087c12b530380f613e2962c131258a0532980c43508a54bfe04580cca5fb14ec0a052fb80f6165a97cc53d08a54bde04880f701b14bd634f86a525e745cc87fd0ff076d4bc604a810301714bbe1438248a5db0a2412352eb8c2e45ca974c0e701ca) (q (ReplayFast.packedGroup 6 0xe92435c3fb00060e04682808300fe25cc33186af0e621b143828d4f036e334c1628373027e0514426c029274a02e2382c5291a0a1b142ee86af038a06e466282c5186a0dcc6a38d5327e60d3c2f08d590e0e2db2294cdb703723532219c0eb07cf023405443818e822872096c12d04f636940dc8d4a825b05d41c081b91b4a04b46e4438182ea352c6a9812d807a5092001c9730cc61abc1fd80030e6221ac31f86c513f22be41ba8c4b05ae04042158d671a1205c49fc8d5f0bba0f9c6b78cb70bb60aac4268bc928762eb423f81910e0a178425585b70b6a50b411e8b6916a62d6c5aa85170b321e5c0968529086615540c087790b3e34ac0a7882707024a4a625c5df25dd21ae2ee86630d5e0fec398800307ce27e457c945b0d8a25cc1ba86350c7e177c15582d505a209241bd807d010209ac2cc93a5261202e404480910602314c5e4821d039e1d04435934128ba287462581711bc236946e68adf281537860b88c5306a206f46a58d491aa22b7c9f44c4b98a6347c6868d0f19ca1a2ca174bc98d8a1abc1ba8d671ad2351468481bd06a250b257cc1870a7616624fcc5dd0cc61abc1fd873100060f9c4b9863f0d8a177c03f8083010a2be44fc82d505a202e4124802925fa0dd24fcc491091611c4042808300fe177c155842b1ace35a46b78d731ae209fc0278bad25ae27e4663853b01de12c4a3581411a5604640b58d45037e21625d6cd691ace18fc36286af05ae0dcc6af930927e60d3c6a28d09037a50b257cc0030922122c23880850bba198c35783fb0e620f9c4b9863d0c7e1b142ef84ab09aa2be41ba824905a210ac6b78d7127f2357c2188b55855621342f0823d26c2110a57cc6630d5e0fec39880030b6e145c24586b70d8651ac2bc4adf81ea039c67e43e7891e1f4a001c5dd0cc61abc1fd873100061f4c04289730612176c2ef826507ce10ac6b347d3a34211421f3c66307f61abc398897300060c2431f86c50bbe0f9c16b87d3050e1f861ba82488fa71514a35874108562eb43838d7687cf1b141fd86630d5e1cc44b98003061217741628c3506e651a43a0842b287e35da184c63f0d8a177c2ee86af05aa0b442658c3522820dd40428248800725cc33186af07f618d4361863f0bb6177c155871b0e820c2421582d505a200fc07f8b550a464e942a7897d261202e40c180290112024410e813f254e073c1a6824304c6021ca28847110d6000c1f38db080071c1c00143e78d8a18fc1e38dd11b3e37846ac82e107062b7a001c17918a60e943e587cf0fa61f8441085850aaa057ca0f83e7000604548ce8d4b01ce33a2435cc5328a21b1431f83c70bb636dc6d18d931b72353467982e1075e21ac57c85fd15f52d56362863f07f60f1c33182d105aa25cc35787310bbe0aac9b1837504920dec042826b26822d54a368c4b1b6e36ec6d18d131b7e14ac50e868b07aa2f22625d45b02f2519c0268c4b1a3e343c24180f52815312e1a88dc90e0e14ac625546d9b8237441a88d2096ab516c5aa8dc11bee34846cf8db11bc2120c07a8171009a4fa61c193e896ab2ddc6dd8da31a2636fc295868b16a94d8e331863f07f60b5407f803f05a225cc35787310bb6177c155871b28ca51ac0c18c6b18a24d8c10e834d004a00a40858265039e021c05c8471098e51b4a378d330e0e34faa37c63f0c6a0bfca2886c5078e51bc3838db71b46364c6dc8d4d05c20e3456fc3af15bd51be0258dc11bee37b46cf8db102d603d401e838927d151b6a28946d283e37dc6f68d9f1b6234fc07a868b007a01340b59122a8db18fc31a82ff1b46364c6dc8d3305c20e34576541f82f20e943e487cb0ef21f841f3814b070a0e246cb43e79a6a34a469b83af07cd0c262ed83fb0e8225cc2ef8d671aee35bc383943b0612312ca0f8d0928ca51ac1328baca8d705ec08b814086130fec4b985db0cc61abc3a08d6f1ace35dc383943b008609fc23e803d02f21b0c2ef8523274a153ca36834d048604f409d83a50fa620842c285550612358c18d826302be2eb2184c63f06120b544be946aa8db4f841bd8baca8d70d3409d83a522ee1f3c0488ceb0092039c8ce4bad9ac2176c6b38d2b07122eb45d885f5176950fe6b38b778bb61c1ca1f4b7396ee2dcaa34d4691a2a0d3c685546986a20d4c6c154679b2a0d44686543b9ad2359c36286af1abe0dcc1a7943aa8cb02041218144a8c7131c05c542d8bb6278ea1689e2a8c309e41398d7ca5c34b8411e545f807a00ec6c3545d890611fc6f554598bb651365b1931396ba17dc5af4d059a0a070c0dc8d069a0b34540da8d4e98d7046498485b7028125ce214874112e531a607580f319b927f6a1b8a1493f71dbc98949f98bb635a46638d091ae635bc0e384b113fa27ec2fb89f892e7198c1fd863f12e6109c1684c358a8a132c22a4b4f8d6e1b0c2ba8b4f186a34746828d1b1a42342c2ae85e118d231b42fe8c6a986b1b0c357854f0d6e15d4a268dcb1a6a37246e8855d0a5630be6178c34969f1b0c357854f0d6e15d436283791ad234246b88d5f1a56507c6bb855d06aa2d3a4b9c6630d5e0fec398897328b2131c27b545b807200f468d54598c7e109c16a4973884e25caa29d44f19a6070468a544f8386514a4b9d3ff06d20a244b983fb0bb6177c15582650bb631c46b98d711ac2516c6b14c71a8a2) (ReplayFast.packedGroup 6 0x8540e094791cbd52c635886ab1b4a369c1ae8279208552be2658e5f295b06eca4254ab8376397c07f94a9899602e2a52d4a51cbd526e135827f210205fca4d54a7804a007c24691bea94b12aca51c0ff0171526ea4d83aaa94303fc88f549b869a045c7a6811f1f9e042c13f949b2101527e06c8ee4a937526ca4ec4292015526e031805f036a04c43b794998f1e525e0eb820ea92b12ac25894938172397aa48c26520c9523e0ec81d31f3e047c7e7548d8a4614ac227908ca91710d4243844e8b23123c2c8548981de12c405554878e0e520aa42c08d0155520e2149080a90311d422e51c982d207448e4814ca8ff12c484a8537211951f63d68780a56b07e495a547b8f1e085aa3cc1cf03b24bdc7725477823e057aa3ac09101ee02e2a39c5130b5151c62488596a8df09c4136908106d2410aa36c093109d51a608c8c6aa663013c9985467803e0094043545b844a0d2a00ec01d0046021a1b5c11d02810d761b5835d0d9127ee3ae89faa8b3012c0e8919ea89f124408284f8a87f132c29b844ea877013c218923ea85f0d74124542d83ba50a29a6c16f2699507e09385130365502e1b3912ca7f3025404b8646a7eb00e410b878f0f221dbc3aa800b02651f462c487d107494fa627081e101954f5e17580c8a6c70a049eb534989be032a9a0c1e525cd02c601c80b0a62b07f497b49bd8862179c22f49b782324c524dac9b5136e17244de532b81ee447a97ec5110af14b8601f80ff010d4b062488500a48f11cc218845d08821f943fe42f787fa4caa179c2f305ee191a3f7c47100fe1fbc9a484ab017146862ae814ca2af043c1a98130a2a70abc056438184e20e028a0c7530f5a0e7a70ac7ab04ad378601d816d009612149604cb78266477c2c04c71805a036a635c18725f9314e136821f0475311e3ff919d000e11725e4c4ff09f22eb632e84d896d7026c17980da96d308448a9813296b7121c9234b55807a11f48ce4b53891a130c2a2844e969f023c0644847908e38540dc8e1c96931b8c12449f9813245da4b9c97d27e921aea348d811b6e0d54689484d81ca33f23e9c68b1ae51cee29d946a8e0b17f462345298bce2d221f4c167021a052a1c0c383073d0c262ed8b6916da17f45b542c586aa4b62096c17702de3482058d19d0ee604ca001c97300060c241f4873b058a0e04331863f07f60b442ee86af0e621f4c1558d050a521c1412180b128d621ac0dc8dc91a6a213423f804b26821a24096486b9aa634a46a5847f009604b4344868b2682355a426cda51a6a3734a2e868b009604b2058c6630c7e0fec3f193a5027a04ec4be80b08e0b0fec2ef8663049201f40409465109a04fa162c73b0d8a0fec1f485dd0cc61abc39883090fa6000c4b982c506e60e0468285290e0a4fcc6c18dc91ba217843838c8a8e770fa400189730cc61abc1fd87310c7e0b541c087051a9e06dc66943e987f618fc33183e90e760b5c14382d48e77198c31f83fb07d244fc03e806f0bba1abc3988309000618d42ed82ab261228a4263873b050e1a5c2358c708e770204037863f0fc6459416843e98bba198c35783fb0e620c243e98003041a25cc36285df07d2014c02b806b00da27e49848c6b0b6e0dd42cc8249169e1cec43549f980da009401186630d5e0fec398863f0d8a177c16b824906ea05042d988ff878e06ca435d40113250fa62ee86630d5e0fec39883090fa6000c4b9863f0fc61b142ef87e107d201ec07d810105ae09241a683750232050429d89fd13f205d447f8dd1090a2d4a1f4c66307f625cc3f085dd0d5e1cc418487d3000618fc3f1871b010e2d5498484c710d651741f4486b858a1b143578373145221ac6db946928b121ae98484c71452070c43584831a3d2d560b2866307f625cc2ee86af0e620c243e980030c7e1f8c36285db0bbe0b5c124834d06ea04640bd818722ee022404c89fd13f223fc6e48cd31ba233d469a848504fe00f40758707009207643a3919d0ec61f3c06483a105b60e241318d9491ff071466c8cdf197a121413f88fe93f336dc0e28cd08fc7010c01f82d68613000c4b986630d5e0fec398807100f201fc041808508e20c244fc89fc87d31b1435782ab058a024c514837322ee042c5aa886b07d236041aa942c87d305bca3487e307d12d5636286af06e636dca34942c93f31f8415589f91b6e09fc0ba8b53058a024c9848a291b0645dc26584c728b651a408f8dc91b9a34d42f080f300964b825a9c17504fe18fc2ef82d728a6334c1248119006e03ac1a6814122ee14ec04c8dd119ea1c1c024915693f31f8431f85df038a070c43582d7289e3344124811904fe05d41a6814122ee151429d809919b2337c65e88ff807a1c1c02480e522ad21ae36286af05560b149848a2906e6342c26584c728b6344c68f8d1b04ee0d3c2f0817501e623fc97047e18c7e1b142ef86af05aa0b4451487e0861311c4042808300fe000c4b986630d5e0fec398863f0bbe0aac1c08d050a5205d443582d505a20c24124834d16a606e46a58d5304fe03c401e8b55017200a4048814119d214ec02489f91ab12d562db84c728d6355c5aa8d2896a705d4238807f00f201c46d28dc904fe03c401e8b53017245dc26381171b9a34d45aac68b0096448a5a9c27f08e2020c0148091028233d429d80491ba227e68ce87070f9e)))) (q (q (ReplayFast.packedGroup 6 0x7c017931d0aaa0b6480592dd0e060994a6f87810efe1e0c3d6919d10420384043818929ca42049928707025e1612a6fd49d1e9a537c42142d98072019c01881b503823f3c72f909505b253643ab54df83ea422aa3cce5f28fe02e2a1fd09106bb03a477240afa93a3d3401c8067021600c4a77900b015e423c245835d212203cc241943f29ae07047cf8e5f009651e4a59c7470ef2523ea37814ca87f0d74848848329de402c057908f091652747a6803900ce00c423480f30ace3e7c02581dd233d0d76057908f091653bc012801f06ba03f4043818d278613fa1aed4ef015e423ca4e900b1dca0394a478049006200a47a694ed0916019c84a835d08fe423429b94de86bb00e48cf40afa9de402ca4e8f4d0072019c057909109220d747cf811f03023f3ca3380e101fa4cc47728765291e1394973435d80523d34a77900b015e4244a768491293a019c0858025003e00bc6d28da7285a0d7407080eb296603940438e5f02963b940c687810ef642043d5876f02620d341a99043048a0afca2b82db29e60beca1f54f38922132427c435da9de402c0579091285a00a47a694ed06b950b60e7942ca9db070472f909529cf040ca31542d8052523c77280fd01b102bea1680aea87f41942f38258a85b013c0338479293a3d3401c94ef201603cc8ce8773285a3e7c08f81591f9e4d342918516a85b073c02784791e9a00e4a4e806729de402c07987470ef2157c421435d809e019c23c949d1e9a00e4a77919f201502be027806708f252747a6803929de402c079919d0ee64cc43af810b006250b4041807b031a42041ae908d287e02c4057852329d950fe0e0943e815f53bc80580f3293a3d34085802f006204c41a683532086091415580af287f397ca1f909486bb3d3401c804f08f2019ca4e80f30ea21f94014835ca85b3d3401c804f08f2019ca4e94ef201603cc3a887e5005250b4a33848f211a0d7621894950886013c0338479293a3d3401c80f3233a1dcc3a387fb021600a40178da51b4e17848218249048e0d3409881c11cbe425497b835d1dca137c8ae89bd20c950b603f804f00ce11e4a4e8f4d29de402c079810b285a3e7ca6b94e7016150b6027806708f252747a6803929de402c07987470ef2042c2af942ca9df53cc84794ef1f3e012ca6590910906062ca4e8f4d0072019c2af84dd29ea123c846843108ba1fec402874726a61e0c074935b9cbe210c9ad8ee4a9eb13742af804b00ce009400f92e1010e397c07080f926a6445c772876303e64d22a79d4ef1f3e012ca6590910906062ca4e8067004a007c24592e1010e397c07080f926a63b943b1808b03e653c627080caa9df062ca7794e9211d53be08f8fcf29964244241818b293a3d3401c80670216009400f8031009e53ac846848f29ae4b840438e5f01c2023499880b10ebe148c05594ed8956113aa75c04f023e3f3c241803900ce53ac72f81bb011a03bc8ed9488a9d7047c7e7818b0072019c07f84dd043a4c540e78ee501d24cc43b292e6a9971244a6554e989164c62a4ecf4d02e242040b7949ca9cf148c2cc54e582fa062490a54e388d2423aa70c1cf01b1537e261844ea9bb424ca6dc18b0b314bc608184c725e2213aa6cc52b291a132c84642d981c203cc98484c721210b3e167863305b1535e012811f1f9e06d40dd900b1cbe05f497054d58072019c014811f1f9e06ec72f931501723b9425580e92875531e07981b502de019c08580290a5602c45b48049298d534e0eb8b68a9a314ac2cc9092a99f424ca66c56708d1532e0c5810528cd532603d83aa8bdb03bc84840c382ce00e401784310bda15740258067021600a43b687730ff61de48ce845d2342038406194c7839e527aa59c025003e0384043818d29634204a4dc385211551fe2639094a6d3053c619d34b08c117b62f6936880cf019c13f90808bdb0d34124435d857e4d9c05c406784f2410c017826b049209ac017827320ca099413c9043004a007c0148c330a2a148c0338063021636946d3834d068a04ec1ae93b11e9a17b409a908f0ee61ddc3fa88212936424c0c6859700fe123c248908d212210c422084ab28fe524aa4dd49b1f3e019c03193df8aba1602619d4b327be423ca4d8f9f04d600bc01894b104f209cc821906506d209947a685e50e06091c28b90932992197c3328c33298d5326a4d8f9f27be423ca59834d005e52c435c8279208609ac139906504c245741b48f4d068a04a41328703048e145c849829705aa5314805947929363e7c031810b006236946d391a10ef642543b7936726d2531e22a908ca98b4a9ca61c1fb25ed530697b92a6a7cb070410b89fb0f1d30ce031855d27ca14ac3098c32a97f397c2659094a9674f7ca4d8f9f211e09aca5c909300c6017c0858029075601ec0c281891e9a402ca59878d0ef24684a5ec1cf291e527aa5cc18d075552c6135827320ca09948ae85eea8df155423453dfa9624f7c7a694b929394f7e135802f1b4a369c0c2811d075651bc9ef9064a97352c4a25909304d600a4012801f005e36946d394b9243209cc83282650e061b2413c83452977092482154b9a9363e7c031805f04d652cc3c7876f263a020c24383ab211a0d349b454b5a122122423454b1a89609aca5883ab010652d498e54b784c24192a5ac6b10d56526c2b954b3842e) (ReplayFast.packedGroup 6 0x120c057900b01e6045c7cf816902323f3c0e8804b00ce50321aec48b010d08c6047934882ab06dc01b80f302d25162057c00f004a060c057909102aa519c9708e5f090604647e781171f3e03e477281e5011a00dc070804b00ce08c484793490eca42543aa816d15f2424a118c1191f9e045c7cf81e5006e012c033810b006205fc849816d296505fe57c909482ab0554849848b211e003c08b8f9f005e20640bf816b290505fe0aa90930916423c247908d086211c403f800f0306045c7cf821d0216073c2af8461269605320aac47100fe003c08b8f9f02323f3c01480c30ab6045c7cf816d021605343c188210925030e0e781e5293d02be0078183022e3e7c0858025003e00bca658105294e424c043908d02da11c4244908f0aba10c410e81cf23421dfc3ff935a801f019c0858029004a007c7a68039293a02bc84984850186047c7e7815502fe05f40079091020a529c043908d091214ac847804f287602c425581bb2925003e061817f02fa02bc8498f4d001e14ac8468231009e01248478ee5090e0b6607c9466846300a47a680c3023e3f3c0bf80af2126003c295908d212a52ac0aa8485293a00e403380310ea21d74118807f01fe523472f84ab290908c67a6810b0052030c08f8fcf02fe02bc849800f0a56423484a94ab293a12140338155007246743b98131069a1d443ae87470eb61d8c0be8025003e00bc04394a9090e397c847808d01520aac122904306a608c4840911d05b23b940fe80d705b64d7c9ac906485b307ac9a4400f82fe0554061811f1f9e02bc8498485293a3d3401c8067021600a4017800f29ae06ec03f8e5f212a528c98a94a909563b948468049233a1d443b987e5297604d2007c0c302fe05f40aa80af21261214a4e8f4d00ce042c0148025003e02c4099804f009200240078773211e3b943b087f501f2021c243908d29125294220417f82aa030c08f8fcf015e424c242949d1e9a019c80581b502fe423429593f482ff047c7e781b50216534c08f8fcf036a121401c806702fe121c847804f23b105fe84a811f1f9e06d4018948d29b212ac72f808d01561d74a4c4155818602bc8498f4d00620554295908d212a05fc80580f301d6424472f848d29b105fe070802902fa529ca5485ec82ab055484780e1018602bc8498485293a3d340858025003e0b6404394d702fe4204383855923bd0b6606182d902aa423c06180af212612147a68029005e1234846843106ba397c3f787fb264e4d6e40c8460a64f02bc8498155088b1564847435d81c203ac071900b1dca07f406c42d9a12203cc07780e905b2402a0aac0e1018602bc8498f4d005200c498e844502aa0564a338489212203641ae531d8a4614ac8469095090e522ca6c84c30bdb17b472f44458186047c7e7949d1e9a042c2228133269a4c2ca6b900b1cbe4c54244943e888b038406180af21261214a4e8025003e1ddc4108445211a121c043817f21024c363838588888b0384061811f1f9e02bc84984851e9a00c4222900b298e52d2222c0c301c205f4a338489212203bc07482d99cbe4c5477240c3815e424ca4e8f4d02163e7c06182d9211a14ac2ad81330eee2084242858085b3030c7cf804b015e424c242949d1e9a00e4033810b088a0b64805930d026653943b690910ef250b4421530d890a4c9c222804b263a4c32993c04b0072019c246909101e6476298ed095090a00e40338031291a536425584c31cbe42440759353266246743fd875f101e207405584f10b0e00542fe8460a61b4254242804b0072019c018908f090e536472f80eb23b1111601885550aba423c243846885b300a416c8e5f01fe53ba16cc445211e121c0618f9f009602bc8498485293a3d3401c8067021600c498690810312519c07080f90ea202c4772875d05b14c368478487090a042c018870723be148c2295215898642528efc13323be1612222c0c31f3e012c0579093090a52747a68067021600a40188445242a4c9c3bd87790ede04cc84a94a91cbe4d4c848848d0986523290ad30d1cbe3e7c90a8f4d293a02bc8498f9f0096030c2228459005200bc8ae826504c217bc35d86b90252531488f530d81863e7c0579093293a3d3498680ef2122529c0c494b0a61b012c22284850072019c01487470ef24bfe42181cf03e6527a90ad065242a0e3488e48198bca179ca484445890a00e4033810b006201fc07080ff01f24cc40588e5f1dca1d7c16cd48d011612ac05540c39f3e012c0579093090a52747a6803900ce00bc98e908f0aba0b6480580c3211a4c3407080ff01f2041499887471cbe3b9484887650ff6137c97f846305b6179ca5b40c3815e424c2ae8485293a3d3429584310186410c2f084450fca2064a438584a61b00c49ad9091091a4c3484a549b898a02e29adc0af212652747a6802926b6526ca79ce5f29df52a484a549b815e424c0c4908100961214a4e806702164d4c3bc949b029d4d6e025848500ce00a484a94a91cbe4d4c3bc94df1085124ea43858685b3424c2428029038253b416c8e5f212a124c03f94a8a63b3e7c0579093090a52747a68067263a12242439091211a14ac2ad935aa977111c1a685e129754d6e02580390b021d5c40b80ef01d21de49ad54e581e61d5aa6fc1cf04394c767cf804b015e424c242949d1e9a00e40338029004a)) (q (ReplayFast.packedGroup 6 0x20404293188197007c7cf800f010202140188da51b4e032c23b84732126423497c85970ad2048a065c0c3003e3e7c08b8f4d023e3f3c007807d005203448328281019606d40dd900b212a397ca5592f1211a4244a6a852b29d6424a065c01f1f3e045c7a6800f01a2419414290810502410c1a9804f018600e408f8fcf024202040428067006236946d391570eda1dcc3bb87fb0f3a467441085ed08c6117400c8431047642342fb80cb08a63b9429184930b0a058484985690a7917b6027800f00fa00a427285ec8fcb17dc1d240d1809e003c03e802901a217b677280d90927030c00f8f9f022e3d3401c811f1f9e019c0e781fd201606d484a919f2016003c03e802901e603ac2f6909081a3007c7cf811f1f9e023c3f281cf21161394175849301a200649ba47e589ca007c7cf804f0186045c7a6803900ce124c00c845d0ff61d1c07285e5a01649dc00744938926179c23140cb801e01f401480e901c6032a249c01f1f3e047c7e7808f009e030c08b8f4d0072003c03e8067021600a43fe87fb0e8a1d1c21880e901c64234065d0912936397a061c01f1f3e045c7a6811f1f9e003c040807d010a00a4032805d02e605c48499081050a53a4832908f0bce165c2aa815901b23b940f6808f09ca032c9b98462803f007c00780850aaa0204061817f8b2e424a0a9c00f006202142344127824e4c7a061c01f0aaa003c04280310aba538a057c08b0bc9007e057900b003e030c840401f803e424c0b680af2016003c0858153029a073c93b41538f021eb400f909302da019c84583850e0e0e8a00fc10b092642040b5800f00fa02bc8058081043a073c0a6877f0ece1e043d687ab003e3b940a3808500ce00c40bf8f4d21160e141cf835320860a04832937905d6004c068825909ca054a0bfc00f00fa020410e81190415007e249908102d602bc805800f010201f4042810b043a073c0fd814d1f9e1dec3b785990a46007c0bf8f4c803f007c007807d00524c2ca3c45eda8c6397a2f2c0e30155124e057900b01874474007828520ca0a24821821f010a019c018838d01861e043d5825726ae054e2f2846b211d030e085814f02a6059c0f38f4d02323f3a00fc0af2016003c0859091003e01940b3816b02da3d34840909302320a147e79065018644740f3838d02a5030e007828920860a14832807d010a00a401887810ef61e7c3f280c3211a1784a4a844718a6148c1a68c50818714fc229401f8096003c03e8067021600a400f8f4d02323f3c24185ed018605343bf877909264d4ca79908c8187003c03e802901851e0e15f86468bdb120c007807d00ce042c01480ef01d2397c77292f7223e51d40e782ab095605343c0877b0f3e1f942f690650502410c84a94a9211a17842218019047117b608580e91dca03bc72f92f7039e05343c087ab21160e34007807d010a019c018945705b609642f2846b0f05007e057900b001e01f40428067021600c400f80ef01d2397c77292f728ae073c16d814d21161e043bd877f0f561eb43b787ff0bda41941c6825904a6179400c846b211e1374a4045ed801e1fbc12e85ec803f012c007807d00524bfc3bf803900ce007a3f7c00f010a042c14282812102410c1a98135264a148ca6e45ed810201f40429119296102be025800f00fa019c0148169015e3f3c08c8f4d007217b484880f3090646743bf94bd108517b60578fcf02323d340b4810b005250b4a7694290ef61dbc09985230fde17b484647ef8a46003c040808529a117b600780850062485422740af815e42442f680eb0fde397a40cc21f04a51fd626480b88fdf003c03e808528fe13e23c1c5e7211d17b60579091009605a408581d128521dfc3bd876f00ce17b4846803d08fe46722f6d095001e021401884c316a6113c7a68523269902be025816902160744a14877f015e03cc8e44493807a11ec8ce40af801e01f40338029036e397c84a94ef01724234263803d212203cc00fc4832339003e033810b0062003c08c81171f9e3e7c02580af201607440b4849321221fbc77280e50f06424c00f81031cbe00dc3fa908f0abe50a43bf919d08e617b484647f5815e402c00781191f9e124c84887832126007c0818e5f036e1fd43f78ee5022e3e7c085803128de03948e447838fea02bc80587ef1dca03942499091001e045c7cf816902323f3c0e8804b00ce042c0188783211e42545a9908d16aa1dfca474783815e402c3f78ee501ca003c08b8f9f02d204647e781d10096019c08591a10efe2d543c1908c8feb02bc80587ef1dca03942499091001e045c7cf816902323f3c0e8804b00ce042c2448491091a423c849908d23422d543bf47ef8926424407e87ef1cbe51fca3a47ef801e045c7cf80af201605a408c8fcf03a203ac0db87ef0421007e012801f030e124404347ef8f06423401e800f022e3e7c057900b02d2012c03387910f261d545aa84712126061ca3347838926424400780310bdb2d4c84a4493815e402c00781171f3e04647e780670052120c0aa8e5f092600f484685ed01ee53ba2f6c493000e003c24180af201603cc08b8f9f02323f3c0e8802f1dca17b4847823109be1d943f6881908bd17b6249803d211a003c01884870bda113c2a290948bdb124c01e908d00ce003c08c8fcf022e3e7c057900b09060554a5f4493801e) (q (ReplayFast.packedGroup 6 0x141c24e859e845b0a6411654fb808600fc16754f9805a00c40d54ee783c23b9a894c65d22514ac637892b0a9ef078480b54f58e0647aaa79d32b040d0ade053865b056d53be7a78fd103763982a76cf691cf2070481354eb8cb620ba7c5cf8b03e63b3aa74cec703e63e12a72c1c7204d538e76881f31f1953760ee81e11d555366a6c8f8303e63b12a6cc1dd03c23aa2a6bcf1103e63a32a6ace0303e6389aa69c185261d0fc614d834107e20f32a68c645079913367a98fd50376399a25fc4bf099a191aa67c507299553367ed901d036e39b2a65c4990b3d531e9fc80b8a98b4e3404982d6a97f040405f54bd8c5618e42684437886e1152a5dc48f08a545ee016917aa96f10dc22754b58dde15f438454b3a0263d4c0da8fd4a95f3d7c7ed81bb1cd952ae02b84670069529e0818120a94b47ec17e549f84be00d2a2bd4570b4d32a62fe8ca8a173028404984d6a16f42e47af852b216d527616a947505f9526e283859ea9330b54a3a92a6a92b17bc31c843aa927014c0288208a9231b1c1e085aca91f0bfc8d383068c9f193c15b548d89a6135c022917ca9131c3c2838848a90f4ed442e916c8c531264314882f0fbe20a44195483812602f29c3c341270e046488392ed06e94e1e1a09387048e0204144814106e94e2e355938aa9031a0c2f8547f8542453a9dcc1a5277151e608b815ca8df128c2d551838d8e0d148c185aea3230d048c881a70a3245dc5a954638b5216ac2909459895200d228fc51f094e169a116c2410459515e3618646a887197ca1fc29b05a150ee33f8297063e197c17f837b05a14f2e14b865f0c8d4bbe33293cb25de0b52a1cc70d0cf20a54204882f0fb620a41df86a70b3d50be05383df1c914e8e05e8095274545ae8b59172a55f4dfc8d492aea71f0ce41e9938ea85b181c38247d182f21f4290dc71924353fce3638ff2a83b1acc9564b6982de2da2239c47328751f8631687e0988f013c62352d58cc24b5243ac6f710e94bc624092f0a50b121494253eba7d62f429bec07526f94d460b49350a52f045c94b52f58c3e4bd2109c03904254d5e19d9356a42b121490a4b5580a62d528abc17122ad08c60748230a2a703b48a9534981d24d229f4c0e927d126f623f89bca34305b48d04493894e124a162c26d058950360bb944292e700fc4b9534f82de4d3a9afc27326bd160e0c0858293770fcc4dd53f5831651c29e2c289285d26de0c389b6a5b309b496c53a589424f12219c1b708654b5e14392d6a5d303a497452e581ea4b92561c64b1585210e0b3884290771c4441d4831808220c29bcc0e7062a50e43db532b81224caa9bac183261d4c062439300a6e703dca2b5361891e50729adc6612749456e110915aa2ab121c8aa51438086450a43ac40510ea1cd29abc293080a0eda832c34520c94d4e0e08f54996f05cc65b52a9863e4aa2993c7df10ce1c8261bcc370b92301a992c741187d4c7e39f8c44a63b185c30e92f28c9319246218651187519263a08c3f0c9230ea0d8c28b03614c6614382448b0715a40af436d830a05141b6836a8aff15fc0328582a62f040c05f444788fe178405c911f09560aac223936104714c360ff91faa5ff1c0c2f952fb809605b43aa423984e6178410f823896d703ec06d8b6b0139033600a80cc85f70a8c17d809ca5f313840f980cea5e31384275528584fe05e43aa52418cbe1a5a90ac1792619477e0808120a39303ec91e51bf8206131c98451b583a62d3a88ec62b0c760b4288cc0fd01b5423e050809f0c8d4236081949aa0cb0d0c01a4da784424c5a62dc0fd09f1305627b85b70e852db642981a700692d560be91be8f8b0cec1ca87c5076d2d4e38c91b48967125c2594a61a4820cdc9424a5d8bba176c36186b70ade2956244846a8b8f171c52e8a550b8629822e3c5c7182a172c62d45c78ba2171c60c430580fe4bea17ec3050c760bf2334c5d90cd220f24ddd14f0dc618cc39847fd88460dd23f7c0c71d31030e06184d08eef0f6c4f745ed8bba114a2f2c0f923f516161928552892700b4018851f035616b2222c3d5077105fe215869682a703fc090c093223d034614a84fc8197482c65140c38cca447c26940678cfa17ba00fd19d103a161a007c00f010a020400f855502fe007c222801f0aaa054a00fc0cb211e0484061801f1f3e045c7a68039023e3f3c007808500ce042c01880d12126124c84685850bca0a24140908120ca1c1c02691df263a52343a884ab212a1d74a5745e5892642342c280d12126032c84781210186007c7cf81171e9a00e408f8fcf001e021403380312086179498e948d095642542658e5f295a1d7c3b8875522ae0134840828520c91796249908d0b0a034484980cb211e0484061801f1f3e045c7a6810b196d161600f8f9f022e3d3408f8fcf001e01f401481bb29e5124e2c2801f1f3e124c0ac80d12126045c7a6852b0196423c09080c3023e3f3c007810b0512420438385e48b0b007c7cf80d12126045c7a6800f208617842c2828521020dc4383835316d917968ef81b50bc91616007828d2086178400f8f9f0926056408b8f4d023e3f3c2c28429201606d44dd4585803e3e7c08f8fcf03ae07bc88e900a892700c400780850196538a068c0cb01a2423a0b0c0312999048600f8f9f001e02140188485299d034600f8f9f001e) (ReplayFast.packedGroup 6 0x64487b43b18e861b4429186170a2e18744f58b97174e0f74abd85050afa1bbc403886110b61fe4878910f0762562230ec6170c3a187e50c8c6707ba186230ec6f10a46185c28b86d10c3e170486e861d0afa19dc606461f86764aec37886170bb61b44ad6861d2ac2187c33c88490a0a2c2a30bc6d10c2e27ac5d3957b0dd6216c87891730cee2e3230bc67d0bb61c5c36885230de20cec30b8a1907ba55ec42d910f076e0ee41478191225217048a846178676187430b867722c627fc42d83dd2b1918768b995bb10da187492655bba2e621d443683dd2b731d24ab155b7ab5e2f72adacbcd17c656c62e78bc0aa6f2e0437886d12a6e2f6cad8873f0bfa2f72ad8cbe117c61c743288bd8aa6f4d1c5f1953710b643c48b98677178156be2fe8bdaab431c2cad055a38da2568aad6c5230a2e1b4455995af15822acc2828848aa2f446c17f54218bfa4d1c5cf4bd597aa1b4429185bd1bc656b4ad885072a2e1bc442587d9104e2184ada942117c22124abe873f17c550860cb9420ab6b285c424957d2b671cfc50c5421a8420efaad8d5ad0a4616f463d8bd1141a2e6495d83dd156a430c1fb841d16b20e7485955ad8da256c4a8b833b2ab21cfcad65517974a27aca8b8b80ab632f4419d8b98ab5f15f46ef52bb85260f6c95d91a9076d56b619d95ab97ba17f49a38bdaab5328940a183490791569e388829329d5569625185b5224153ae24b94eaab4714142be8ddf109552660c89150a74f19fc8959498a5d7069442e93a690931c2c424884b10da218497546f9902a1be41be94b4ab4344049c9d39310b5567e84781b2ab3b024ca51559b8496440aaccc41322e555963309564ab2f0f541ec8a8ea5e7102433c829525e556560cf8034ab27423c0d555918326102ca08917290271b44282857d0eb2204a334c73d193917a693386392241138e43687d7271d127e6338a6d0ba2309224dc49d0cd10ec629683b1205a108c86043b38c760b5219fc65f05a50cf633885d9081220e41d9833f067a20bc24f849b09c61d142f487a504e6094a975d2eb22c5516628f94590b4d563e42d958da1e2443c9cc558ba2c61c8432c8a8f07c62712ac4d1730c420eeaac3c65f05a920f62ec883c8bd319c42f447d587b60a4c32c87d4ab0b171452d5583864a10b2a8bc3dd2a2d56060cb8a188c3720943a4861b293547568ea8720aaff1b445af8c5f025e5402a25c573289615e2643c607190d55f68b1957d0c962f72abed1630e42192c1ee8a12aaf70f743905579894644826e7c6d10a0a15f43778dcf10954aee1ed92ba908b0f5c422557789d24342abad4b52ae717f462f4c758bfa31d453285cb18392b0e5619162aae31abc8a18372aadb55b45a1556f8c8a129c25487e3006955b65b084e9168d549e05e9483012e16b2a68c1a522a1522e38086c8a8f327dc21f8a0e86c30d8436450bb834a53442bb474b97fe323c50c874b16cd149ea9390f68a4b43046e385230d920cd435485250a4e42ec7b0948b28d615d2414c17b28f112de0c894cf10522024a4185230cb6029cab68e890a5612daab6ca2529063892ab5c6bb0e7155a69cb8860aa2f1c84a8b885aaacf174c62b5499863e5262ab2c5b50e611aa638686a8a80f19e48b95403a806174ca035403a806296aab1ca1724ba283aab0c7170cfe44aaaafc7d92abd1aa697a86a910961f7caafc86f27314bd631292f485e30304178555da91221b2aadd55b182f55742ea85cd182d557663e85cb18494c9e10482050132036a422d327108943d624e90f4aab729b452f85c914a5466633f9198aab32f445f195578b922f02aaad2071945554e04580e301594f2e33f93caaaa3123c2cc554d8b325532aa7c6b10af155362b985710a3611aaaa5c98f2a9325a4aa3c5c9129555160d481a722ed550e38a8685225555062fe8b9eaa7f2d949588ba4aa7b0f0c323518b8e02462a969c079008a00fc0398bc925a54a1e2be9286aa77458c92e95398cae2fd2a9bcbe124ba2f62a9ac507104a1d24a67859f0c362ff2963c10d02ce4b1aa83d08f2a0d38be0e38e2eaa6752ac2f7553187ea497a9c9c6f1272554be85d90c108af123c22b552d8e024a6aa80c5052a0154ae25184d6a3d7093c8f552ab8bb24aaaa94d3f9017914be42d8823299e141c43087f910c6202429784b6aa4f460ca92c63d0d91186619d86d70c31460e1a19182aa47419436446f98dae1c2c28286f88c33141430c548184be5202221c5e1088554862418754aa3f06ec722551d825e3dbaa8dc1a5079548e632b867b247119a633d882e876b208c325870b29fa12741da86688c331bf430c5519832e53f2a8bd10f1046141c0cb86268a5b06d429655158c8a0b4a3d4c2530f521dfa9cbc6f1066e4e5a176c25105d9098e1108262a397472c10852c7a58e052aa82c12f2a091be62ec86f8823b04740a151ef806200cc8f744b389d212caa89c4a9094e419401a824106e5544628c86c8907b19cc41e46278b3e189c1dd54b58da252d2a87c00f036a07047e78e5f2a1b024c0d9550ba04207047b1550980520502a83c127036554167ed8a251ebd527614b949d2932456c168452f837614ba37cc6f9109508b61a1822caa071a0437f85f0aa0315f429654ff8e22209c416884b0fbe18941df53978da24e5a227c48f089d4d763aa935ca9fb))))) (q (q (q (ReplayFast.packedGroup 6 0x170489050f3867a148c2e0870d0de21b4487995452ad2448420795590c8a10dc43683cb21ae1d2451294792a3a5502aa2c5230b820cf428c914f0c8a169a879d3c9279a53448cd82a1245a0c9433f82ff0606069c35d91fb00fa01cca9990f2a1bb1c343a186f1067a1b4432e84a321ba0f441f5842123d655a4aac886f10da1d243908c8d16ca175c1ce9396a3d71c64150867f241e0bfc8cc85df0bb61b14132916d00ee551286ec4a30cba1c34378833d21ba4efcab4840f2ab221bc43687c70e92558cab98c8d16ca17dc1ce8337192a0e3c38191eaaae74a24ab7d25d16b955a64e88b1b16262b64ab785d7073a0f8cab453bf8e3248b43629198a1bb0cf49e493cd094615dc37885232516496c1a0914f079218ec0d393870d564efcaac886d0e92558cab9953321ba497495e8ab6aae7262492e8970aadf2c6c92e8b12aab3103ca03554196ca47b45a143bf992231845b0812f0bb2204a1d8c73d191d0cf61d883bf067a1cf4334c607191d13f6331949e87630efc1d8866906790efe27e83bf1aeb35d45cc5537941a2f562e489fe89fb2f5419d9537080a4fb4303886d0cd60efc37583b10da231cca44862509fa065ca10553787620efc63b952f8b92307a1dfc3bf2a5e2e72271c4e327d9484e9098b96a5431464950552f87620efc3038ba0a5eb1ac42d344b989ce12e21dfc3bf17aa4bd41ea83b128414bd61ce840506761bac388955f25ea4e5a1dfc3b10a4a0efca1953578cc6527c5894975991217dc648461787b24d5a292cb610c0e2d721dfcbd5080a0cec37583b10e220cf438985230dc60fe4ab285252932198ca10949f077e145c6ef861727da181c43795a318b9185e19d86eb0e22318458b8813052a19e497981bd09f90efe2ed840506761c0c28c86c906860d14a9793ed0c0e21b44ba8b130fae55bc14a8617077d54be4c18b172ade0a5433c861709f9527e18d949c8a4b0cf437183f92aca2f54149840506761bac1d8833d0e261b44a1083d90d5221d428185050cd631843818524a9332aeca40c607156d1496202852305260f6443a85250cd615ec6448bf9087e54baa10ca1327fb181c5075395852621d295dc2510fb21f1c1c7474b8e962b02926c5c51565315e283850518ad377e29185170bae377c2be8c5ca30f055c10c9326a25700bc0d54dfd89d22f025eac33d0e822f743038bd8962b555c5e843b58baa2f021d8c741067b1b441d89187067a2f5458a8ba517321cfc5d0864b22c6216c9a38b9f076a2e3258ac3b1230e44ac58a8c9b0e3a4d1c5ea4b158762461c8958bd5067a4d1c58a952d0a46145c19d86f10e221b449268861241614142be884b0b7a37f2895c73f17ab0cf45ea8dcf97322e9c6bac5c917192f5619e86d10de210146518c7d2256141c19d871110c2216c42588230c465604a4d433d97aa0cf4296c73f28422e8219ecbd5067a1cfc2968c9b268e1c72296d3470da21c4419d873f0de2148c28b924d10c2216c3fc910f23ae0f7490585050afa373c42584230c4a35d42968800a49b1b44abd91d697ab0cf45ea8b97174e484e2e78b8c97ab0cf42028ca318ce10143688bd5225755ec50c4bd58a0a101419d86f10e221b44430884b0bae323a19ec33d174a10142008ca32a5a2c6a19ec33d2a5a499c39f8681249a2c562008849962e0cfe2fe8b14867b148c19e88491226245c5d38ba10812102c5728a4b067e5502424c33d0a46100c202840114da327458e88490bfa325a424c993131e0cfe3818683272a119ca409111100d0cf63688523067e244c48b8ba70dd610242058ae514960c9433f8bd5173e1764338880713d60644a0283dd2af6218c42d910f067a2e242e09121171a18c432295a706060bfc54c947524250cf62048ae50cfe244448a87170e2244a4895828f15320ef432c833d17190cfe2018405080229b458e8523131e264c5ea867f064a1c5c368880710922864a0283dd2af6216c8878801051e0a4c894830305fe2b04a3a911b067d2f561928bd4a30f461c39f95aaa30f2f8c8c38bcdab622f328c3cbe32ab22e041d8840f15ea104452689310a46461c5ee8807033e068cad787030d064e54a4094aaa30f0ec45c08411149a103c57a8931126a148c19286f317ab19fc28c85db272a119c5ea85c10b4e454432284a9033e527c17f4bd58cfe1c5c251912921ee027c14f95948de72f6c2fb8bd88c3f51d416943b1aa6e2f5436883b10c3e1cfc3799187249b55045d05187a3ae461c1ee8619241755cc63051d79436284a379c5192a5a499c31c85af03221bcc5d289eb17422b9432591d68de71bcc8c3cc9b0e3b17f464a46f3867655f442d910f077220ec1ee89d08c3f0ec438886d10a46461c378833b0de6145c30f8ca318ca482c64a461f8c3e0cec37887110da249341ee8619263a1c7462f524d8a46145c5028a112417568c9fe5187974a27ac5d38b9f230e55ea379c3b10de6437664a85f719191bce19d86d10a461bcc50c83dd2af6216c88783b910930644403d0f722a2128c2e046f386761bc436886f307ba563cabd46f38762284437995b910d90ec69a3874307622e9465186f124162e9419d8523100e2ff42e08de3184619dc8b9887110da569c3eb8abf0cbe0cb4a4c883b07722c6c1e8949c900f19f42ed8717094644a4147861709fa187633b8c228c2f) (ReplayFast.packedGroup 6 0xcd492d910b05364f3439e86f10a4616f49a3929b0e7218ac1bf81a1077e0e2ca628495064e4c6a24ac2d5017201f403d821b10250e2e31587e30c721b1c1c5832b0856461ca499165006a112489b843a871718ac88e82d5016a0e2a1dfc70b0da2315c8eb83bf0c96458c43087f9255655fa1c5d1870d764f14124842d010a07e4aa6437d8c560df21bfcc7518ee299c2e58c1e86fb4ce426c848d09fd031e19e82ed24b6442c08e873d0a461ebcad480c7142e2d945358c23025e0df406f861b1635031e08e833d05da4ab435d87af22161cfc92d93472536037c5328b6114262c5c60f8a6707c61034063437d8f5e4f2492d829b0d0a0c6ca4792a706f64bdc16742ed8da21fbc19e811d0e7a0bb429195a90b7a19a4ac5885b10c24f341c58c57141e1cfc1be837f032212521bfc5230a2e208c40a870b023a1bc4368949b0c464d1c958875904d221445ab837f0afa41fa1bec70b16b20df455a4669957e2d9450b812f07be3da21c5c11d0e020cf493287ef023a0bb439f8191071512de31d873885db0cf408e82ed092b0f2c1e4863b2ad50bb619e811d0e7a069450784b7092a1d3419e81a50fde0474368958b10c621843da8815268e21441ce8ad9151e2d845af866905d912de19e874d0a461fbcad493cd023a499c340824b096e29962fe8c86941f0cf48ca811c90a352d4aba8c60904b18ec8c54495892a2c6a3f7c11d067a453c31d834107924f3429187390d564e1a3a6c73f02390e2e08e86d10e164d1c561886110b6208c1c585072936188c95893128df3181c639466990c2482c20686f914c9125608e873d14d61034632411d823a12543a086691939186e20687ee8a4b01ec1994495892a04742928663067a0fbc3a0941d0e624ab419a910b05364f34291874d0c3616eca6281a5278a092414392770859186e0c886f10da25594412861b2ab22c342e48b048c371b4443686070c3631ca412cb1718ee556430d886c8e9b4ab41a4910b05360fbc9e684fd06365594977917901660dec9e281ad05fa07ec2164525823a1254292461b904a141c2cf86232911149619e87410a460fbcad48525067a4f3412584b70c36181c589461b881e181c5078b5d0c362ada292c33d07de4f3412587410a46466c9168191144a1acc19a84b70a4a1d3420890dd034a0e2ca4086d110a2533c3038827141e2d743e0812f073a0f7c1ac48518c0e2fd23a6d565071617243038c1a8a4b0cf4291919b144a508429294990c3704bc1ef8f60896f2d8455d8a132206322224ac33d023a0fbc9e685230dc6496c1a0938707910e2e639860718ed0df61f091011ba64e4a08ec11d0a0e1c3c2cd86f1067a1b442918495194612dc2de8a191bbe496c1f58ac1279a0f9495e90c31ba62184425837d071642ac83b83a704c112de24a833d2516377a24ac11d0c3612542cd85230b7a141c38786f10da212dcab4840f2ab2378c437886d25621d24ab744b796ca2c6c64683372ab2175caae4495823a0cf4150861b0e860c9433f849506060bfca3a837b107e12dc2cd85230b7a0cf415086f1083a108c3a6819122da0cd44288b65142e0e74a6648518a0e1c3c36885c92a76218442585d718351d3628386d12a0a216c41194cf0b3e2ff45548b430c46568225bc59b0a4616f419e86d1233648b40c880990d761b1c1a49535035a21440ff81fb085a0e5ca2594b50a2e493450284b717e1125608e859b067a0a8430d85070e321b44192867f0cba552c181920f05fe47ac1f69287092a465c8b6449585421c3c38c8191013206748bb8647092a45f42cf825f104e1d34432958b194e54fa943c11d0b36556a8f5c2a10cfe0c94907865d245a468c9df461b823a1bc419e86d125160fac1a083c90322166caaa85c90c362c144369558a34b19ac33b8c1ea1e7062410e50dd94ce43063038a62818f031c77a4c6594d6148c28b918d250e319285bc05300a208026efc6d1194628645b3839d066e4a2409783e325862182409c3ab08591d2e2cc8574823b1bc419e86d10a4643cc86e8517023a1d2c6518c8f18ce286438585d70ca214142be916314c221845b388151096496c1f594b506fa2b041f290c08e971d2c38686f10da255a420795591bbe21bc43687492ac655cc63285052a7d1d2e19e83eb06820f240d29402823b43743a1833d25160c948f5811d0e960fb4a1d411d8a460cf419291eb0b820a8433f82ff049e4a2c373920f0a2e1c64409841d28f246948b686bb06920d1ca48811d0952129c21b8035216e0e7447c547983220694a8288612a3a0cdca3c55058a46170436895412ac60e74a8251eb8cba128c8f548138e1a0cf415083250cfe0bfc127928b0de21c643688523233648b40d28a25066a1b1489485c12a3a2184aa095632a7604bc6328d231025547637887c7102a51e41ce94b5071e104452d547996ae174c52150f38de20cf463d8c7d18e628342eb925d10c2216c87990f116b255649458b0ca1bb0cf4368852321ba328c4c78c8f1432175c328916310c243cc5b3925b07d60d048a793cd27920f2431d85f7034e4e1c64b86ab2a6543ce385839d07c64e5a86ec7430de20cf436885230e1a43742e090f307d61074a3c9569081e5564859886d073a1d24aa054798e86437487984210a46170419e94d1054219fc18194790c62484434b54798a46)) (q (ReplayFast.packedGroup 6 0x2fec21f8b090ca21b8c36586b1142a17041f292bd014e39e4863852f290610dc9f846f98e0a2fec58486510e16175c36583eb07ee2bec5ef8abd10c60a4c37c8c2095f70f4438f4aed95da101457d482f90da1d244178b0897cf1cfc24d4bc7a3ea41525dac4051745126e24d8733254129de2fa8a7696570fac9d04b098dc6327a417d25d0e09126e3718c9f1656126c63c8c99105e1c149a38b08905f1c1492e88630ca21c2c2eb86ab093a19b4417828f2536495458c829517bd126e5958c830dca3154382925d10c6126c5f6885b104630aca8c8a2c89371c14328870b0bae1acc94583eb078e2cc4147849b18552cae95087050d621aac9a3929b0e7218ec31c92550b5e064492e885b221e2f1c5f38b2b10762ed25e3c705172717d46494b098bea30a2382c70519152abe37b86688e0b031c3728b9325862c2462686cb0e0a313c1ac9189178e21b43a4925b25322aba382c0c70dca1cfc62480c70dca4d1c38252ef8cfe41fa961c6e5018e2e4c96292c3189d4b16355929aa5870d649458bc6a577128c2d752b189aa1702950c6e30e8512de25b9254a50f0fac1e4526b8cba439a932c67f195b0c9434b4c4d8dc632b437280c718990c8e04c8322a4c3122c236524d813206aa905c32d2b0d47ae1fd939ea3af14dc26d51a5805600bc0d951998efa1e9c99e5197811603228cac2c723bd168e36481270b4606ca8c9c2c326c5461e247804500a203ec0d85179830644c28b2c34922d90476251811ca2c700a403d813ea26f1a3c9fc51298cba4adc36291a321cd445608680b0a2071b14ab850e78e32466236bc6d72af5110e23f8442a1bb0704a72507f8e2e44a2725c0e925e1378e07492f88db701b49be457d8e2e15f22f1c6db0bc5377e11293c49ba701349b54a618db2298252cc31b14b1348e33190ee996f17dc6554ca7a64e03ec1044a9587aa0f6454a4c9586764aec5614a3f892213e2413c403080228fa312c827105a212c3ef862507792b4e1e98ad29913089c1344c878bb619f434b93f9065a4f5263dc66118ad31d612182d08e9f1d3c87e4c7380fe4982632d483017a12a487b4c5787f24ca25ead1a915852d8619d840324d52d7e2008adc9697048c0ad4ac38676392a548c10d25892a2e21a845090e31aec2b946f98cee53aa30bc4f3010d0d6630b873306b2194e34487428c3b05b4a2044e38dca15242a6844d152111160cb844486b3187427183dd142618741ac84e307ba2f521accb4b0c3a138c1ee8ac30d9a0d643788a0d138a0cb432f865313a20a5c16882970cbe1c5c50793a70bb6446a329d55901a221b40c8874921da47b44fb461d9696185c64d861d0c2e166c903461d8c2e32343788617151631ec55f851306b2187425185b10b4d1876202865f0c3a175c438832d17fa194c37c949d16351be637c84971845187630e917296bb11442a84a8b8c2e285c1ec8a8a9697031c30b8c4314060f742714ac387b6138a3ebc63909b11be63888679052a20ba176c6cf06760e7411a938f07a60bb43ec46178c2e4ff45ae46178df210145ae93ed10da1f5c5618359032e185c068860726b64d5c55b46f996ba2d2c37c4b5d96ba1d04a974b5d96961d0463b4b4b86b22b0c5a2c5b3168743bc31890e695b740bc0e28e7e95872b0c063860718752b0e0639324957751d41014ab1891e1542548c13d010d2a3621e855094b30a5c168438f9812175452c435986b20f441c784e316ca0f441fb8abf15170a4c30e8874941f0a5c33f831f05fd207e38191548da315c42b986ab0e0645542a744e38de21b34334438f8da60e3a1c8c5b328e50d661ac86d30da10d661fc83fb07a20d641c7840506761d041c8829309c50e4654689bf1522065ca0893ec86b30f44378840506761aa4281955f102a1f041c885b30dc21b441ce83590e1204ac8c946d187f20fec1e8874109c60a4c54744e390ea19ac368439187a20fe41fd80c7141e0fec1e8840506761bc4aaf87c1018e0e741ab8741080a0e44557860715610e46271823518910e3e1e886f1080a0cec354955f102a1f1c3e092f3018e0e741ac83570e120e441c78273021a059c2428557043e160465b881f102e1eac3bc8255029a19c4ac84a0f968a283c5454aa9a9fe167a508c1972995283e149867710e91b4633b8b4a8cd30cec202931d0e3e19a4368485187aa2b6a409c07d29911fe638184650add1fbe381867d08ca17ba068c67901a10bbe18582ee8e9b01ec8c346d1a63a45aa334c85b0c42443c39a461b852a0cf22bec5db254114b627489fe892b46948b943bf8baa27fa1c5c86d0e9249721bfd31d22d6188419ed115076d0bb63e08356823b197496940c7818e04745d287411742181c5ce411d818e14b40638ba71aea1bac063891712260cf4368811d166e27ac1f1812f0e4221843fc82ed172e4bac52585d517190bb63689500823b4a2c92d83eb06822b9454c83c913d619e432c83e5034a45ac2098a4a818f047439e80c705da32542fe873f19350bb69a3811c818f04749a3833d0e7e1c2c06383ed07d60f44368958b10c20bb43e086d1073a0cdc9cb83590bb204bc50842ed96be17f45b040c7867a047439e86d10a460bb4885925b0322031c1bf8c7b16ca1c3c28395a90b7a285c0978d232a7e209ca7e8c2286ff031c08e833d05da4ab435d873f0692) (q (ReplayFast.packedGroup 6 0x2f7c24d86208d031b8c42d4621994205245ef8bb5194205245ef86810c422e8c39a87df10ce1c8a340cca10d02216c8788ae122e51a6635086990d3a43fa34cd1730d321a82340ca1502924e045ef464f82922f7c3408c9f0936193a3d9cac31745193e3278c990d02327c32593908d031cf4650814917be2ed439e8ca10c9e32644398ae122e9199e37b93988c9f1d0464f873f194221cc3ee814917be2e8c19d86f7080a126c9cc46238f62218c391452f852e1a020a4c1490a5e4a443d98b63029214bc8cd8b191746324c128936504d2188c3338abd0c9e41ca41bc38b1b4e098414283728f67322c0a4852f0c46199c55e83c907961aec1a0863b279e2d8c11a90550c9f0f7c50a459b868e0a948b6452f87d62d8c1f78c9f0cce2af4880885b21e2218c3d88a1507a2052431187b316321084211859b19321cfc2978ca08b370a44185864f0b363f423d9c149054245b419a8ba307d62d8c1f78c9f0cce2af488088610f8e188c21087b30e861a1417f824f106e29a48b3926718c520de0a482a122da0cd45d183eb16c60fbc64f86d917251ece211842102920a848b6833517460fac5b183ef193e199c55e910110c21f1c3118987130a19fc39f82ff1942093c37b8395028e217410288688b3706dc80642ef848e0dca0a4c1491942166c63c81a51729052639f8149106e2d8c39e8c9f163232642cd8c79034a29a43118667157a308417787b3220120de2cd8c79142a199c55e873d193e0f940d28a690c4649541f5863b24ce2e8c8c6939b18c50526945859b18f254b46318685054228540d28a690c46199c55e8b6307be2e8c8c681491f5a108418182ff26564d8c631859b18f2069453486230cce2af45d1918d029238ac7d082af1f25166e57d8ca10b3606443338abd0e7a327c41b83eb16c64404431885b10461cf464f8667157a19643878a61171520de39e8c9f0cce2af450a83e50c46261c4c293cd218616f45c7883706824a2c92a8ba3163249648928c9304d249d25c7c38b106f322c9e686230cce2af45b1824b07c208d482a46238c462d8c9458b19106e2e3c53448378c462d8c9458b1924aa18ec1a08b2b18f22e8c2078ca12316318c3d7c5c31841188e3118a690f5e32842088ba28f5f308439f8bcb0c4629a45d1840d16321a143d782ff060e523c04c842107951ebe333824f0c4629a43d78c9f19322e8c2068b190cda1b6455e83e10cb24a6c37487010dfe318c6499169275220da5e5c62314d20a8458c8b8f881a2e8a311c7af193e1b64311833517462e3c6508b930cce440455e4b93930e26149dd8c790cce2af464f86590e16218c4308a6125264d1c6494b8f8c4630844c38985171e172463c4b8f834a2172581c4a70875188e4c389850c464edc63c462397461ebc64f8667157a440443186590e16188c5848a618a12318c351952d163243d46104623866e1ebc64f8667157a285488088610db21c2c9498c930c461bdc9a38ca08c471c2c3338abd2202218436c83372526324c42d88230cb2298431193470b3e32840c8840f256e2c623d7c73d19421ebc58c840f17451ebe1f793cd0cce2af4150947f16c628541ef87af17f64e8c0538b63157a322c12582351c911ebe50a8b630cce2af49ad8c410f5e566c645486994d2173463c47af8286289496546818d0a21a2333cc8b07da1a043d78c790cce2c22340ca690cce2e3c65046678cce4ab435d873f0e7a327c5d1925b16c628541f1868114d22fec64c8c2109ee13a485f840d25362c62340cbfb0e7a327c50a925b16c60f8c39f8c990f5e16fc61084f72aed199e50a8987130a497c35986c523462e8c89a866719421cfc3408b931931199e3338b030dee496c5b186dd2aca1ebc64f8a690ca20f8c208916a972b29a45c7c5d518412e2e2cf849d18412dfe049803496132bec6504b0398f22bee2e48c2095c31bdc5d14a9b8e2e544221bc4370e3d1d6619d870b0eb2444a382c20501320822372c38b008601041bb436d87160dcc1b68378886f46a41de438b886e031c1c5400d84ea0c343dd879b0eaa003411b438b87161b94382873f187d1c1621b86070e09291e32f92a88e4b088c154467b893a19ec392438f87d60f321c5c38b0dca0e3c62245e583f6179251cc42706e120bea858e708dc743c48c446cb8cb2103c1f2916a87170e2c1c7c0c7086d0e2e1c586e515361b2c1c78af30e091b2e57086e5160d0e2e1c78ae1086e1b9435986e30d9610dc37587050dca1acc33c838b231245cc204882e8dc70e3c57087050dca1b8c5238a3915e70e2c8c446e3886e0e3c57086eb0e0a1b942ea8b03071619e4acc438f886e1b8c37286b3172a0d645e58af318722cac1c74af38dc61b942e48c0895e32f141ac8b9095c310dc9458ae106b21b945c84ae18dca2f1254dcb8f0b922e2a417cb2b16fd1be615c80ed05691b2e5958af306b22b82334c6770cf22bc225cc3d91535101e14988008777101c1dd443797ce328458486cb086e2af45d186f709724a2c5ef85e387b619a225cc82f15f5126e1ee8a14886f126c21b882f0d5e30842e48c792ac22bea21bc7051612194424d86e50d9631045fd843f0df210dc1968c2b0e3e218c8f488090bc608bc420911d014a12e49204c2b905e2c2450a83dd17be4a2c57dcb190a5f46245d144378df22af43728c410e0a) (ReplayFast.packedGroup 6 0x1eec6a88d3702161df499881d1029a376c2aa846c888b2ebc4748a2f07ee2b7419b89d707da2bfc4f38b331646194436a83d10d6e1b0c36286af0e3e216c887844507722c440c886f4945f2b3c5d78a2f15ba27d46c24a2f975e2a144f38b331646194436a88e907a228ba567cbaf150a279c5998b230ca21b5447483d10bbe092c517c3eb15fe0cec149833c93cf23a41fc89e693eb2c8c11a8a8493cf177c001824b1b0a1d045b18ace91d3371c4748baf0d8a32d48af922d13ea2df45a083dd13cd27d64fa83e307aa2fba4faca2f07ae27d28afcb3315ba0f8c4eb4c558d8a2b4c9168a8513a20f7c56e4ad398aa2fbc5698b7c91d32ebc56586c50d5e0dcc47487e18fc228648af83d91581457e58e86c5245a2f8a892cd2f0bce34ea889c6350c7e0bfa3f0c5db0d5e2b2c3628373223618d431f800304862cb43f083cd05fe2ccc57f83dd13ad2cb618d832d165923a62ed911b0c6a18fc2ef806f00a223a4123831b060143fe9fb8d60a1eb08d46c0459d8b3a1b8a5d7c5db0bbe0b6c1348baf0bb6325a6cbc63f0d8a10841e34cb58e8232c25d7c2511b2d2b2e64c8baf196a43d42008acb1b2d43d631a84270c7e326417f85db218f2ca459190bf8bee2cc265ac6c5083a18fc1e38cb38bb62f945ed85f717d92b2e5d786c5083a18fc1e38635084e326417f85db1966416c6e38cb10bb618d4213863f19320bfc362841d078e32cc5d7905b1b520b8c67b82511f4218b43a08cb507b62b2c9b982d4975f176c5d78bb30bee2ee282dc4011f4132ce31a84270c7e326417f85db16522c8c2fb8cb29f432f6c1288afe965b176c5948b2d0bea2c8a659ccb3177209445984cb7995637c2654cca91ae132c65b185db087e32dc6584f93890a120c6fb4d198bba506a655c5e71b3932a62f38d60994311fc2428dec993f361c6298d989933176c2ef93da992b176c2ee846a992736342958d0a934f2de495b4925924a269c12888e899170d9ca0b4b79833a06848bb4b7596ea36c2567ccab159e2de25afcb5f16812e1e5dd8b3907ae2e1a61ccc39172b07040db8d06958b176c5ca8ac498f3177c1434ba38bc22e8a631cd63055a35a262ad1dd07c20f6c5a04c4f998e358c1578d5e989b091c1b282d49893351c6a582af198931066af8d67069e35a261cd15f1a1130ae6d98d8f055e3382610cda31b020abc6684c0984ee09ec6bf4bfb887a153a5f3cd851b720d4c68c4bdf898a11425e5c5db0bba159c2364bb58a7e2dba5d1c2af19b12e5656885f715952e4ea158d5e971f0fdc1234b8b81ee021a5bdc33907ae0d5a5bacd0f0a5636aa5b1c5db16c52dbe24785ec96c72d8c30385f519652d8e2ed8ca9195d0b0e2ef82c3050f0a1c12347d38fa6358a567c235159d2cae6c785e11bdd2c6631e86c30c5a1774357848d091e135c2a68454961300449a749f9823e27e257dc35106a6416a570cc73157b124427f4a6994d210fa516c5b121da128c32e84d109b213d40904a2796f62dbc2fb8b74944328b451085f7144d29a60638c4494c312442cc4a15892246c24c3c0c702912566063895890e7225c1ef890690d30f841f28882907314442c7480b835e06ac289802b28b11ece38085190e451ebe038806d0b2d1d6628f911128c50586245816126211cd61a08b2a8e47014c02b85788dff0c6c16946e9818e10fa1aec05706b91b7e322863325a51b5e07c86a9902610b234ec341250d19ee1f795650d660f1a339c6630e6119b68618e7f038e3dba327d0c71ed214ac8694621a2aa15c2066c0690eaa20143b280cd08bd187e1ed82930812186633c86988bb3070473745b581ae48f494744b38cc647aa21fc49b193e052439e8ca0829305245ef8bb50cf631e421f84b323ee3102259c49b193e10fc33d8c790b6a12cc36f85d8896719ec63c849b193e10fc2da84b30bb331ec5b144b38cf631e424d8c9f087e12ccab283d10bb232840a48bdf06721aa4ad28c62896719ec63c843f0946126c64f85b525e910fe21f8c9909361eba21fcbfb0c9a126c64f867b18f2193c4058619157a198c1fd939f188210fc2598c208c331764650866b142a05245ef829307b21a722ecc49b0e691416244846c8937186455e8659142a05245ef83dd0e46126c58c814917be28541ee87b28937186455e865902922f7c149849b142a0f7433d8c790e224a6ca9693470dd2318c5d18c930bb2187c38f875910c614146108c410ce647dca758bfa8c3f1b546454619893628540a48bdf07ba188430c872310c620e436b8b19052e4a6c37f852f223619b432f91ab063e187a336c52f049e4a6c37f8c932a5a318c3748c990cda45a461046d7942a05245ef83dd0c421ecc3914619893628540a48bdf07ba19ec63c86190d0a2c648fb8c410f661b5a30cc49b0cf631e430c8b192a861adc94d46198cf631e424d8a1502922f7c1ee91f71746499c62084010c32318a3d9c85b221e1eca415c38b0e2e18f425495228deb1c5ca9285ae8a4f0e2c38b85190e02149a354c5050dea1aa23eec6fb19291ebe3a08c9e8cf719ec58445078a0e494a33dc67b0e6b1cf464f466d8cda3082371c5d70ca220ac8fc467b89362854645814917be175c32886d50f5e3084631867b2a5a2c621ddc295077510fe21f8c8a8d43219c92e469d90ea2e8a24dc49b0c431944645449b8292)))) (q (q (ReplayFast.packedGroup 6 0x49846f448c9809a09cc3a8461799f2073c3729197264204c2002cd1b134e366436285db0d5e0e5c002860304a2361c1bb835313c1094e0fe8dd90b3a33e2002c00502ea2422002c2531a720014484425380a6094c020811722ee239447492970c2e232467c80e5121310ac6b748c9812207f466c80eb1add185e94b81cf00a6010408b9177011209c4026861708da024406a81fd1aa633644648d6f036e467a30bcdd9049e013431a863f19f20c1c30b88c9250523a6238945d020e239e34a84fe84a70e5c301825311cb0e0c6ec483188e2328423c87e1979637a2301c6c50d5e0b0c1ba8c4a84a7346c0b882711b0e087c1a982530eb61f241cf425981224f52002c259071209c4026839f074600146c3945f043e0d3c1298dc90f56180c07280eb01e233e466c8dab0f4f024405b46038bb61d4c301860d175109661c487c90ef21d6c3f0801703ba052a002c38904e201342ef839f07460d34625824b1b560aac078830d0f761e9c3f08259000a180c3aa4827858631e46e482ab038a02a23f0c2710712094a372c6350c7e1b9418389a706051b9667c8dd90b3a022c07181cf0c2e1d943d380170bb6177c1348d990dca34e408a810d071a354c68d825304e209b46dd88311b0d1b9667c8dd90b3a022c07181cf0c2e1d8c3c687650f4e042c05280530dca354c90b810f0082346a372cdd903f235bc2ed85df04d2366400b81cf0dca0e0c4e88dbb038a10746e446e584a6018c10a459d8bb6177c16d82eb0b39185e2ed85df01924f5c16d859d84d23662262c0e501e233c21cdc5f7087d0e660ec8ce885d3275c16fc1d103a6339a006c5db0bbe0e6c2628617001a0b7c2ce826500ee0e6465942df898a0b6c16f82e9196a0f4462a400d8c2e131416f839b05d22e9c0068acb0c6a18fc362824f071a0e0c1838acf1a6607fc8b64617898a0b7c1748cb5174e003456586350c7e0eb45698617049e0e0c17f84211b6d185e1cd82e9196a0b7c1d68acb001a2e9c569859d134e18d4262863f06060ffc2168db703fa0e1469a459d898a18d431f87e105fd13162ef82e905be092c5d3800d0bb609a42ce8d7d098a0eb420089f516bd16762ef82e905be092c5d3800d15960e0c6c086e50bb624941cd8ba7001a18fc362905b04a245b44d28b78898b176c2ef826905d20b7c125839b174e0034565863f0d8a364c6be83851a5e014c262916d27c22de46868353121113165af859d046a2a9a16fc2e9174e003456586c50bb6177c95684c504d22d7c30b8aff1f42364c1c28d2f05be28846be834f0fc310846ca4617801a2e9c20084c50bb62ca40068ba70d8a4ab485f859d97ca100459144c585d218d431f862d0b3a0c6c95382d328ea323c174859d196218d43168697098a131c595439b801a2e9c1cd87e105d22b2c4728a45149e209c2ce8617001a0ba45d3839b11ca293c413859d0c6a18fc31688e691cb00345d3839b05d218d431f862d0806103457f859d11ca239e18d94c105a5239600682e907362e9c2018b4113ce2b3a3f0cbe5080629d21cdc39b191d1b964fa8adc873718fc36283c707da0ba42ed87e1144e2e9c0068383070a1b94206863f0d8a45b42ef82e9078e0fb4125839d135e26c45988ad1046a34b46be89f9134e0e6a3f0c5df05d2092c56585db1b02289c11a8ac48dcb177c17486c50c7e0f1c1f6824b174e2b2c5228a750c2f28cc11a8d81073a29e22cec6350c7e176c88d8c4b05fd0ba62ed85df11d209a45d3800d0c7e495430b86e5070a0e0c6978a211b220b7c59488e51646239c17488e90bb6177c134863f001a49545d386e507060e14697861700a6288416f87e11b290ba613d836f084634346b081710bf217d491442df9b2232e465a8ba7001a2b2c35b86c30d8a1abc200840d05be0ba41738bef17ca293c67781ff03fa352437a842d17ae0f442ce4a21974e00342ed8c79065a2cb42008bdb17ca17d45f546e591d2176c31f800d24aa2e9c2ef826915961b9230bc63f24aa23a4510861719612886565800d174e176c2ef82690dcb364c82d90c68c2f1abc56586c506e60fdc1bb85db0bbe23a413486e5174e003431a862d070a0e0c6978d7d00a605ec210828d0d2e288466593170206185a510cd91055e2b12474cacb0c6a18fc362862d0bb61abc474920f05fe0c0c88d837306ee0fdc236932b084632c434b8ba7001a2b2c2ed8a21158a313c6248c21036e2d8c6668cc919c2337c68c8707174632ba5b1c1b719a233841c2873b198123a6565831b084223a2567caa717ca2b2c2ef824b21ea2d02474c6350c7e1b14357910306e631e417f400d974e23a4210800c934f176c2ef828304c90e661cc8055134d28be87f8d66934f18d431f91b307311116047937887331b144d3400d873211144748baf159618d431f85db0bbe17748898db9060636a4132911b010a361423584230076376c6b6847902ea03c400682ab2656176c8898da919ae446c1578d8493af34ac0f28cea8733275c0c88399159618fc3628db922da279e1ce8bec93af18fc31a8445241e2b2c2ed82ff0606354488d8be708db01042ef85dd0132046401a439b8c6a18fc1814399875a279c474834d07fe0aac2228baf159618d431f85db0bbe17742118db905fe36a46b683990736099488d80f1010a02045f38d85061a44c49f0813f0076) (ReplayFast.packedGroup 6 0xd4c8ab81311aa6042c00b823704761dec66c82af1b56278400285f707411dee2ef85dd007e2dfa219c14f1bd61d8401c823d031236ec0b8800b19f201243a8875d07ce1dcc029812b0c6a18fc31685df0bba010c3018dab08660d34098810b0022043c01a8d530126336405482ab22861a5c6cc83010d160b8c4e94433831204ac3018dab009236ec0b880390bbe0dec1258d990556221a005c14f1bd61d841f38773047a014c0c48dbb02e200e42ef877b1b56002c6c3804313f2354c0878131069a0d441bd824b1b92366415582cb119233643ae843280170f9c3b9877b1b56053c6f58761047a014c0c48dbb02e200e41a991570262354c005801713f21d4401f879919b20abc11b477b80a606246dd81710256180c6c3835322ae04c46a9810b144e27e23b0c0f501e624246d543e7829e37ac3ce83e704b303d407482591b5633e46cc86178506183617a918487cf00e40a78deb047a06246dd8171233a01346cc81891b760f9c1bd8d8706a622121f3c12b0d8a176c357911b06ed08f6238848108ea1f846f6414f829e354c08781891b7605c411e834d02621dd43d6812b0d8a1abc1bb85db223636641c08dd8847b053c6a9810f031236ec0b883e702621dbc3c7823d1ade18346d580f1292d18360c4812b0c06053c6a9810f1b7605c41f381310eea1eb43b9879d04fe176c1d289a7193e1a542fcc60716e108f621585f91b0e053c6a9810f031236ec0b883e702621dcc3b08dab047a33641578432847b08f498b84c71bdd08f62fc8d87029e354c08781891b7605c41f381310eea1eb43b9879d04fe176c155823d13c206246dd81710fc917e60a78d53021e06246dd817107ce04c43ba87ad0256180c1bd8dab1b3223948974433811a03b405443e7829e354c0c48dbb04fe05c409580390bb6177c2ee835306a2361c6e486030492092c1658dab010a0aac66c80ed07ce20c43af414f831236ec2198d6f029e0d442cec4231b91053e0c4812b0d8a1abc0a783770ef636ec2ce800513b116766c38cd90c7e18b46d582d3055e26fa0a7c4331ade1dec66c89a5031236ec13f81710072176c2ef814f04960dec1558d9913f601343a889e10bf2277a0a7c4331ade1dec66c89a5031236ec0b8814f19f218346ec859d0c2d18360a78cf903121b1409586af06ea10cc6b78dbb13ae34e44d8860d258d275e082817d043926c60f88dd8829f0624362812b0d5e0dd402184331ade36ec0b88051013207ec4fc91771a72042c47481310eda1de4306814e934b03b42158daa886706246dd8171025610cc07880eb01ca36ac66c8cf90c0600fc8ca805113f221ac69c88e903ba2a42219c1891b7605c421982168c1b176c2ef911b1b320e2469c811f02b602045c74433831236ec3c884331b0e26941a6860c934b06246dd812b0c0636ac13d81710072176c2ef85dd04920214418d331136118360c48dbb025610cc6c386031b5609ec3c8878f0ede05c401c8131001604343aa88311a7110ce3c887cd0f1e1e643b78171007209dc1a98131074a002c00b87550c1a08ea0c4c4331b5610a46b7816f0312275c4d2879093af03c410781e31bb126962198dab04fa10a46b780f102de27d401c89d70ea9209e13e9330886710cc4d281898312209c0e08cd90ef746fc6f7443383121dec3b785df0866336401f809325ae46546c38dc906aa10946b7816f0262042c086917700a634e2219c77b0eba279c2198cf9011602a41558c791b0e0acc5104433886606243bd876f00a202642128d6f02de04c4085810d22ee34e4513c07503fe056a4f3c0eb134910ce1a693ff1b0e0d545104189886635bc3bd875d1aa6062466c81bb13ce10946d549e781da279c1f344339aa6062466c877b0eba05bc2198a4f13ce29146e441899aa6043c4fa877b0ede06246b7944702de04c41a693ff1b0e275c13c8a2693eb01345194189884a36ac0c489f5149f043c3bd876f037a04c41a6835527fe361a0c4c189104e040c01f877b0f3205cc0b38ded1a7212448998b551b320a246c3841b1b920ab41624a279aa6043c3bd876f1ade511c0b78131069a4ffc6c383551b92289c522c4191b5528ce64c8d98944f00e46b7816f01e21d543c88d53288e525a413c77b0f3200e46f5945d1932366412c88271b5610a46b7816f1bb209bc02682e10d16489a4fac41b1b91279e2ef82ab055e4bb46c34827934a279c67c89f519b2022c3bd87991932366412c804d28ba1d7401c816f104e07046c3826d0eaa1e4410881df1bb127d620c85df25ae361c64c8d990ef61e643b78dc906aa0b1415593d50126354c08781bd026205bc4d249e78ef61e6464c8d9904b21dbc02889f51b0e10946b7816f13ce00fc048917702161e9c6e48355038604c24f3cc991b321dec3cc825913ea361c66c89e7144310646e449f580a20a2c3bd875d0bbe010c9ff824725ae0d941a682ab19b237240e389fb07ce059c6a989f91a71279e15982c484b337ac2ef80f501d203bc6d58cf919b21e9c96b82591b92361c15582c48ef732643bd49a5884a35ba00cd35f0bce0064230477b9b32269469c877b11d204340b3814f071a37624ebc5db0bba11c423c89b188d637a24d2cd99084e36ac137804d007220c44d8875101e226924d8c16f134b10a46b7492583fe48f2474c5550bb617742ad855f1bda)) (q (ReplayFast.packedGroup 6 0x1adc36186c50d7a1abc0379217243a05649fa438f8c5a18f42ee845109ae04142f6880d0bb64554361804901820114357854d071e01bc13592170216045c0f28d59198a35546948477006e038c0b687470ef2537c8d041e5809237d46708dff1a8200dc071847703ca05b490f91a0871f1b0c2f6862d0c7a177422884d7020a20342ed91550b5a01145aa857f010e288c6ad8df51bfe35042ae838f12c2065c496480d808a1b0c2ee8083010201b403d818b0bda20342284253800a176c8aa876704a52036271857f8d861abc226854d0306519c09f438f8c7e1b141c74253800a1f944a486b70d8617741298bb5186a15bc6ad880d095637d46fc80050bba115429181ed04621d9440d8dff0bb615646078c110bee15fa406c6c30d6e15bc4ef8df11be626c44068e4a93bf37e40f682310ed620447258dfe84a7094c6ad8d25037a108c6ea42538d8a1abc35b86c30dea001407f84cb04a526c607492e72682073c4148d4092931f942ee89491aae108c6e681bd1a3e30d46fc49498bb6455426f8d550bba252461a8df4929334740de84231b951f962ee848d17bd1d9e00285db0fca26c44ef8093211a45543e786b713be1dec36185db000a024c84691550af2269402287671bea157c6a047678c6a1adc4a48d251bf235040f9884314a21dfc5bc87670e7237945df8de3081200324efc0050d6e18d431e86c30c5a177435789df0b4e2c642f684510a9a135c0c581050fc21ce44f0c00d0d6e1b0c2ed91550af247424efc0050bb634648aa87cf000a4d842ed91550d861adc2b789d3181a275e4eb85590ab634ea4ebcdf30abe34fa4e9c17d256926c63f28049000a1adc36185db1a1200e44848d7322aa03a42708d71227a35e49b08d770ade05cc2ac8c0f182217d42fd91e6934b177404984cb24e652a23bdc053023e1dea484cd191af123a60c5821c91cb121c64a488781fe0872442c5db1852309c418c5f50bf613b23f2c00502321ff42a28d790fca1234082863d0d86169c5da8dff0bb6455452e8df509ca156460584ff0e7e474a3f2c1190ffa15142ed91550f9e1f923fec5ed010605023f2cbb50d861adc2ed91550ade0464022862d0bbe17746ff8df50ab230444a491772172114404285e704ca36823f0c1f904391f3e27084e51be11d862458bca8dcb1adc361805300ae15d22cec0512539141634a9342895b3784a1e446f85ce4de2236c18728e110ce2ed943287cf045c8bb43a5aa12447a1d0c3af071a27a2188c53b0b790b961a693e085bb131c98b42598d5e108c3984005800a37ba129c0bf000616fa005c05108d90016002800b14ba37b411e8de90ab231742ed839b18bd08f62ed85dd0a0908de55980a717e1001600580051a36053e2488af88017001468d86b70d86176c2ee800b1ade060c0a781cf231e087407c8cf903da07cc2358d531a720464a34856f2755053e0028d1b001635bc6f586b70d8608dc6a99375023251a42918ded0902053c11e8d390ae618744b28a5b0ef611b43728cd8847b37ac0028d1b0082014c4fc81f919f213845294237800a346c6f580410d6e1b0c36286af03221bd411e8ded04a608dc40b87630ef20b7469c8053022e09648bb8091011233e407494f085bb0454474814c84b3060c0208053022e485c0fe80f90439094e0028d1b0c7e18b40b681791a7236ec9f08c3106ce361c6e4825319b20b5c0df82b31389094e0028d1b022e0104029917727c237ac31a85db01fe02448798cf9084a0e9c270923104a62c1211ec63d0c5a14ec9b685bd0b7600a400184d524f6447a005c0051a36002c0b481771a721cec6f6400b9bd6002c6a981d701e6001468d82150f1a1e443bc881b046e37b463580051a36042c08b8d3911d250a211bcdeb0902053c0c4c581018e161a0a7c5db0bba15542ac846f1bd1002e07980051a360464a348ded02ee12040a782150f221f3440d8189069a002c6dd89f51862361ca2f82790ea906260028d1b27c2050c69c852311d216020a7c0051a3601040ee81e11a7233e402989f8801705dc2ed85df001609ac13882651b31002e38383a4800b1adc31a81891b7605c40058005029e36ac12c8cd9007e08f411b8d6f288e03c40498dd90e72078c006821528021e448bb87cd023e0e7c1c28d38846f053c6d581891b7618d431f8dd9046e49dca118d9905fe0b841c18ae4846f096466c803f029e04ac31a86c30c7e1b142ed85df0bba0b7402a823704d20c0c04881fd25b50b760a78dab031236ec6ec825919b208f409586c50d5e366488982e107061ff456a4259801600140e08d6f038e167211bc6350c7e176c2ef942324ee07ec1818268829f002c002814f19b20704484414f8856002c0028d6f288e070c8ca8dc8801706246dd812b04f609dc6d586031b0d00160a78deb031236ec0b880051a72043411b8cd9047a04c43b9800b0f3a096211ec1891b76177c1a6835306a2361c6e482cb049508de0028d39021a012c0a78deb031236ec0b8812b007232ec31a862d0bbe03bc0058131069a0d4c1a88d870c060dec1258dab1b32517434b82ab00060e24345885917560c445db84ad05ca0b74371400b809606246dd817100721dcca2e919c800b053c6f581891b7605c409580390d8a176c3578053047a0f9c3e787730ec2002c67c80490ea21e642198d8706ee) (q (ReplayFast.packedGroup 6 0x1dec4848f930c5a176c1f3869728a201a443b887d10f6213465b43e78ef624242ef92d70959059609c80050fca0b9461883e7028a4f8409f852302ca2874060940d1f260014510841d0ecd28862ed8d591a8e34a401d827900961d5c2aa855d21d235521f3c2e501820d9c1f38a0b9ab61d9e0dc8dd487cf18b41728c31000a1f947c980c10c6a287434b8a0b07ce05dc6ff43e78c6a18b400287e50d2e30c40608767144251841f3932b063e4dca1f3cced07ce33ba510c28b2845282e14585db0bbe35646a3817704f20f9c1328d4887cf00ec02691d88653014c1f3416580521f9402286350c7e18b42ef869702ca02dc96b93d5089a4e320b2c029004a18d4316869727aa04041948086827300143f28f93008a1b0c2ef85dd0d5e020c040806d00f605942f6845109c6148c2a6813927c248bc1249435095b37fc6c784ad1a8127ee24084eb236e1602118c1d30461258607880eb1999252648487510eba02ac670492d88f212146f9490982ee05a469f484d8d1633c426f8dac9063013c0268d9a901b0e3c6fa47d382ee05d46e04795807600dc66447678092030400285db03a61d9c10882db0f1a1e4c3b191550f2a467401d8d8b046236223cac26b230a51823b3c1d3239646d23a9c0f31099187626f87948bf300e401d8d0a85df30f42fb8c3a85cb50d421f417f8bb6300c60286071801030600282e5018205fc177457f810a091a177c0f900a2011436285db0bbe1774357880d08460bbc5da848f0856021c41884290ece0dd401a843301aa09a414642ef901a03e410e84230d6e18f436185db0b4e07f40fd857321d2275c21486c50c7e0f1ca1a8a0b18b22f3c0cb8d5a82ff0b94060800502fe108c177417f9a3205fa177c42908561abc022863f0d8a18b42ef85dd0afe151461a85ed18a20b5404282ee8aff1b143578375086621ac18444338c7e18b42ef8249049649dc3e782d48613176c18485f90865030617280c1000a15fc68093611a3233fc67286350d8a18b43578423085610a467a83750d2e33cc1a88b768aff34042ee8d19186a15fc65e8ce9125a06fc2118cf486cb045430e42e581820014675890906ca357c13c803b00a201142ed85df1ae6120c3e98bb51aee1d4c6b1896101ea25243cd92fb1a56045c8bb8091189e4f6c6b082e525b125260058d450ebe35e42ee8545186a115466384ab011a454a3a9c7d31ae617743a980ef198e30d46bc475386ca357c30b8d61043e03ec3e98bb51aee35cc24182790076014402285df0bba1d4c6638091006a042c08b8d2b02da27ea3a9cd61009a35cc2418d5f04f200ec2ee8a210ea61eac2138d67129202946b082790c7a18b426b8545260251ac65493051a5528865da8d7702f205b46b38d2b05164514510844d28d528862ee894988aa15146bc47d39ae6120c6848949198e03bc3e98a2102e205cc6b391871aed28861b28d5f0c2e358410f804d04f200ec02285dd0ea21d743b78a271a8a52b4510930a944f185c6b080fb00a2177c2ee809913f200d4695810b13f7374c460c38d1ad91f4e6b98949198e03bc684848306ca357c13c803b00a2011431a863f0c5a358c3e98697189e0b4c46089fb13f234ac0b391229443148c255845493f7331c61c89c893eb35b46af86171ac2087c085809101ee3424361863f0d8a1abc6958129071a46549aa8d6906f20f1c3b6879706aa0b1409883d9166925264a4947486cb0d946bc49618c1a359a1b2c3651ace4d846bb860d8e0e10fa1b2c9091ae6177c14493ff1862091c1a683651a1225846bb81731af218344f3c4cb28e9183601c8d690556120c31f862d198e0b5407781c713f623243068d6092c30144022863d0c5a17742479361031a11445c584d68f9f177c2ee8051012200d43b3c6c30d8a07f40fd81288867176c5b9830883cb10cc21f40c1800a07943b38961000a03042f6848d125903062ed800522aa03043e7492d82fe2872060c005125a1b0c68c86af0a9a0304246818b0bb6455435b85790b2d2786202800c93bf19541ed91c09363022c9bc40c1891a04140c587e51a321f8402980c1008a485c99b8159106124b600287e50bb6455406080451362014c08b892d242d274e2728cda936300145da85db22aa275c36186b70aea28124b0c5db22aa13946b84949899635e2496c9d30d6e1b0c5da856e910b059c88a4831901a08723b3c1e513fd15fe2a29374871f37fc2ae8d4084a71b0c2ee86af08aa1144247854c83cb00143b381e51a8a094c6bc87e51ae603a402485dd26c230d42658d771a1211442428173007206f403f8d69017e0aac16582c71ac63fc43e9912284a7351402485dd198e00dc61c80e3037e2ed46bc8d691aee346447285451916451c6b98d7108aa359c26f84ab02f21c1c44241e58ece001412981e5071e15142f6946b0182082c8c7438f800a23941c784230afe06f40dd8cd28aff32fc0df8d14871f33140718037000a079468c8d570092355426f838f1a0e071c2118d4e871f355468c8d5726c2356424086b70d86176c2ee854508aa51ac25585751a5205b42ae8c0f106230420f2c0c1008a176c8aa838f00e2123c58c92170216045c042842b284651440f28d5a82ff18d4316817e871f2034361863d0b5a0304022862d0bba114426b8105071e2ed427f821d0e7e15fc5aa89e08aff) (ReplayFast.packedGroup 6 0x2340028d191f2604e430e85dd000e12ac22a85230a8a01a40bf8451010601fc0ad80c102ee2694a3a80b90052022416b80390bf61d543ab8d5519d21d942aa855d269234a40e7815c85af05dc68e8d0719ca137c11887650ed6206c3aa88110b12253c30384ee82ff056c0608177000a34643068d1f00721d5a034c0051a3203043a9947518d1001e002808d1a320304231808d000a34647c981390c3a001c0ad80c102ee0e5c0bf860f08be18143a880690eba204425682d71a3a35542a294d285af34643b38545030a0b5c98784f10d16109c6a5476789ba347a302c15b018205dc1cb845f00d22044302460f800a34642ee8c350996347c68e84df28ea33920bfc08d000a34647c981390c3a056c06081770bba00e4034875510221e442f686050996115429187572372183427886890bfa05fa302c0051a323374278868b084e33322f6c0c10382085a003c15b018205dc1cb80051a3201142ee80070a4617b422a80710106132c634845f0ea201a43ae881109d637c466e84ad05ae355c0e080ab015e445c67e855d13f234f2256c1b72909117e01c803b006e183c65f415b993220c2003c0c102ee001468c804502b612b430684eb101e20443b8881b0b121814003845f0a8a347401c934d00d23554024942713f233ea22fc5db25be30f2003c7ed2662001c22f85f712dd18360028d190ab237c22fdc1b5016112b60028d190182118e070875318d20244a54415b82ee160440b87fb02b603cc07887531be236bc23186171955056e2c0881d13f6311c6f84139800a0234256813901821f4c68c8f930bba17ec291854502b637046df8cd11a2603cc265803908a2121c6de804f0eae1d442ae876f1a664d343bd8d4c82b700140468d190bf615140ad84ad027203043e98f930f2a023400285450a463464060860d1bee03cc3b340b1821e02c20adc5db00723484383815a8f2b001404684ad027201243068cdf13ce33fa3b3c08d018200143a880690ede208490a8d2119be4d344d28d588bf7001404684ad0272177422a84cb19be183466844ad8c7e18b42ed85df04d609f413f827904e6368c6c08d93048e0b0ca2a4139811a0304002813913fa07040db8d131a9a151408c87fc8273030407580370fa6001404685dd0272183469085450bda11549808083095637cc98793311ab21d7c0db884c85af347c9878d56827303040e089fc811b023436186af000a12b424685ed0a9a148c0608139006e03ac0db81c51bfe356c6ea81770016502c6808dc300921214383827f237104e609c8ce082b7268c1cd899a822f11dc3ab408d895a04e42ed85df022e01f408382650119045e06082d702ee177400284ad091a114425586c30d5e17b42a681390bb6177c2fd896110b209941358ce11b66045c51190e9125a509c43d800b10ed045e0608139095a1774002848d08a20b5c357885919c2176c88d87950bbe0994135808104d217ec4b0817709561b0c2f6854d008a045c194815b0112035405588790ecd21662fd8139011b3384a2880c10272258416b81770bba0014256848d08a212ac36186af0bda153402285db0bbe00dc4848a2321d224b4418875110b21d7415580ab015e0224046887d22ee04ec08c824b189121f60288d008bf70b5c09c85db134e21f402980570dca2244447888b224a15742fd894919b521f64d38005095a12342f685dd08a204e4022887d19c225264d380c105ae05dc2ee8005095a123422884ab0d861abc2f6854d0bb600dc0758909144643a449688310ea21d7405580af011a34040058d5a92130304075803702ee00140228329011202ac3ae8da1090a23223b3c76723b521f636185df04d65184271824890f700dc42c875505560abc3af9143290a351a43cc5db009e01248aa8cfa90ef00dc3aa88590ebe0aac15780af228633b23b3c0050bb6455449642d78d861abc00284ad091a17b42a685dd08a212ac09c8cdf018203ac426875d0c3a00dc3b3892d25c6367c16b88c8909b02ac057808d19fe002c6ac42d799be18fc31685db281a1f4c1b38c3105ae37446c682b3138d1d9e256813919be18744968df3009e030407580370bba0014246845109561b0c35785ed0a9a011402a884d19fe03f400586171ab236c4046827d015625243af93e10ece138a426c0eb006e176c2ef80af0ebe09943b3c26b050a1f4c998461d91ca0012256cdff018237e407980050bba18b409c863d09ae1144243847108aa148c1298177095a160440e881b0f2218746708df5006e06dc0e2804f1ab637548ce940b04fe370a30ec0f3042d12b600285dd0c5a04e431e84d708a2121c256460f999230c466844ad8ab237d209cc0c1000a1f9409c816581e637e209cc0050d861abc09c854d260237d46ff855902c90b960e9861c82cb030400287e51f2604e409681650d861abc2a693011bea013c69280391bfe1adc2b785db14120b9450341658272059406043e79ab606d469242e58bf617dc00f41659a4a070c6ea841d05c904e609c80050fca03040b2800b261e28a4291897d0956015c3bd89091f260f9c2568605102220842788df71be24f7c69e4605808e183c2fb860510f201a2307c0470bb6265c43d860f00d112b62ed86070bfa265a1f3c0570ef624247c983e7102220842c48df719fe37cc26f84ea87cf18d402b8055008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335c8b68bdb0e7227845d440af998a185c665863f0d8a334c1e68cd70bb60ebc5ed85e7016e336a046c06301e6177c01f92d7011a1d4c3d38d8b00a2024430b8dcd1b3a02bc0968d5701820ca468f8ddd06aa0754109412d8bbe4b5c6c58a291a3e0b1415591de818303cc0468d3d00c61d4c30b8d9d0f4e373431f86c51aae0f340dc83a11bb902be079808d0bbe018c96b8d8b0ea6185c6ce821f00a200fc048917702161e9c02e87970f3a1dcc0578d3d01563772057cdcd007e1dec1948d051a3e0d5409840ab80ba017c070838d26a9023603189a701ca023405580b719f6001403185df25ae33b42f08cef0bce109c67f85db19e61c1c65240ab81ca023405b8cfb000a018c2ef92d719da178401f80e10bb612440558ce7134e33bc2f38997036233cc1c48ba88157124400280e5011a02dc67d843100c6177c96b8ced0bc200fc0708053030206c40438cf3050633bc2f380ab0fee110c25594088157087c030805f0f561e7c3f8825718a60e7430a406580ba0184032408d811a018c04880e101b60c6c8ef408d80a200fc048917700c6185c2ef92d700b2038436285db011a036c16d83cf016e02ac0578d7d1a8e36246c285e717b60ebc2108d828157042c002863d0d86176c6948d2d1a5e34ec89294e7043e10c49af8bdb0b5a02ac3d240b78bb6177452a40af800a178404880e101b6018c8d38051007e45dc30b86b70d861b142ed86af0652056437a929b047a003405b80af1a1a030468e40af8122469c35b80e101b64a6c00686c50d5e1b0c37a80050bc2073c028803f22ee042c30b85db015e0d543d38d951b9603068de85e718fd02de05b8d04815f017402f81310eda1dcc3c2879d18a608ec6a48013237a066a055c005007a176c10f85e10e8a066463f408d80c60244028803f22ee177c96b810b29ce0232032c06502990236031861700ba017c0708d8f1b42356c10f81d101b60b6c6f2838d00d31ea40a540658efe1ffc22e406381e203cc26289611b5e0244a738db2800f09ac13e827f04f204b46d14005818201a40b7803900c600140039361176a094c2558b6f0a4601943f2896112f21874055878f0f220234666882719b502ae0608005000e2ed49b080650fca25e4031896100d205bc10b408d8eba1dbc58480aa80cb18d431680630d2e0792031c065000a001c9b08bb504a612ac5b78523018201a467080eb0c3a37d4031808d1ab5018e0608005000e4d840328ce101d62ed4129806902de00e403184ab08f204e468080af0ebe1d7499888c904fe368464c8dc282730014003936100ca33840348b6f0a46030402280510c2e27e46d093fb1a8102369a692b90959019600287e5000e4d840608165011a465400287e500c6001c9b08bb504a612ac06081391a3e341c0aa8ce503a6056c3b5876310221e34108806509d6239426f8d1c82b703040028007176a176c11891551a3905562ef92d7000a001c5da81391a161f9468f808d232a17e4031848f0182011436186c500a2024430b918722ee34346898129009a09b40ba8bcb1a3a11d49ae413982020014031800716de148c0608045027201440489177021653845b44139811a465408085df25ae00143f28063000e2dbc291848f0182011409c81b102aa056c0ae8d290bbe4b5c0028007176a0404022848f036202348ca94310fca355c36286af06ee176c0c08bcb010e0a0c6a48d5509be14a20aec10f03a62da20adc0c102de00140038b6f0a46123c6798ce919fa33b46738277179633ec02784750bf50556002800716de148c060814702b504e6060816f000a001c5b7852300a6015c09c815502b704345b482df07310556002800726c22ed412984ab018234ec6738d2908ea0b92046c1010bbe4b5c00287e500c6001c247804500d202348c38155036104e60028139000d055602b8055008e014c060875302de00140038bb50d5e1b141bc93610bb637d40aa8d8b1b9a33f469e835503b22a44480845b11e50556002800716de148c9b084751b1e35046d0826d110904e69b08df8826f11e48ce408d800a001c5b7852300d2018c060816f0bbe4b5c5da886b026e1dd43d687e5011a017c07987531b7e185c1cf8d9d07063772046c005000e2dbc291806900c603040b785df25ae2ed443581370ede51ea034c005000e2ed49b08d2480c700140039361176a03044bc8063232a3494002800726c203040e18dd480c700140039361176a0f9c0604007800e04e4034800704e6023409c8063018104b631f862d0bbe35fc62693fe80c7018c02f826b0bbe32646868ccb28c24ffc123834d05564f92034c0690bbe4b5c64c9450811b001c09c8c3100d33264a304007827200140468d191f2603042ee80071bee01a42a28c35030a337c9878d5902aa51ac69f4069800e18746f980c1000a023468c8df701e617740968d2100724cc43c880690a46115426585ed19bd01a60038d21018204b409c861d02b600140468d191bee03cc7c985fb1ab201a44d28cde80d3001c0608005011a34647c9812d1a4237dc07981390c3a056c01c87510ede37cc998879103824d449a782111a7e042c0e79234800f04e4002808d1a323e4c30e815b018205dc1cb85dd000e12ac22a85230a8a01a40ae845f0eae05fc2ac8d1c82ff056c0bb8523072e117c8dc8757286e07042ac8cda82bb) (ReplayFast.packedGroup 6 0xe3c12b88f922020cdc1ce83e110c2216c3e090f106ae462411a88dc84af257c12b894684ab261c4878941121a173c4b1954904aa55e21c7c6cd0db22412183c149280e45cc33b88d085d30104021838b07d6441a172c38b008200fc021843f06b20b7c88388b1108224e216fc3f707d622c20bfc6f70bc505260bf814885af0f8c43f417f82fe2562162c3d911290b0e01f8043008a413c73582af2109094e181915d05f908f649e8359123d08c62a785130b7d066e025922082ff08f44b4823112e20524039807909f2252c2fb89770d06181c4bf891303360d6449885d502fe228c2bb8631195908f6aa3819a829305240cd423183361ccc039803f008a01e411e8743064a19fc32e82570d2e08c4129896b0b62128c5e442318bee25dc33f85db046255240cd425384a6066a12cc5fd1329095e039803f008a01e44a985c912da16c42518bc909a509562d885c912d1094e2e48950847b01d4020804500f21b842db854b270a1542118c5b10dbe41fa0cdc19b0462263a11dc5d7239908e611a942e846308c435c929a84634b1403a8041008a01e42a7952d0b2d087e0f48ea2842f1b1c2a842139e6a547c7e142119c3a3cb40db8f1e83ab05d47ae419b92b226120ccc6510cb222f20c2c91f120e0e744d5417f8b9e258a0b2c46b0af1057602a80510c8a18e4183401581da0abc11c87a10f361fac3af8443002a02b20adc4871515055604d8646827303f42448c7108d504c60f58b4e825b4b3c1c5836a818b14d42a086c880bf0aec92b40598b824aec2de401b89ca138486f401780c6006c69580171a7a03d42158d30802f018c00d8d2b002e016426392c928ea339c0738d31065a13da02ec62d04b101666a0801b802e016400d9317098e4cac02e805e8037006c062805927ea02dc35b86c30af1031609680c500b2006c00b8005087a1b0c36285df0d5e1524060823d026237fc6fa838f02aa4b5c1b98c51027230ba0aac01b025a001421e86af0d86152409880c5002e017c316863f05a200fc36286af02aa0dd42194155a8ca508c88993728263108c00d412d8006005c02c80e1898e46fc36286af0d6e1b0c37a85be818b10a400d405f9b66039c680405980b20176215801a80b3016400d8017007e01743e792f680b3005c00d805901c2017c014911f0856000c055c6b70c6a18b4046c69700cb1ce43a1405f83061b142ef86af00c204fc02e92d7083e0dca02cc01b002e0164030842500bb2b7c67880e91b5d0166618801b002e038431f802908361094427401b802e018c07080050d8618fc36285df00ca01746a28115003635cc07480f519d6358c048861700c24cac96b87a71ac204a41558d5f079a023402c94170a46111a02ccd69188228bc59a83dd13b1006e031805d1a8a045400b812d00c6351400b85df00c233ac073808f1ac64b5c6af89a7016e00140318d710862016402f803d1ac232a410f801b0e8a20143d289bd018a095202ec063002e01740558d7280bb005c031805d00be177c0aa4065802e018c02e805f0bbe01940988d7302ab03a407a8ceb1ac6018400592d713e904c600b806500c602ae8df8d7880cb005c0318005087a18b42ef86af015604c40308ceb01ce358c96b8b9300ca000c98b84c708421cc2098c0ab00c6005c096c02929ce35e2055c0631a8a005c31f86c51ae603a407a8ceb1ac6185c99587a71ac2000c6b483cd1ada0e341d78b84811b018c6af86171ac2087c1a692d90f2e02ac6b640659a8a0ba41008a7280c300fc2ef85dd0b39005e03280ed025a04c4060823d002e36b469880ed1b6215740718cf10d6e18d436186c50d5e0184005808c80c303b40718cf100c6358c0708005087a1b0c357854f1a1e2dd450081bb1a9607ec8fd401780c6055400b89a7084a34ac4608d60802f055403280e300c6005c30b842519d5005e0aa8131025a030411e806300ba018402f800502b610946bb8d61195235c4218855d08c24da440180171c29056e0aa8063084a34aa0aac131025a030411e8063134e05542158d670bb635dc6548707176105564d3842b145d030635b86c3018215d209cc005192614ac06394450bc231b2098c13100c904b6032812d026303bc0318d7301da10ac6d7412d892204b405b86b70d8615e499b412d89220194076806301c2239c6b140c18912288a032c06519b6018c66380b7018102be0c1821c80cb330400286b70d86116421880af197e04342af8579025a04c409c8cbd03e61394032413981c247ea098c12d0abe33140f48a5a825b157c002843108b2018c66386b70c6a1b0c36286af039e01944e98cbd03f60232057ccc1015e018c663812d0183337407a842b199902be0578cdd01ea3334031842b198d02be0578cbd01ce333465e84590d6e1b0c2ed84e50af2303c60885f50d2a304a057c4590d6e18d436186c50d5e002c2bc808d8dea474439c800c80c7018400280eb01ca018c0468c69197a185c66580b719b610c42f380af19820304662811503a204b4230934b285104b605b855f19b5030600280b719b610c40058cbf03ba157c6198842815f03ac046806318d2039465e8617199602dc66d85e7018201444fc80ae818300142ed8043132a178466440af81d6023403180e5197a185c6658c69016e336c2f380050d6e18d431f86c50bb602bc1618cc90bc2)) (q (ReplayFast.packedGroup 6 0x4ed236ac02128091a6601093828d03008442e467780424b72314c0212435187601092188643008419046198042485a30bc0212345185601091ae8c1f00847f9460d804243aa302c021230117ee010917c8a2b008428a45f9804245da2f6c02110a5178e0109132806b008401a40878042021a2d6c7190e2e06ba2cec0210cbe4e0a2c9c2b12245162615882ad1c09157615882ad1c9d14d6576840f08122e0a295c6c3151a0012294c7152915052e0b5814a81f703ec36b45078386543a282c70f0a0d010e1498042825b061c09644ef818e2bc2275c17d0fc1137e20087dc84db09b440c44c581c6465a257c38b24d112b61c58b5286e70e2c1b9437987160de21bac38b06e9126e1c586e688e707ec9e04463865a0fb4a21445f87164e1a1bec63906f9117636c884488b31c5ca2b4455807a11ca223c36f2325110e1ee91d488671a048f643bb83260eea212c06d00ae014c03886ab0d621b843a543e987d2264a20fc1df03e23e2220dc93f12420d644d643fd86b222821f4c8a507cf17544a6437787160dda1e7c6e914ad07460e88e8508ee3a020e8c47509023a0a062c187018a04b20a6c1d102990e8e01b80e30e8d0e8638c834127610e662488504871f00e401b8e16867b0e8ca3e815086670b9c171907c860f3bbc77082e11e090ad618d92a705fa456c88e40b187a60a4c19c82350dba1954431886110b647a43d887c1221e43e415a86f905722dec1ad83bd08fe09ec0dd817101610ba619b839d02390b96016803103650b5e332829d01660b4a12cd1f7036506665368a4b080a29320a4c16d029901de010805323c501d61c283e880e73b0c1758ffc807f3a4c7a182eb1e9d008612c897f00ea008424d89aa804300fc12c8149004201dc0cc8072858b139485042c38c8a1352148cef305c641ba12cc73f007f00fc4c7419984c2540a039c07304b1047636e92a480eb1cf401f899f135e1d0430389a88037006c78484dd1e0d01ce30385f713410116387862880870f6411a874f271d01067a78e610382403201fc43f03320114020811d029201d4039803f008601dc16b83ab05220ccc16283ef0586266445e88fd06160e74840904105663972161c0410586181c03b8075075600fc0218903117e08d41ce904b0562391a161c0730082052403b833300ea0eac3038903117e0e74161429185ae0d640cc80450cc60fec3f1829b05220b9216bc2d70082246a172c6eb0082047449c890305be0f54449419980820ba40cc82c512360b5e3038918858b01041ac89390523181c49b4199808a0ba40cc811d0cf2230c48e893b058a4e52022c045131108f61aa83531cd106161c591068083011416b874100820a44483823d0e8201140c2811d112e108c41a840f123d06163a0804500820a4448382d7030a08f611a899c830b01143a08041052201d40218077075606148254041808a1d0416b804100860f444d582e5120e0e2c883823c85cb01141a6887285bf0ce49794291823a0b5c1488679008a0ba448f887512790b0e02182c30bc2410216bc2d7008a00fc02187411082231216bc0450e8223144d58045007e010c16b883f12790b5e37583d1023a0114979833907ee241a12bc5a503650666020804307fa28e4a7d411d82920114471811d0e82237a08ec14911ba181c47040798812106a022c0450d121c6c2c9404592fe01140a488d6808b04740cc8045117a22b416b91f910b643c48c488ae808b066402288fd2202216c87891891231011603a807300ee01e443482910cf20114386807500e601dc03c91f90dc6218c8f48257014e12bc87c888284af47e442d90f12312218c3d880450522195c15c823511d5066608e814905d206641d088aa8333047402282e90cae19e40cc88bd126e0a441ed839883330ba40cc86d50faa095c1f2888884af1b543ea91f910b643c48c4890a823b0aac0cc803f008604741e88840823b0e3c12b8679023a011432b916b0dd61bdc48e4257823a01140a488c70db2197c32b803f008620fc19688ed119a0b4c19c828f0679047632f80450cae261c0a4803f00860c1c08e8409118e0f5c19c937f065a216c1698823221e0a3c322888110660ef446a819104ab144c2d7411d829200fc021811d107e233208ec40f083e242a022c987029200fc021804504aa0b9408e88cf11de22cc16f840904ad0b7e4a186510292233c01f8043255e095e41f8926823b095c45b88b5023a0b7a12bc257060e04741f38409083e0f3a1f3c14907cd107e01f8043107d0c1e0a4803f0086234c204883f1255095e12b865100ea01cc03b80792375095e12b88f511e2172447b811d8b62047212bc6d904ae493c18342578dd6095a172c255008a251448188bf0cca2664328841f05ca1bac21f441f8292237c207891a85cb1b640a488df0cf24abc8b5893907a20a6c3f14255808a066412a42df8b9222e20ccc14905d20b941e883f705be066445591fd08370a5430c42e5807e010c42082e5115d095602282e5123501164c3814904aa011446f89990daa1f54174893887cf23442e488d48733102434c40458732052417480450743237446688cb0daa05fa022c65905561ccc33c8291074201141e7892307b61a621e7c9290b9224ba022c04514590e864a189df124d0e660a488d312ba1b5417487d5125509564c382550292) (q (ReplayFast.packedGroup 6 0x239446b460985120eaa2fec90b0bf917fe30486110bfe3292295c6af0a55243648690af1f720e2483c490d921a3eac1c18f9a921b0e141c6907091230e141c68ffe8bfb29c42fe8a6e843f224410f490b8c0e29da10bc6b3042d107e20f890983c23c3a2fcc491267d04a609485f8920f17748f748c181ee024446048ed809623b2477c04b11dd237e07888de920b4d1c342923091eb23d4798490387063dfa467c8cf11bd2406860843e91c705bc47148e583c22392087c10f16d1233e07a88ce9127120c4494225844a092c47ec5df0d9123e61bd88b091ef0ab455b48f58d163ca2479c68b1e9523c601d85e108fe5052477c04f009a3e62476c04d00923a92473c8e71f1e0d547d248eb86a63df2473c35106a63e42472c1dd1d4d075643e81d48c27299421f460b82e205bc0b38f8281e703cc7a846018c26182c3008ca4912711fc84e48919122224c0ef81db1d411dfe12183a706e103ce8438fa30efe419a072c0e501d603cc73140e59c7603bc80740e381ca3b0c0718e3a883f107c766401988f2006209bc1372141107e20f902a91c705d40b48f1291c3014407b808691bf4ba49728eea91bb14a4389874291af3b0c0f98f8081cb03ac0728e0891ab0d0c1a286df0e3610ea469c6450875234654185fd15010276151809d060102a67ad80a91e3114b6344852d1601233e0738ecc890f015c2438086919b14a431a873891971c0c88d48c982de083a45fc055117d231e1578ab6918b01247574831855e20c2461c0e701da380a460d29b01b522fe36f803504420de209bc04f026d02a679287851ed900263ae8009015122f617082e71d21140608185008f0b04543c248b9852a10da45bc04b01ea488245ac62d0c7a1352459c8b3211209d482948b384ee09ec82448b184fa09fc1399062915f0d441aa904c915b09fca9048ab86ba492203ac167070a01d4452d47d073d228e9478034908f08440e28846912f1c0c2ba4895837a06fc70b42119f7e0842449cf791f82076475e401385c6004a448c1d7043f22440f6821e91233ad40f98f7489bf30745e08b0509be2e32447c55909ba3032445c5891dca38241598ed291130d6421f4885889600d237cc157031d1416282834113dd141635d8505253627ac20089d08ccf17ec26a450593d6101450c43b7a93e197c3318742870f197c1fb949e86b706cc5818034846b17ec89a417fa21e43c419d84050ccd047688086d9023a22144c8817f122904761e988610f820ce408e86d9046a0d6c0b8829310b6443c1db88630f6247a413f90f908fe196437c85d70162031c282838722b12216880873f087e031c303898101610d861c583608c3f196430f48838a22162c2a7477580a21dd2440c48504fe1c1c00f4365844609120a4c11509020d94063814890ff09fc01c8171266121f60b9817702f23caa04fc099013e0c0a43dc48502ee1d5a00cc75b0ff6006243cc4cb261121de09193aa8a4b0204292484d909a191a43ad05f21660d4c7b747ff9e423f040e08e328ffb1ff43ff487384520992434cecd200a0b8c807485f810604fc3d5485d940a21662e28a0c908b0ce442247ff8ffe2a9a429c1bb036e3cba0c7c219031d20d609388348fc31c140d945c78fc2171a426c22b055200a41a54845866e2e02112c225049520fe09386c9106b49440d947e18fc2559c52f47e18b9a56122ecc5d91c7e407c0e38f2e8bb317640e187e08a5b2c5c2748b04880714b44fb41998332102c20147c3823a1f0c87c4833856620c62f08ab6905713a440c48278eca2cd2410cbdd1bfa2ef240ec2af1ced16262c48ed5055e3832022c3d9008920665c684051849205e5cf8405192d100e5d3840317c520464088ad508262902408c40f082228d23ffca7d081e2a5a3fec7fd0ffd202e01e803b006e3932402c80517c62e9c2008b1c900b201457a840f17012016204840515c9196e8e9865a88af14dc22b48038b922aaa00ec01d28ce06ca32dd1d118f90116149865b00891ffe54e840115091ff6204840514f517662ec8f608fef0d0c12347f58a3214a23b6c4a70ed91fc63648549087a00123f6c3df154d1fae1a4819d07911f965ff84e918491f8e14d91088fc33cbc0e28e1e8fbb0e7437887088fab198c14d83ef26b6531488543b187621cf43a0843f0c0e32723e9c08324d91f3e11783768f572ac42a6476596be10142078ad68b0f0a2c14482ce857f0dcc1a1826082db040c15f93f90fe905260b6858710be0522034c6310c7213049fc94a2802709bc8cc87650192004400980688b23061c29f85908f53138406747a78912316a353c6a707711e960cb84428f4312648b091ec8f3f1b842a746238cae0f9431190fc8f3b086c10c80868943128421d479b806200cc21d851502811e5e01b803b007a00e47a08e1909963cf23cac093035513ee24684fa87770f741dd478583ce05ac1c2814b28fa44ba3bfc389258d0ca61338269010a00cc235402180420ca23bac02114291dc60108b788a4f0084293476d804220aa1aec02106b91dae01094868ecf0084405475980421d623afc0212251138e01084e28ea70084a994751804244423a7c02128b11d2e01092ea8e8b0084a89471b804252aa387c02127751c3601091828dcf00849dc46e38042464236fc02120c91b760108b6c836300840d846d78042) (ReplayFast.packedGroup 6 0x7ec4bf860b00a2073c639874307de0fec995837d033e146489095790daa1d3c57093270c8a18e44be80e505fe242c114825f1536159430085f512b217fc2018915233d0df60fd868915c24cac107c9ad148103362118689019a061c898897f07160d8c28881870936233450440cd841e03342c586890bd228544a740cd841e55e40d1819f18e64c24abc851f089e242c34484f7224218f40e785e923c2126ca498209142a2a6c01a8157045216644588471135a100c066420f841e14ac24d8a5f0d120df43598a15268e1ce41048937023e24f44d6809329060fb40d9437d841e14ac24d85110d1215441be932311ba14f21bec20f0a56297c0848511093629bc3448209023e21fc3a1871525364d1c39c852922e20df44b5883506c2077c29688d1214a2694743487f94de1c4c1fc883e8a0b23e413c420f841e126e2b48208841f083c394849a841f478452f8333039e1a24104805302ae047c2b18a5b0b3206cc247809309a626b42018dfb207623cc107879110fe28743648505106921fe86c8f6d10fe42ba066c91906660334479919e94bf1a2427b8491267e294c104856914be1ab435987d70e72285252fc2090ad21a2452984f70a2214ac52f8a6f8e324a8a52fc68914be299649d874294bf1c4c63d883e91d723ac7884a5b8e32296a464c8c9041e05d47af4a5b87821dc43644a538d122b82528ce27055e3df2527ce3f055e3fda522c80315692906a9b8a1894730b8c72c48f59cc20bac72a447988f23c1a28ac057006a145421a855091e723cc47a42f985f244e229ac53514722fb42008bb8947314d45984a3587f228ce9f08204945f18ac31982fe945b06d46ae4989a7b2080a18ec58304050c6618e8319010d06e651689891e6a06e47934989945a070c4c44a2d9ed2409c0da8fe0944f375c0dc8d5c9447369c134834306e52886a2d834b04560b4250fd1df1289286e0b78f5e942b1ca43a14a098e860fe4898894ba7c208022fac689240a26bc410894b0bea205a4d6c99f0d1626b44ac498f931e529a503c105258128063f5869d027d27ee74f8e1303763afa4fcd10b24ae0f2a0f3c1e703ae07747bd49f781fa48f24a4c11903651d9e4a487669223244473349f5820a2af24f3c5bf04aa17024f0cbe107aa2d924efcafb00e91f5e31a853d0a721f5a071c8c301c527669bb820293a712442694911a12a4124419909e86ab0d54488496b8c7618ac169896b28b526f60d08347006926ae4d5902a931f1994160864686ab0d547a5834f1e6d230e07888c2923f071c71a48df837606f473c48cf8cca0b521bed1d706f9225614c82d28faf18ac3eb433391be233a183c541127d0b1e16394be8427225410940f3923e03ca0efc333060e263c84d41db83b6077c75549afa07626b67b881c11d0d26ae73d81c11ed9266684a89992025258e4d589631c3607147a649aba01638ec0e38f289353147c8bd401382d6004a4b1c1c10386397a161c6330585028e25280a2926f1c5431586390e6e24da4b0c96112c639e40db8fe092c706e44b149a78d1618424d2c2af20c1268e303894a933f267c80942c5858a3baa185c30b1381268615380da926324c474f499f9cce07047a9499d8c5a18f4268499b8c5a18f426c47f78fee0dd2442c5fb110a2482451d3cd0fd6228a3fbc7f706e126660e28e66932b1e1484a498f85d641aa094c6c50d8604a24c4c1bd1f85261636f83749303446c439837286ab24441aa83512081004e1c4801292ff061c98748c5809623124bec48f296d21a6045886892f311fc85a427984fe09f413c9040912b480479381b71c49211e79881c71c8508464238211112a38bc78e497783860714711497187aa0f8c5c2496f810a4d124b6c0051a3a344c0ba845492d718ac31d863506c20b4a4b4cc39198e2e5465f81b5198924fe0628363127d258e0e28e3692c3409c72281bf1f85257e71681c11e3525764ee8a1707ae27ba4acd0130d1640ea0f3cf8d205e079c7e1433386660c1a4a9c2e105ce3b024a8cf51037a3f4a4a7c5130a3e47dc5ae494b983613a45fa4949804606aa061c0c30171251e318927e876718ac1d94945928e251479a4947a9da07140e18e24928b4374722494189c23bda49ec6891281238ea59868b207624f47f5460b91c6182a4a1c29d01b5250650d8a1e927f061c915493d836a3dc249dd3470c2524e6049941e926f14f426849318382384a497d477041124b614682ff1257088c125492985fa0c0c02a8645053e0a8c49042918522420a488d04321020d4c7a64783a9623e7a1c6cfa5214e0e34836411d973a2e044888a99174a04745cc42cd859a1e0a483c6312a2914ce299890708a1249ea2d91710519248601a8515087523ce0b7817511e523d60b781751eb521a606482e305ce41e2066c91911ea21a480c90331d9a248c4679005007205c423c85e70199246e490891b1eca0d4c82b491d923a3cc2491cecd09ca40ca490c91b06a20d3c79f491f9ea2421c1a99044923b40641a98ff8923741447ad835521512466027804d00923b6a485c039007a00dc71048fd84924c6c47e40e581ca242a462c04f1189182e3058f1102d63caa48ac04f00963ef2489c6071591243e13582671161039607880e49217039407a80ed1c8523965c98c4f156d235e00282cf199a36944198d7e8c23)))) (q (q (ReplayFast.packedGroup 6 0x2e022c3c42d0b0e0eaa377c6ef18cd0f864ee83e1138927c655f8a1707be2d9230fca4d14da29ac518861f14791b665e28aad052619245e28c4316a227c436c8339086d27c66218bc507ae2d4240ec10313e24c5a159c2b320b2207484949f385ce0b8476f49f1a4ae13224f2ca271af52736196865f10820b542c3829904910f4e4f989e507a627324e4c9f114560f6c4e44a8b81062a2a546cadb21852a2e03d84fe9513128c27b4a8787aa2f0a4b8cb8712e22a1c2048ad4950f25c459a4a8382064c22159ca831cca0acc8234a8385620ab47284a819cfa4354419905c8b0b0a842c24725a26e4f52115c725055208ac1b94a7d891a122421d430184be0c0253dc3e5150d276e1ed83e113b529e65918ae715ee0d6459049d58cbe1c5c31c932f128e05b4920485193aa214457e460d834a18323f2c7e5193929de14f92ee94eb446c11182fd055129ce27a84f3010d29c6041930294cb0a6401a4a5f8532135a1b6c24106d90e8e3b183a292ff10fc0638a690c922f144bf8c4291e723cc5f048958d1a2252426c38b0a3221323b8c63f0d8a1dc48b64a539666471c5f749d381fa12ec93580da8cb3274c5608be318fa328c5d382930cb2065c366833b086d293e34284db2a0d042627a8108947335ec0db8ce292bf257c7c64a2d81662212498c9311da1288e72d8f490382401a50acf6f1fca06ec73f4a0d991e2f641ac8b9c91e723cc6514a0997fe029c56042ed993a2f741ac8ba080870bb41ac8b8915322cdc0218b9c93df0d6452549eb939e28624e9cd7506b22c524e7c9eb06b227ba4dac9b5137b26f417082e71c0d26f651c8e0e936b22f40dd89b193620b841738eb693633af41718fca917b22f47a382e31d3126b61a982af1511269e2e48b98934b2e941ce8b6489af135c346864692ff01e4583447988fe11e244ac6910c8d0d861a58361112925f632c893e92d7328c5b38ac1174e1b34880923b0fb92566248869685db2f8c5b38ac1174e0bb4647493f852610da23ac47508f6438249ec93d202603b4722493d81e203ac733493785fa19fc12f825b246124562488c5a9213123c4e948f988fe0012479c3591749238e31e86d521ed2376527900c81a32f8458d80d11749235617389b08be300ac89544a5894a036a0b2c5f102c9234627084dd1d95233631c862b09ae136c29b85bc8e6f1cdca7140c588420312464c1ed1d91019635b863500c9213646a857c8d0b18bc32084d48bfb0d6457245f98e364bf22f4c4a901b50d861b0945a8b9b1fec23045cb900e16f22d4d0f70b7d031606286890e5e29922a0d32b0242082a249c5372aa1053608a814c883f1b0442644038b9a26d2096c6cd22d5031606286b70c6a04b42c587390a56176c34486b70d8617743a183f927c20592096c0c50d122b8463740c5825a14640628689084617a43a18a150e5a0fec1fc83ef0926100c2c59151278e15042a8841f2a5611422a0d5792905107e3448540880714643448c7315c24b3c1e785a923f60484a95868915c226b4201890920750c1e17384c4825b17e406284230bfa1a1438a87010b9604b418388c9135a024c97b81ad023e107a464c6850b9604b438a8701060e108c2fc88e2825b172c34287010e2a031421185f918e604b446645cb8bfa27fc2e58a0c883f269c20f4685982e17f22e6ca190b9a28322fec0c51192108c2fc86890e86285438983ef018a06bc342893f0e0617f2466c9ad11c606bc3ebc3ed02411a1647189b48bf3294c46680c508461a2446e87150e0217e41be84f70d0a1acc3eb87388d0b1c0438a858d0a221a1446848dd94a6233406284230d121d0c50a83ef035e1a243a187130b1a1a241be821f0ad22d2a468cb4b043d2336062868911821d0c464d3470bf9230639e955a90ff5374a744835a4f2288a3d4c19d137907560b781d484af028412b477f81d21ea20a6c16902990e8e02483a285f3026c17c476987ee1dfa034c64100d1149e3d985268dff0a5c37f47538e061d4a3a2c38b0e891b8e1c586e28e9f349c5168d7a8e6f07740f08eb28d0b29bc0d746019dce4032062c41d018917fe40981208beb0824a49811f00691506abc84f689df0fec05f4471a01205c4794410f809e012478640c5821e03143448471084613bc3a1868526e6081a238c10f08460314227c3fb29e5043e062810f089e1504344847109de1d0c31b86350e6e24fa238c4231469113e21180c5021e0c2ea358204821f108c23880c50616113c29181cf042603942018feb1ee2043c81d44718846031422793390d1211c4277d2670e8511c6062821322a21cf4520444f8d1227d41be82068617108c185430d820a13fa185c0c522a2084c185820502ae15a42b381cf0d120df40728959119223cc3c88a4125364d1c39c890f26721664201848f21ca242c998430b818a081a114c6ab2a9d083ea24857881e710fc2778a68819f039c06780cd8ed20c32062c1cf0d1203340fd81ff013208a4288858b041e1c54380929b268e1ce42f488c125fa0df406d862b0c7618d499c846b00fa00cc1728267078212b412480c505a626b4079420f8452162c2c680cd0d1228543a183fb07f244c44a7820e81e7100c48680f30616273a107c58d226207ec9958689041e0df607e8abc8453033404c82290e024a6c63980da84531a2450a80cd03fe) (ReplayFast.packedGroup 6 0x24c49c9309082e0c4ca1d895d0472328c5f18b67163a323c3668339052a194421b441788da26dc47d84d086270e2c28b87af0f5615442cb844b031a261211cc3052612145c21f91f70b89032e32f89450766061c4ac8596816301e40c085170f5e0f441fb93c70162032c2958909117e196c32f8717033e068c2518a5f1109032e28b83050b86196a058d3c703020cb4155807903221a24182843f046e15ec0e79309133e48140588ca317c62ffc5b386cd257e24f432b833910c210dc40a82950fba105c18987bd0fcd02c60c0832d2b6a0c140c08a3f087e490433f84ee80f3145c29d8181060a25bc21f82370af6032c22181210daa27840c8807919462f8c5ff8ac10d9a195c14991e5086d01e64f086eb00f223cc36692bf10c2205438483970fed01e64f0824d00f22ef45508b3d04722f6203cc24d144e1bac06386cd257e2a444308079102a1c241cb958315b229fc46c80b11625110e06581810a2e0c1421f86d5088517169f585b786b217145cc444383224c24523920b051e23cc50b88050d9a110c5f185b715e9032e28b843f07a2173c06585b10cb1032e2e783ff084210741e885170a7606440c0843f01961f3e6478ca317c62ffc56086cf0ca20a4c21b8623066a1f3a065cbcd087e145c29d83050faa032c3668a910cfe28fc30682ff22860ddc19a8aaf24891f5621f88f306b22a4403c8ae48b9f173c28b86d58b62196a2e7c3f707a206440c087af087e16fc38b86d50b4a4f2c2e78ca317c62d9c58e86cd15220ce445c45cf8f5e16fc36a85a503021c5c9e5843f09de2f845de8af50d9a16de2198b8089df13bc5b28ad9152201e2277c6eb05be2c6c5858a910b9d060628b87430302286427783ef087e06044f544ef940a21645a1885c863b0fbc8824203a55a1f5492d931a8303217c3a182370a2e0c140c0820326b631ec1fd8205040e4f8499589d884070c1428b818104062624a3a8a3512c1080e0dc84ef13b10606370853b0b6e1cbc1089475063a0604101485f90be196a515ca2b18f9217e28b8743033e16cc28986e1168a0fe49e3885f129d17162e28b9690b316cc42c4a139a0a35a24ecc2130e5e08424c1c6bb26ed250650494831cf1214e19a83bd0fbe219c9c4431d8e2616dc05c80bf28ea00a4001831d13b11ffe8ca810126b64c220dac7ff10a638fc0da8e1e8a631b0c35b853081a30344651492f925e081a3a2c8bd038226f211bc429046d170e8fb93090172025c12a45318d8a1b5437a4237a7ea08da22dc6c90a7a14c426c401381ce004a069d15d01a508de22d873f08b608dc2e1819d034210ac21188fb279a4cdc3d785170916123c49045c38856108c56542378b8607ec22d93370a2e1ebc21f821b041a10ac21187410c1a154c47d81910db2196c065819f0346144c8fb85a70d9a02e4a34870d0e8a1c8454888650f12072c50485cf046d170e22d8517085623ec12a865a88b72b5449d898308b61c3c2e1445b92762f7499b848f0916145c49d934719223184509821b183e116c2e18adf03f6108c39e8c9b07ba25048644adf88462b7a2e1cc1f18c2170c63b4adf94260e44876851319362fe42d783dd0c7a27c486490c5096239ca56dc1a50cb52b5621185170e862d1432d474592ba1ddc1ba89850e8a1b1c9014ad381b6082a2e7c5cf178201e45824aaf979a206455785cf172d2b4612d82fc86b7068c0cf87590a6e0d6a463c8c721152b3e7ee8f61037639ba565c60d07952b26778908121521a2c0474abf8eee2afa562ce691eaa06ec7eb4abf942e20148864ab5a86610fa559cc7d032e2f8a553d16d07fd27c638b86310c72128ca6349d58ba63f040fa8f74938b1abc3618bfb000922d6002843d116926b680e8f3506a63fea4a4c9492115262e01c80371c391fc635786c50d861fc24a4ce6f214e44347b089ad20a908f670e823d1c9124ce002843d1335231e5e39055118e39ba2c9c27b0b25023e04781eb08dd23ee31886390d2d028e15180a2917f2d6c89d8bac911f430c1588e7e8b1f163c3a1445d931623ec499845d11b11c361d992408c1b18cc31d86968ba707a40f78f8688b3013c0248eca82970e140a5412f825e1abc35e86c50d861adc3f884590b8e1dc40794459825e18fc31e862d0c6a1162097c12f0cb62d0c2e9860d01e504be32d812f0c1a127a1f0c9f1154e0f82185c29b241504be097865b093e51cc36c830b03711b664e28a188c9f1c341ba412f825e196a120c093129104be120812f01e60e2c8fb924b0eee147c5ad9419111d04be1208777032222fc51286d90c9e2d6c8698f69219a1564502812f16ad271650285cf13fd22fe8fb82410a3e1ddc45f9131010629c4234888e917f144ca9389c48483127c0cf81a30eb2147c14c89d5068608b412088bf06e6534c8f991f70c624e324eac9d515661d0a447d0d321a2223c8664ab392ba50ec4bf49d593aa1d0a2e9c43f14d20f3c06385d318592ac608c8766893f500c24f49d593aa47ca555c8f3087d2a9e4f883e307ca2a3a3bbc77713c327841f283dd1541278655f83d917c125764ae89e112ba0f741f18b3c953b2b0454c840515412a46328953894570d645cc49d5865a2752513cabf16ca2ff411c8c8c942f2ef45ff8359171127164a289eb087d1dde50b877713892776349842c833306645f18a4d0822)) (q (ReplayFast.packedGroup 6 0x449c2bc48038c261a2e0c080f28d030d4445c44a5894a13521efc7fd07b20f7c41346138416108c10d8613233626841e5461383021d0c395842326b6086c215820b0c264424a4f89428c27184c0c0874308464d6c50393f3085210ac34580a9907602a44a095970d02200c54f468b887e55b442e86e70d160bb24a0c83b07be02a2309c00d084614442b986bb0792003428885730e06060421f861305d920fe049883e927724ec80d493f89c21374774493b82e205d479941779c2205dc76749399b4e456c8b747ed8fda409241fd1a50cee05640d9462f907e15bc31788089267514c6b4491f90a2429a0bbc1c11d3905ce0bb8f2d02e64092484c04d00923b620bbc17702de3d9a483c42d10262054090490395164cd426183ab085a4fbc0388489006a187425048ff96ce2d1c2e48b5891e310fc5b38b3706b22cf2054c0a9107523664818f828153254405481bd123d22e65628acf166e0e1478a8f77037638a2457c1810e85221607e9126908f4c2415b94828db31b644bb88468fcf42a47d890910fce3be216fc43f0fca0b7c41043d5a93e191c36487030d0d0b7e37583d505be0d64296c52d15d5218e383853480bf1c4c04991df00060c6c02f86870e06049c0d993cd255a1c6c8a44815902a4ab242fc06f00da0eaa42ec3d510b30f7c55047c3a6560c6c9b9435186aa2b1479c87e30f850d3e1a78da7136206f445e434f86a20b9c4578f3b069e3d5a1a8c85906a20d3c74748599d7606f474a48519dea3eb4009907290970b9c76c483da6b60f2c1e482c30d761b1c24993010ae920ee7ef8f65037639d23f1c23d055e3ce236ccf650fc61b62416d00b1fde40844788ff4902b377ca1f470980061c22404c2e508d612248aa8a4f0fe302dc45a47ed9ece070473b47e7802641d23f1c1c11ce91f7e57d8f688c4f251490289310842189a3eec731128a1acc3ecc09311fd1f569f093f30ae51f3e0ab816109262482240c4810ead1b6e0a28143259e1b6a3e1c353156e17847b147bda79a46923d8c3f5169914ce370935b0a651eae1ce8ae48f4b3d9c1a990588ebf3f5c56490a6819f42a48538ef121020b9c27080ce8e2315e4387d28106b91c2614d86630766251c323454d8a26153237ed3d31dc9017e080805f26cd1bbe0dd8f688dd312f44c746e79e9a397c0dd8fce8db340ec397902285271cf432d40cd85261c4441e40c9819a032236acf73207a070474446a9a3560a5c507865f28ea0dec1694463845e118a277c4ef17a51a9e1ee8a7a8d032a543f644b5896a2bf232cc85107c60f7456b44d38ca2134c59f465187be0f541f18aa48c4f0b9c4cf45598ab2157c7d94625a7c2084a2ebc0bd22c602fa2e7d0131faa06dc73345c59ebe40740e08e6c8b6f39a49a990148aaf08149f089d88a1b069434086e68a171a0c1814509a7c244c403d9326856f0cac3544045893201141ec82b68a07031c64144ef86b22e6a15bc69b056d0c0614f830089af471452944d387aa0f6454944d18d9a24fa15bc6a30d3e1a9415b859e896b2bbc1ac8b2e88870b4c1ff425f941e097c0654417a196156c7d7440790da1d2495f43f587c60f7459d40cb863e46ac50793cb28ea446c483400d801a1cfc0654393832e0e1e3538626864f4d1ca1640cb81960032189c6e916a10ae60cb8b98801b003436c423b854219fc192920f0ebd08de22582c2801b0034111c0790cb5080e1fa935b2216080c03e832726121f8a0aec4a9094e057401a4079834a4ef4387400d81e656d403c843f0446003411b8c67156631f4284823b16ce0fe49ad8bff299620b43ef8ba710762c7427e8ac107b2101a11dc71107aa0ce436982b714222ffc9ad83fb15820a4c1de87d90476323a15bc7110c4908de03c85b7087d08ce1fd8d2280f3003437080790b66492c21e84b306262b041ec8ba7067608cc5b383f9168508ce5d38ac1087e0e743e18c8e832b1adc3f8400dab6a2aac1898a6906262e9c633874300f210fc20b8c8f0d9a1bf419d800d13260f7438885d70ca247e4431886110b620243d887c10f8e2054425910f0a06142c286850918fa08dc5b3838b0466065461242338b6243b453b926f0ea1065616d8991131a1a245ff8497070e2b045048293056e0ae425a880104ea08cc07a8195281e0c5211bc6fd073a1f741748557158208dc1c944178d9a2e9c19d8b1d100a0a543d28c7d191e0a541ee85d70ca210dc0c890ed184a48e45ff4313887e0d649094237849e283a08ec11d166d032e49d80cb087d01e603c8181927610fc39f80cba68e25d203cc6d90cb601e40c08517060a08dc18980cb065a43b405f82110a762582189c4210197060403c851721da0c1451f80ca84471bac37740cb91f6095203cc1810e822b6c03c40b18976225203cc305016204844f08079087e08dc065894508da26dc26989410b8a0c14058812100f208dc0658945136e145c0c0846d09a610fc1118325157d088e47d91f281970c14058812100f2060428b87af083a10841ff80cb0cba105c48488bf0cb624cc32e8717033e068c25184d7110a0d0c11183768197108420e80790302145c065846d11f647cc32d40cb81620ffc4f08191087e1f3c058807907fe10fc06585c4847348943c040cb8a2e0e2c28987ab129d02c60c0832d0cbe01e40c88517060a10fc11b80b10196) (q (ReplayFast.packedGroup 6 0x49c434542c981fa07fc30940c9a40a073c2fa893101120b9c06442bb87f61d0a0a1c05f02860b7c15d896103724f843e1820085770b7c02f82ed278e25140a18a1f05920aec0c087430ffe1f740ce80f285db050c16f805f03020034176894527c22894898874301061444691935b0dc214942a4845102b60b942ba86bb24591206363851d0fb10bb60a191df05920aec16f805f03021d0c39887ff0d660f1c07942df8842050e02f814305be2514280896085bf050c0c082df05da4f1c2ab8742889f40bc0db8e7e85db0b7c0a1805f030200343a187290e5a0fbc07982ed0aad109674481b720790bb628885492262046417291a5010601b4a46845085bf060400682df018a1d0c21f83ef05d90b7e02f8181001a1d0c41c841d0286017c4cf85c504f607544d780e5001a155436a843f018e255c4ad84808287017c0c08425089e06e43a1859502860514018802f0052020c040807b01720b7c88f4595a6b6348c2eb42df8ce6092416f444f884a113c457458985fa077c22bcb05161a172458e44258126017c0c0874308ae10942b082e5234a1944691867318e64a04a5d80c316924cba2b0c42d031a0742280d12d0859109602f81810e86115c00685010cc619cc2c486ab084a20fa280c05f03021d0c22b800d29060484330806b0b121cc4355883e88af06043a1800d07f60fbc995861685e715942b042dfa65e4b5211ec483116d074630481d082033e344d6901d1e6a01d4817409591a2248a02fc05f030230540c080f3001a017c0c087430e4e04043978095279a1fac2ab81a1120613da080c4c70a02539ca0985bb0fa600a409f888280bf02540c0800d115e1cbc02f8595292604049f986d9047a0bcc2c6858b06420b7a179c68b047b22bc04a805f02024fcc39785950aae524c393872b001a4f343f58d970342187401a823d0b76115c441858d0642329c0b08583292a2ad211ec7eb29261c4c16185fb092610d40ab857904121aec17995310a490406457809500be16542ab872f030204048d2823d27c204643f0423d884e176421f80f311e220149ad831b142e4c641a98a9d014e08f2080c8af012a017c2ca855729261cbc00693cd0fd6068401a861d020256a489887d504061aec91685248b2b017c45780950aae165402f88af0e5e02540c086a7225a186436c462f85da10fa30cc5d9087e03cc176935b142e20ac41042dfa6b60b7a2cac05f115e1cbc04a800d279a1faca49842d0aae48bc0d0861d006a0404a5c8285250218640b092ff15690406397872b020210d42b7870315690406161879f0b75017e45787270e5e02540c0800d0c5e017c3e1861680bf524c08093cd0fd627e404987ff23be4c2443c80350c3a0c6c2508ca70b2a017a353c095115e1cbc21646518126447ca41935b18e518be0068095115e1cbc39585890302185ca3a935b01e5185e104820702b254322c4c907085a204c4fc4581a9260824382932b07da4ab49e684c18d7619da23ec483090a11fc87141d1883a204c4fc8121053651b209bc8b11232075407282150f1a1e443c9876309821d5424181d1026e21a423e44c1807200dc0008e0127d2388a0bbc177205a40e44f9877e860f04340cd401fa0123b0c80884c10092007a02dc1d501ca160402d848303a226ac09b830708fb05dc942847c8b03206c3aa8581009205da20ac2e10706105227dc81b0eaa160402680491dbd134e45a959f0d5a1ad435f862e89831c1c808447d9c163a540e08ec483ab075443e893a87ab33546b581c11a2d0d3e26986510d4d02561a781810e861c9c39584230436003404a85bb09820f549e689f90fd607ec0fc809302a6000c9569135056a1aec36386870e3615e21eac181001a108c3a1872b0e4e0d3c07980958e2614449ad94a3259256740158029012a025c885800306960f521a7c1810e861c9c211821b001a0d3c8bc81f909f606043a18589069e07e43958423043200343d285bb08fa0b0e16184d5078e185c35d86c70e451f8e249815b0ae11e96006834f03f2108c2c493cd033a068430ccab50bf31c0c2fc44fb89f6184c24894da8c27449c2b844fb8a224d6c96084fb0a9d16260c0851b887e283430382ec85bf0b7cab6447d892611269808570874720144a4435391e2565c42c434f884610ac214800d277a184c0ac834f0b760d4c9e6910b23360f2c45183c90c2e24ac31d82a70a361d4c8b8828d0f3a112453e82c286a70d3c345413192162b1456786e71e7209ec1a98a8f0b120acc157804901ce05e47188e71026211f4941435384f61e9411e835302f203b478f8f631d2e04c423e83a287bf0b9c2c4434f8c2607f49de800d02b218649f081810e861c9c3958713084610ac214851126b60d3c2c18a070b1614dc0b086c90f3a0f7c1e588d311450f7e1a5945b14422b442ae8802869f108c0c0874326b60034288861327c21c9c2a7834f0792056c8a5434f8436108c0c0874326b6184c9f08727001a14442a784fb03fa10ac214834f09fa0bf49b1855d07be2b3a2aec7e312a2246c2ae8a8e8fc72174ab643df8dce2a743f188f0869f108c0c087430c264f8400681fd02b210ac2148803069e44241d98299053a1d4c55a434f87be53bcacb8b3d069e2bd2401c805159d184e9de81810e86108c10d8219001a184c2dd880311460f2441e851b0d76) (ReplayFast.packedGroup 6 0x604643895d003323c4422843f100a03443798a0d0d9e2a449224015802247dc03c868a80230044896842d00621d042de80110a8a16fc00a9131010204649f993e1001a1974062868d0976030400c91a507fe06cc12482d680331c64a9e4015a26201ec28087d70481004601887410b7a007c29b80191216004420e89630b7e00342c5858d0a72197425585110d1203144e6827d0d1a13d49d985e329ea022405686b50d6e126c2b2908f13a64464477834f05b620bc23f801501e2489c0b4816f1e2900568008ff5002a38f2056c65d001a02b425080b7069e0f544999506816f217c05840ad8cba478405b88090e0a274a044c00d00a605640b0858309420f8405883d51266567a00cc011083a003401887410b7a007c29c85bf0ac2543409291bf01261974932869726e618dc31a849b0b450046216800d00621d042de801f0b1a14e429b85bf0cba144408480c509760044028809922321dd400c83ff0dfe0a0450740198ee249aa008c031001a126c8f0806701c6031427a8505085a162c2c684ab0a22148c3a08555039e0064305808907da469400e8011235609a2008c2ab118a182c07180c50d1a242c32e84ab0a461a2414682bd026e0514a8386c102ee075418b912300221eec3dc84790efa1d74aa994291985022628283ff0e3229bc112814511c90066018800d0936478403380c50d1a141421684ab0a221d0434481810aaa073c029815914b624a48d283ff036609a41a582ab01120a740ea801902ea05bc4028f568033038c23883170f6e1ee43ae80ad1c7239044de801883ab246407180c51216197425585230d1204dc0a2845b02ee448c3a2937908f105de68881c1199d0516002896d08aa070466d41378d1240c48918d651ac62252062c65d0189042699191bf24ca1a5c9b986370c6a126c36440b18f5218a204ac1c11e2d017e8e184d714a6462457e405b85ce489a00fc00d00621d042de85110da2007c01887410b7e12ac2de85230d1200342aa815703fe10b41d5935904d60a24a7a879700b6038c2c383e102e624243f6805f10f6130c8aa80952045017e071817312121fb443d882c80b7074430b401f80621d042de800d0a221b4400680310e8216f44e285110b7e05640ff805f00b646940d983ff04ae0d2c14e801f112a130c356854e803f00c43a085bf0cba007c31b869680b7003401881ff00be1d042de89c50b7e1c641e183c10162007e01887410b7e0424006841d0df2524c2de89c5095614442918555039e0514364856b0a9e1c0c226808704d6007c1bd8797083a075400680310d1215540e7944d00b6025448e405b81c6075410a878d0f221e4c3b1805a812b1164071838f206a0254276401f9232038c0ea8137071e40d43a38757003e1d8c0bb41458cba150c062c4db0d2d017e3a085bf083a16f44e284ab0a461a242aa81cf0c2e46fc265871907da0f0c2c2833326ce048433e807d04ce11f4487824d0f2e0754a2684fb0f22203c10a84f1123900c60c0800d0062017c8909151018a10ac2108145144a2d143a141458c7a287c4a2832b13e10316018800d00be44843189151030203140fc821908461d0c877873105be512411440c58062003402f91210c7a18c48a88181115e05149e380c5128a43bc63989f0818b0034018805f29a206040624145a24212a432294d122a21464079858f0dc24f84284924b0ae205148aa423d8856108410293e1042108ce0b58f1480eb3e7c1aa8f4d00ea42020a1c7ed0e0e16da08dd0f70c7a27c2054c3f5150e1ec202fc03103021d0c2d9807901e501761ff9529128900c602f8143084606043a1800d0152314428887130dc2060c09f811b00ba1b24381802f0466092c9ad90ef0b2a45e450084290856086c085802900624f842aa820b01b628bc132808508a209e427b83531222202c46390ab1f6a43440b5838504790df61738b04863b3da485589df1f6902a61be805f028606042118743085610a410d800d13ea112418e85110b164d6c11990ef0dc202fc319855108a2056c01992fd04961aec1e382e501521574a5787df2ad90c76224814306fa27d402f818108461d0c21584290436086400685992502123c24582290e6219cc33080bf049a120418e855d0d0112060c087430286108c02f800d08920df410c8599091608a4398863300e203cc9e681a1078e187435d85788893050c1be805f0302108c3a18713001a05640fc85830ac60c74079858b0dc214cc2a8437d801a017c0c0874310721204006837d08911206006805f03021d0c0a184230a960df416f87310c6612041e580f2890306043a181430846017c006854b06fa0b7c39886330ae2015c07993cd034213041e3437d80be06043a1814303f20c7407942ed83f212042b942df8d561ac42b942c99cf21bbc7f042bba1563d7c0de8fda828b15c402b870326de19da0a1c05f001a050c16482bb27c205141be8200828b4f844a580fd224e2a2c27f813f028a123428e85750d56152215dc05f0592060416f821303720aec99542df840e0b260a182ed001a060402f82df028625140818abd150612f4a5382c90412185c3bd949301264f343f58581255a44d401a81ff2296119c15a8686867b0e1419e42df82860b7c176ca8b22610b7e0c0874307de003416f80c5818a18ba16fc1810e860fbc394800d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x499432290f70b7e24b4539400f801a00c40088423002a53d400c917903f607e400787410b7e17040608429030201e40e7834f019f201402f40c18a32086438680ada89e022416f854e801f0044214801903f200c400694f5002a108c10c874103020224062868d015a003c03c91f712fd003e0e781fb03f20864a7a8089018a13cc32e9179116216f4288800f279a0c2c125828d118e01d43ce88db01630b84425400f85ca059435a86b72b3e003c402891e815b00c400a801108461d044ae830b07c102262498620803300c400694f500221d042e5851100321a34348808903fa04e42b885790d6a1adc48a84bb02aa4462044c00d006253d400a8011084610a410593e101121b9c56289b5087e1eaca26408980621d041f0910b12b9006600680310e82172c00880150846060438688fb0c1a43dc1e585bf069e03142a28802802b0044211821b006200540fd93090242024c8df865d235600643069241109e44fc33e826280bf429c428908a803f14d400f89708033004400a81fb03f223b42148031043604848d582ab10f246fc8bc8191014a108c10687410d1206040068555039e22c400c81cb0fce033c3c3878b011243c443380b1015a214418b87bb0f6e1e8c02f83ad082a3d1401c88ac80bf017c95f85348163224c3c18f9f1e9a3b94086803901d2066a00cc031002a46fc008821b0242108c049860d109e10a4458800d29ea07e40fd82ab261212ac43c91790e821a242aa81cf12ba06949e692ad0b7a092435986bb0a4601bc058842f01a2030400c80e70f7603d4241897881cf0c5c18780e705c23b5a07ac77d0fe611047ac88431f5103064768019215e3d5c7d390ad01ea120c06040d1916223b444980191f3a3b8c8438f4b210a03a4060c03902ce48fa00cc43f289a0f8c4d24015806200343a08019002902de839908b01670b8c77a409785fa283c995401f873a1d9200cd4e7098e025c2d44015803e003401887410b961444008821b084627e42148689030223ec87b85bf0cba132c34b92650c6e18d433e9373002a243c05b86ab0a7215bc23e832912ba24243af80c1016602b4068912305560062068c17902e23d9a060d08b10c6424a05bc15900a614449d788830b061e7449386c8802b00c43a0800d11f643dc2df865d24ca0052059c039007a3a6c7b5808f1e4502b607380f51df102260b8823280eb01d4845401f8062004410d842327c23f14014911f287600569b9820a802300445198014803310fc08e839d11fd00560088031001a007c103801521ee4e7448a88fa802b007c0068011003242dc00a910b00621d040c085bd0b7e14dc2c680c5097629cc10381b5216e081440280d5141e096c021c1590f9d007e00a80110062003400f90f7273a081c35484a9223223ea00fc00d002200644b4801500621d042de85bf0a22007c26184bb0a9e1ab49e58895053a4464103401f806206d4885865f030249944024019802200c43a0800d0032146487b80590b86040c47d40198022005401887410b7e131c05980310cbe499405a80db2216185c0064015802200c43a0800d003e00541088969083a0ffc85b874b0b3616f42df824b0a6e163411d80190189007e00880310e82003400a821112d210741ff90b70df21d2c2cd85bd0b7e092c288865d04760064062860d0d2e11342258aa70cfa11ac35d856e8033166c38c90b70d1a12ec44a8a73054e0a344e98c89040205643a94015a9e6004600680110e2e146403c85a5002a44c489687d50d6e0034018801927961d3200cc0310e820ffc216401580621d0400a85c1003e00442d2800d0086006404485370a72163432f81a3033e1c5c05694930412238c3d3892105322252056c19f00f2146438b80530b06238c2c383611535022601880190d1a010c3a080150b82007c00885a50346067c00680790a321c5c4e2889527960a643a980ad016e15c40ab8089083a161a05bc057086a1d42044c00d0df201e40c880310e82060404440ad832200c43a08181001a153c16f8157011302242c340198086007c00a801100f200c432f9265248219f438683d103221d040c08018808700c43a080150b8200442d2800d00f2146438b8043015a02dca4988e3112a0a7c1ad87a723c102de0188741002a170400885a5008602b429c819f001a01e438b80b700aa4f8c471857d1912225205bc03100221c5c00685190b4a010c3a080150b82007c05685390d2214dc05b807907fe0d3c417868d12c6068c0c094f5018210b442f85d911c614d4170841f14f2168c2fb85e10ad240fc57440c19cae3d140e09000816f24ac11286b7112902b60188741001a01e41ff81a30a321c5c4e28895015a0a7c21694930ea2204c53e84f8815b00c43a0834f0322060400682a9044e53d400c4043803e00c43a0800d002201e41ff896304fa0d3c344855501ca183402182db0cfe0bfc18a842d0f760a1440d94b90fda05cc2428188808706440088079002a00c43a085c1003e148c1ff834f12c609f407280ad0af600c40c0843f0e820d3c478880501a225ac369804315221bac334916a815b262c006807900621d040c085550fda05cc242880508ba1d5a044c3d10031000601c803b00023cdc79d846f1d1d007e8df80110b4a067c0068717032200c400a897318ca4f2c018800d18ca197c03c87170e82) (ReplayFast.packedGroup 6 0xcb400a801b0a12287a00dc001084200c4215832d002a477c00d84270bb2524c19287410d261a543478181001a016c03c85a5069e14d40a18ca702ae1854249858b2561016e19691df292616fc2de805b02b2055c30a87ef0b16113416184d280b70c94653401b800200c400a842b064a142200ac03100020cb42158207265608f2007c38d070a0e0c7cb400180621d04007800d00024484a68915100621a240e7801b00b6022402e842303f6251c1a7801480bb003c00d800d006200048a8805b224218f431c863129a255e438b818100ba524c902875904be201202dd57927c228949e3857105be056c925401b8062003c0068001224218f4abc91510a320604a9389f128ea01ec409913100360b2c8d594d111e2201443a401b801a003c0009151224218f44f895792b3a146415b9526802b022c3364001802a003c0188689001a073c06080010112006c02d842303f60c2c33683e10115016e007800d0062005406080010112006c1d681810aaa267c49e805b03fe1614313845680b7016c2e2827b240a1a240e7895f070a05443c087790f7e1fa43c68315082a0b6c5118da7042a0402044c41d0852251200dc1810002005400d808901e5022e85590951df639e413d88d4811300040c08031001e003400a80c1084619b40fc81fb0436086434481cf018a162c00e826b01120d3c84a8efb11aa39e2044ca471009006e17291a5001a00c400780c10d12073c2e28945133e24f41ff827b240a0aac064831703fe02643dd895f03661df4085814a80030034018800f002a03040c080010036022c044841d03a215840ab85808117086410d842303f2054c956829b0d761b1c38882ec811310b41f6932b0b0a10fc2c4831314d2031c49c8875160e103c5c8401b830203cc000c015001a00c400780a30002024c20e842910be17fc2b088470c1e4ab2000c19d0e320304295852301261a240e780d508460f041e183ed2656529ca41911f041216140458333095601f40b08583049a14f445980010036016e02d81751435016e80e81711e69006e087805b0112435c00d837d1e1503560ce851101264f3421681f902a64ab435986bb0a2a15e2051c00d0062003c00a80c12a1a0564062858d01460eac2148813050a025c99340a3801a0054a8681590062003c06080a3018a162c172852b01aa108c1ff86170cbe51d407b88e1264e19fc04b825d08d6499497e86b50dd1035600680152a1a05640128031001e03040c081cf085a086c0fd92e1008609ac4ae90c30b12369c18e40c585be49c2060d3e1144a4f1c056c5110ae20b7c2b9881f0a91028e2c6818e811714442a5933b097e15bc33e915480b7022422a8f0d21b6439423a805a8113427c22a90a280c31c1c19e401f896a2cca00ac00f03020034030821b084600548cd83cb0c7603d400f81fd0b11007e1e582a723362b4a00ac01500c2108c214800f00621a240e78075003e4f840fe8a15099a27ec13d808f08de022c71b401f801e01842148423002a01d40188689030200342aa81cf003e0b6c523834f212a3ed473c90c304f60e140b580ed0472054203ad0ab1fb606fc736401f92ba2014861401580c2086c018807503fa010c007807527c201842148423057607f401886890302007c4ae80151b4e162203ac0610846086c018820b0a8250ec9b9401fa136007c84a4061801e01848858205040e4cac31240618062003c0068205040e05649f081b904260ffc030821328ea06e4160874f26e619fc9e584c911f5010e8d592570aa5005677d8fe1218622cc04740118a221b6a007c00d00621d0402185bf0a32170400780110436086403a917903f607e40cf81a3002a154c30682270bf202b200ac0310e82010c2df800d0022086c00780750b4a068c0cf81f922f2015447180790e2e170400a84230112225411382a90bf20302044c011001a00c410d800f00861d042df807503f245e403c8015084610a410c81810e1a4d8c1a787e3074501d687b864511f6513c27c80850fde1224133857103fa154a021c00d002201d40fc80310e82172c0fe93e1002a003c32e8055084610a41bd884101120b6c932823b126e028c26184bb069e010c0984089802a00c40088423001e00343a0807503f20dec42093e10302022434684c301ea0312044c60d0796039a03ac0110062003c2148219002a03540fd91790322197402a8423041a1d043448181001a15540e780890d1a130c25d8a7304d60a0442080e9277e0b6c1a78075021a1e2c4338108821b07240e580ed062a1eec3db877d0ec6210c2628eaa81d300c44208741001a03a49e6819d03421d4c13440e9830203161a78805118d022632e8697018a19f404440d5801a00c43a085cb0a2219740078055002a00442118429039e0dec420827901d219fc932823b098612ec1a7820b01aa0be4086835100ea3ce40948a8f0c8e0abc66a410da7e61f5452e86b50c8d042621f92bf11e503a60088429001a00c43a085cb001e0dec00a842310824e7410d8219030203a434684c301ea0d3c10580db005204fc1a888fe81eb4f343f583cb04d20a9c3a940e98cba183434b80c5079623342a2834f158a2b3c29a87fd0e0e0aca073c34f100503463768bb2803343dc2f4820a801f00540088423085208640188741001a003c33f8a4705fa28bc17f805103f6)) (q (ReplayFast.packedGroup 6 0x8d204ec003013905de001887682e7000c3fa416d800605b2034c00300d105c6001852882d3000c87341658006423a0b0c0032795055e00182fa82ab000c5b5414d800612b2093c003024d0516001836a8287000c2b5414180064aca091c003024504fe001937a8273000c42b413780062152094c0030c8d047600186c8821b055c09e83a9031d0346068843e81f707d47c14045832e0112070c02d0066129c2f640d98e0e5362026c04d0bb1034e4ed89c307ae26fa051d3cd014503462778c80817f2fcc2748c18817b3e2c0f081dd1d6102ae07d80d880b702fca5f807d00b502361f58341030a0dd414492ad00cb4f34123406383ea078c7c44027804e27540ee8f78809b078c0fb804c80b751d405e80bf05fa00ac069404d823a3b1a023c1e313a900f601e81ef03c607dc75a403d807a23247e0403d83ae078475e400b805a002a013c1d70ba50016041800480431bac02d401b8d060c0200bc3ed0615004616789108017009c3cd4007943e06e2002c0851155000e001800700e201b400585990a561ebc2aa805711f2014c00b8055008e001401e843d0bb635046d08df504e610c42f3899708c22cac3fd8c310e8e05ac6e14009939e10fa003c0070016062c00186350c5a10ac0f289590d2e04148d68423010e1cfc3b8819f050237948898804800f000c6bc80070d7a000c0048129032a1ebc2aa805711f2014c00b8055008e000c002803d1a8236846fa816904e610c42f385cd0e8d0026003806d00e2000c29585990011001e0058003000a00f421e8d7900c60044291852b030e11fc00384ab133a266c248846d020628a42aa80871ab609ac00d8d41009605a490f814c8037155400180050ec200846fa8091248e139468040078016006c24883992812000c670801b000a002c008852b08fe35e4031803d0bbe36cc00380651862370c0ba808d00fa0a049608da10d1201348918593055606246ea408d800614ac31685df0bba0924123813b06de1a62032c003000a10f459581b28037000c00580110a56000c6bc80031bf2001431a862d03ca27f434b801b096233840a182c71415006e21f85db17ea17dc5fb40118bb604da005c0030bb61af40ca813680131b9402b805500a6000c2ed8da11bea203408640038006015c02986b70d861c8c3d789d712c9000e004800b0006019439f8d97064a0cb43bb88051b8d002e2108003800600263a081e48007000c35b86350d5e002c0c180ab029e46b429887390011002e001800b002230c421640118016023431f862d05aa235c0b2819d0bb6006c21f400b80061adc36186c50d5e019439f800b06de05dc9f08011010244c437a82050b8d002e001862d0c6a019434b814f0e7e0234002843d0c7e0b4c47280d107d6002431e86c30c7e1abc29885af0016154c30f81e103c633da068c6b700ca1cfc001863f0d8a00441ff8aa70ee204fc2e3400994ba196a001c0090856002406880e1000604e40aa88d702ca0674362800302aa0de4214886b151d04e631680030c6a1b142ef82dd08520dd4125886b0d2e0c22070c0d10c7e18b404682d502aa235c0b2819d0d8a05541bc863f028a0f1c1a7408d8d6e18d4316808c81a3108c004c13901c2034400486c50bb60504301837502c105062138008827300242ef92d701c21b141bc85db0282477c09c842702c321ac4f141418012000c196806481c31084004c005007a18fc316814101c20b54068816102aa05c446b8165033a2adc23f800703aa17843448cc91a160c5c0b787b9001250920a2cab70bb6272c2fb89c681c3050421681410d6e18d4316814502aa000c046c0e1011905160a086350c7e1b1431682d106f20b7434b8145027228720a2c093037905064fe85df028205cc12583eb02ee0a0431f863505fe1cbc032873f0c5a1a5c070814482e705040bb82810c7e18d417f872f00ca1cfc316869701c20fb44fe8145900a47c20a0c72f0c5a18d4032869701c20584002843d0c7e1b1416988e5083a1cfc1bb819b028205cc5538771027e16fc2de84ab0a461fc40a28402820f041c24881b08403060c07f92c926b60e920eac5db156e0e6c4898ac682e318fc31682d1000a10f40b841558d8a177c0aa824a833718fc362862d033505560aa837483a307f494b41bd8c7e4ffc409884e836718fc31682d318562ada0cfc63f0c5a0b44002843d1baa36cc6c78b2b11ed067615682b11991066e1bb844283130dbc125417382de05ca0bbc6b70d861af42ef86af171e23f20b9c1751a2505c66af8b9318c62ada0b2c00519a620c46c1416180c6358c0768cc682ab177c97641418282302413a8d808287001421e811928d226744b941419812368a09fc63d0bbe17740d486dc8273284c6828d45037a342209bc43f018e0bba098c369085904a6012806d0281047674681c71c05043e0d79307229d04362f38966821719fc9184109865e29ca080c38b130503d60db8e5a81d314ec28b40e78a8a130c2e040d588f64502068d453198e35a40e38d088193405c1c49002818b020c04283aa8183131ca0440b18cba54aa051c8a3034200d2044c0b10df9017628892fd06ba15ca02dc6f101a1003e007838d1f5a0e2483940139f763c0c858907b00264262018c2e31e01006e55b85f715710056015915c802300443ea4001800200c42158421064a) (q (ReplayFast.packedGroup 6 0x85e10b81ed03d23ab210bcebd03e63de2101c2030822103458e420395ca104c5d341738a2215cc2bc858b08d501e6004952d268e1cfc21f88492a5a4d1c00087150e021cf421f8229028245c425b873f02e656bc11480010e3a0a5438a870102820cd432586cd049a0f7421b840100f20ae20b9cc9b19222e845ee86fb04a20a541ee840104e6108c83940798716149c0b9819110a5002621f94212b660efc39f8a412b66092403c8008836350e420486a30d361a7c3528aa8816b0b5c14b8665119e0b4405a824300a5056e118854a81471fac05140c58a2202b49f08298813f082c10280f901b501de000925b08be1a72037c3b1057a1d0455a83ef0dc21cf438982930a221c0c08e834900ee01bc06293d080df01dc38986e105261444381811d06920d1c1f788c10146119c2b7858b0b1a01bc13085f280ef1c4c37082930a221c0c08e834907420fbc9ad873d013e48bc03b828525fe031623380a32ab501de40980c50a2252e403b920902b6225a04fc3ef05261c4c37085110e0604741a483470e7a027c0d884670e360a9c1e582cd2ab506c638181b1246617ba0d8c347078a10b42f2850b04c24bfa04fc3ef0526027c288870300fa06c431d8203079610b4275857884070a4c04f870307421c4c0d886e10a2204741a385eb051a080c12541b187de1c4c37082930a221c0c08e8349068e1d4c15381650795027e38986e10a221c0c08e8349068e0e841f7935b0c561cac04f80810362085c0ad85ee813f1c0c94a85ef04c21c6c04f919a835306a40bf42f9a40a07dc49842f38cfa097494a42758c7618cc07e8138803b007413a4227803a089a0eac01d03a9038600e80e08147007405142f1803a193a083c01d020d042600e810885df007428642ed803a1e72174c01d14590b7e00e884c825f007409742dd803a29ca16bc01d06310b4e00e8984859b00743d442cb803a24820c2c01d03090b1e00e859c858700743b642c1803a1daa15fc01d09c50aee00e874a856f007437142a9803a1b7a0bfc01d0db904b600e92e08193007436b4087803a18a2038c01d0c3901be00e832080db007430a406b803a181202bc01d0bf5015600e85ec806b007401a4053803a021a028c05111220322028c8d91f0d009600e85450276199a011c19710b6208c8878386803b007402a82ac803b0074028805304120154124401d8046009400e87b30e850076012888d00da01ac10e8001004601bc0388057003a0fac8a788250e85015e036806b277a0872012c12d111a01b4035821d000201c41fc8599168a4ef4036888d00d60874000802500de01c400e89bb18d6023202ac05700a601542b889650ba2253202ac1cf00da0144029807100aa087c8ff85970f66073c1f4405580d601b410e402380461cfc154888d00da01ac02a8051043a00044c9800d29ea245c4bd86f70ce210fc3668359126a16141a083eb24be236c36588ba8047008c012817f056e524c0d642b785760adc0bf8249087e245c0d2835912690af64c380f285770f9c15bc73f13250a760ee8ec882ff1cfc4c9805100a642dc10f889f05522234028829d11320f94968885b21e205fc8c488a10b0a226a14ec2a9111a0a7444d918910da1d24944889d07e20ff445342ad801a0922154c7410e7e223415489b3055a000439a9206855b26cc45485d512a90aa63a0873f083626ca14ec297063e19fc9074299a676152c0ad856e850720d400740bb820602ea13ccbd50e4109d61c586df023909ce200867515861f143ed81470f6a0bc410442679cfe399c1708e5a84cb07bc0f48fac84c703e4057425f813221fa091c1230ad249f2112c23309661cf4112824913fe175450c422584662d141fc873d049208cc5a284230b6647cc28991f72a4e51cc12f82250e824f1c54489af240a1f94205882084bf08cc1f78b44849b192c36683dd0c3509264808248844b1b842d98225072109261248a6d0e7e299a124c24d14ce10fc12489ef149909265318a4b0492097c5798a3c84bf26e412f83e304c5097e21f86cf23f221843e0928b14860e7419b846306ad093653389b914620934526843f0e8229ac1f286cd244621843e08a6304be28f452582e904c74a2c521425f946226e41f286cd2446216c8789189149509364f7843e84931d045354241868a0dd211ec00113a105262ad81488477024425e888502c2446211cc34d0001047e08f81f924c5030e0168439018508d60bc888081a70d3c06941238246473a0f2c28303c908ce21f8229818e03ca096c053241903ce0968c3f01e608a4622412da63e03ce1198a5701e62f14501800d00020d040968c4307e642ec61b412d8466295c0798bc514060004096925b155904b611a8b071722103c50186790c920f9421f86eb025908d611a8239188a280c000823314ad08e639f8238846b03cc9458bc481e70eb40798235047330fc193843e846b4c7c39983ad01e508ce2ea8c06845310fc0638326844f14643b690f6844b2ac42a641e59b4e0afa0ebc1d707362c943038b2683af2c8419f8b1e83ab0a74532407392a601ca069c0d307a5011e14294a4804f011c01341bda7b20dd2080c559082d000e00181008367000c17941b1800648aa065c0030195067e0018724833b000c1b6419b800620720cac0031129063e00195928313000c16641858006) (ReplayFast.packedGroup 6 0xcbc1c5813d057e490ca5f848712c215bc3de8287271502c6097871728e6170c05891f30a3e0594062864505520f1c4028777037639ba063c73f028210ac196804d0842001c0c380d9001a0ab44148027023244c44d48767021e4f340d4404d865a0cbc02680c70842109c3fb828c81b316342c5806c818f0134146804d04921d0406c80c6821314ec07488070621031e34a80c708560c941988109040e0814a358545021a279c318863902a9043632e84a482130cb40cf40d98e82031c215832d0c821afc4f380590a8a04f408494f30d09031e19691df018e1c4c38b85ad0b7a16fc0008545027a042434240c788560c9419880c7124a329c8e440c7885651a40268325065a10fc0638249055a03cc000873f0a2204342a3874100da1fe406c839708320d7c104817b02861ddc40290bd1dea139426f40d9809a092400084210e8204640bd8325065a10ac4ee868f01b105ee215832d23be08240bd806d014606949d285be81b3059411582570251013619281cf03b24724026929728d210ac05e843f0856109c06c404d83b2073c196832523be4724215842100990766215803d039e0c9487d41d398f61d0a049d17926ea04640a9959d0126496c12c404f809e379a0dac1b51f4d07467db8efd03b240a2096c199025904c608b813083730fec27e419f8d26067a061c0c31391063e2d6818e835301ac0d4410d8b1a04320dbc7190e11067633d806e80f301e400641838c8609d203fc1ff0645000e3608002800b01fc0024175859e231a030c27f00c105b61f6881482a305b40cd414b8e6e09220a0c2bd14d104d6038843a826327a44f683db1381045e08b83dd0971045e54b83e51709007e57a83dd003d045608f83c90692498a07bc2290462071c70781f31c5503d61c58717027e0bc2077d2970482498a075c2651fba07d47bb40d583ea07dc75540c381860f741ec8acc81872a8c1f28be8816b1bac2048407280d024601d8d5d0122279468180911af6074c38b86430c6e1c642108de7060636d41738a37032e28ea048c7191a06190c31b842b0846379c6da83031bae07ac17383af146d00ee01d809125ed013e6ae804f1b69024601d932b00ea0fdc000407580ea00ec00080d501d603bc9b9932b28ea1994061820504320bdc05a865b012215c424892650e85030e9a380c326e6446c52c40efa8de51d2075d32b28ea199498a81b926e60c6c0988a58818714bc9b94091a65651d4332809101ee08ec06180eb0e064dcc8aa831b052e2964a5e951681d70aa400e8141033a01c2061c4350185035603a800100764cac96694750cca03dc38a87171aba379c4f28dd7075e07f410c8ab30e2e1afc35a864327d615e42b9835d085631d203ad2f70075013e6a187851b8900ee01d80751f86084c07a800112c20d9c7ed817506de3f1c13b8e3701d60d340e7804f073e1f349ee404f80ea258407a800100763f0c10983671fb60dbc7e3827706c638dc075838b006e3f940ba8d5d070a3deca3593d90286079429185551fd23fb4027811680eb00ec10981d11fca3dec03a8385029501d609a80f50002084c0c180f9007607440a58f7b00960d3471b803702d604542af855b1fd23fb403a835d0b223fac1358fe701de035208acf7b1fca073c08a413581ea0004109803b03a23dec7f281cf0aaa052c1c28115869a0e5c0b581510f021eb4897839f07023f5408a81351f9903d6109826301e9052e2148fda822b09c413b827b1f9a3f1c2238fd481eb084c94b81e7049101d62448885117e1e9a01dc0750846084c03a814b27c20d9c1b1836f071651ac29180f51472045413094cd0076079421281b702f24f642aa8143206e10840278477127a1d5a0f2d3e128d609349ec41b78296084c94b81cf00ea4f841b394cd28d6148c212842102ea24f410a87911036485208ac115083a53320a5c075083a01d42118239089e10842e781e7299a1e141a6828c822b09dc13d8261088e173a03ac21312c203e40e88075000202ba03ac34d022a03d403a813585ea079208ac42912c103d607a8429042609cc07a81d1022a0d34215807580ea052c09a81bf132a430a08ac42301eb09cc109896101ea0d9ca6681150706113a08ac11501ea084c139896106de09841b394cd04ee0d8c51c834d036e08e4a358293049a10940bc839f0f921f2c3ad879904da4b6421085cf055e099a149d3d9042506de0a38204822b084c139896106ce53341b7826104ee0d3494b81e7047204540db4273842609cc9f081e7051b000412442738426000413141b7842639fc0db8263205d03d607a900684c33fec0db8e52847338b40db8f8c829708e47164115822a0e140b588a5029508e60df8fb48427084c11c84230592237c0df8e2484733c9c71b812b014a071c1648423042504d67168e671c6e39fc3c28e6c826704cc11c8134829307a40a44251868a0dca126c569028100ce0198246849714fc9ba42319e2e07cc74c42299f5a07cc77a4217842e07740f08e2b25ee3ab210bcf871c7e07cc97b8ec88377029454641b583e63bca096c249001208a410b81b5007a49dc8c7817d025a06ec1258f20837707b474c81bb1c1d06d6124822900124bdc0da9277231e05f416c9262842f009c10b82311e424bdc125ce33038e4a32118c1e91e2e06ec97b8e2a84534a5c01380af01f2)))) (q (q (ReplayFast.packedGroup 6 0x16c08b80ce803b002400184230852146402991f7034607ec0c882bb0e2e1d0c1c5842b039e018416185730af2047400e85a7009a0cd4233876906e20a0453a917f00b6045c5ce805f0ffa470c29a80890caa134457a40618006108c21481a303f6064415d8743085608340e786bb27161c0c1ba8087048629d4095917f00b6045c5ce805f0392470c3c586a080b71ddc0074053a6ea4a044388374808710fc54c8359154100e65228ac0802f00e41834003801201e40fc80010d3a07f4215800305fa201400b401b93623f241758eb88007108c03c8003002e07e4074869d1009000e00b81fd03f210ac10c821b039e466c9f382b50006014c2f1826b04b60a0412e800d02b254b40028a4100020dc4a35801b1b9e010c02d84051629016e21f83710856016c3a18689011631ac54e82b30e0e3bc47eb808f2101016e215874118ae4d6c1868c6b0fca02c43af4043887e1ddc3a095b707b22a7200dc04304021d0a002c15d21ed000e0fe842b043210a40748085120a000c01987430e2626049f3868300361c0c232809d000a01c42b74033810a1fbc08540178852005a018c0790281007e57a85fd1639005e00480010846086400181fd0856005c21181f90012007c03c8001044e0bf40188fd11362115a018c0010d3a089c019803117a2555c559403180021a7417e805b032e0f745cc8889190a1d04068850301e64d6c27b80bf20f200c484b405b95ea065c5718b1106b22c3a019c2fd1dea422c83982e308ad007e0fe842b002e0bf421181f90012000434e87010e0600cc015822d2942016c035826f00ce007c3a081d6803f073c3a1801f0d123f742228ef48067108c00480010d760dd4a35870102b2005c0fc81fd085601842c484230012000435d837528d61c040ac801703f207f4215803300d201ae8458fd1037e3982034c06105fa115c033c05b13620b8c4de81bf1de901860708255095200d202dcfcb20e606fc72c40338846002400086bb06ea51ac2b6870327161c0435a815903fa10ac00b82fd03f21a7410d811b00d200cc3a085bf05d2016c030877720e5018622b87770165016e3bb908a8067108c004800106ea005c0fe842b05fa1d0c10086870311005e00480010846018400b88cb2715005e03080090002108c00b946b06ea0dc43638064802f01842118009000207f40fc821b0a2201941b986c10066159c00b873b06e1005e000801700b620d42f7934700ce18ac62b874280b74a6c15a805b026e074a019c21904360184211800900021444032837300d6014c1a18335085607e40fe8033049e1a740a3856f010209a494d82b5085611ac8aa843f1b9e00b437894a1072a05d43e38777150221bc3a0849500d902060008373066a093c9a3825d08ae373c21f86f1072a1f1c437918900da2acc7f1406d8e0e2acc7ec406b8a2202142c587f910e501961408da722360bb400287f880c3002400084230432000a019d0f70a3203a4322863905860c0c6d3938a8007000c0de40179fca39fc0df90c28027484407e816901b9002e39f8013001610a4257801705de196a005d3c30e7e002c009812f0e820ea41d382dd093e1cd42df4017820a02ba009c73f229e1a5400b803305ba004c948914d0542060c1a082a5106e0a6c1538555001646b40308741011a02eca6983690492148c07188ed0c2209f439b80e7101621fc05e820303a2085c419887b1fed01868d693c28067004c00b807d043a4cb2009c63b0e320a6c0cd82a7054a01c432280a314fa4a441a090bb039e0a8441b80170aaa002c344834d0066047c215810508e6014c13583a708be148c22b8013137a23d4704401380c2004c14884850e0e1f42030c08900ca0bac1738f9520c601848344065806e23b403280ed05c227cc1588ed702f2121489140659dc63bb4753806182d60182019c2a7054a01c432280a314fa0d0485d82a1106e005c3a0806d265a0b7402985bf01fa162200bc3a901020d041b986910d1a1c640a8801700c9002e248834100d60dd40c683790512014c081810700160e2c2cb8143018a453c32282a7054a00cc0bf955a818f031c0e181c729a901ae005849106821c640c3814f00d6014c3ba8a61020a11b4126814a8143191415382a5059501ae1a0818707161c640358645054e0a940508a61027614fc16540a1892206cc2cb406b86820f3408c800b0e320e9c1b98195047e028403581ac828705542cc4087850a0a041b9400b86820e2c38c947f229e4a440518645054e021c0c389b7001644640d993f5125d021e248834107160dd41bc818d0512014c3ba81050b2e126c0434135806a057c0a1813482ab14440b8413d89c2137477f409d854602740ab8302821f3afc0f98f7a821b26c47e8404780fa011a06cc29b0796043406280ff05365674a36810f0102090c8bc88872a36497c0ce86b30d8e03649d785bc821f031407f829b28da496c98d925e821b03140c5925b110e03a6000800881b30d041a3834901fe0a6cace94c328da221c0c282b522b6077c11e40c58536561c06281b70e8503161d980c4818f535c0f081dd1d150316ab5925e81631c1c867404da8d214ec07490f70b71001e026832d0856108439f80070282031c09780b127c202b2058c42b06620cb4192804d08421a3c39f86930e821a540a080c7016204bc2888007084e) (q (ReplayFast.packedGroup 6 0x204c8fd403f807e10b2038c07b23f501b694580e880bb0174036840d00e1015e1c580570e0615f4113834503461d4a01fc03f04a501be7dc81dd20550176209841100e901660d7800e807b073c007401380b2004a007c181001e556a013c06100b9003e01e8255001e092401385aa807b00f4003808e807b48442518a71049246b401e402f80de00bc75681e11f0d02de12480b7017202eca7b8ef2817707dc0f18ec48173047c8b29262816f06d40fb81f51d51015601981e301f500ae0c080a500560094216805502d902ce0e788111672103456e40a587ee0fb40274093809e0fdc1558007012602940e681cb02de141c09980f1253e1dca043c1db010d02be06a8228810f4eb47c2408183c23a640e08e0e80ff481417c81f500fe257a037c02f03c607dc751404f81d20924027806f03021754040404f81d209240c0804f16ce17545a3404f8302021c00480e90492013c056c3b517c5013e124819303024a2442d910f16c2013c5d3409ba3ee08ca04ac36526c6025200ec6890039002e005801c8027004c00e4095a2fe0072003c0070039024eac3801c8123032c00e408f91f60072046c60d003902162c2801c80ef065400e406b858e0072034c16100390166348801c80af19f400e40558cbe0072029c0b3153101364e88001008b011400e404780020fac9e68076808b4954003800b0c1900fe1458046807722f401f401782ce005a017c1f5013500ae1f6804480170fac005401d83020072012c01d000f001c004401b86820dca00aca511f01003e211801502fa087407c800f015a092200ac0090846003c01d8025079d003e04780850582002402c86b10d7e1ae40bb8069094600bc070842b001e03fc00a80b9011a10a4057400f811e021416080590d621afc35c813f02ee01a4251802f01c21b1c8c7842b21e60dd400780c1002a025407583ce802b0754467400f80b21b1c35886bf0d7204fc8798375011e05dc0428069094600ac160809d005e038493b918f0856003c02a866500d5003e00484cf00ae04a4234801b012a447c00a800e80370ad41688da7001e02440498053009a27cc170801b05ce3b740a48ea4801f0404075800f149101ae25180e1231e114c26a4055858201aa015c2c10d7e1ae4358817709461b1c21580f925ee00ac879805506ea0ecc035c095017100ae16086bf01f21ae4358817724ee43cc13186c70cca02dc06b802b048e0ddc04a806b017303ac12440b78d724a6c24f40558d721afc35881290272032402a402780b2073c0428521011e058c01340b388221034542402181161b345ed8021192e205c1bf40a18142453a058c3db12f902be07a947300b60952056c0ad1d7e07bc78240ad83ee07b47f24025804a043a01ac03502760b4a054c0970b55027e1c58122813b0c1400688e8813707cc14e40198032056a04bc01913cd025600c80d28127006432c4091803202a2047c0190b95023600c834e81170064479408980321dda043c01912b9016600c8058810b00642de40818032328a03ac01915dd01c600c8bba80df0064611406d80322cca035c01907fd01a600c85c080cf080c12440658e2e049c12f81aa80c300642df405f8032194a02ec5ad0121016e2d082c280ab00bc094818f05460a7c02a405783aa495a029c13d1e02139486c401b80360432027c33908160ee2017c02f0052049c02a404d927e0b12022c42b01b100e60ee809480673e9c0ee90168063022405b402d8c0207dc0f18ec2804b07a40f68eb2803b1d0c00cc01901d2007200cc02500de00641124025887e0ec4016835907f200949ad87410e662e8450b866b0c9a2d141d88733087e285c1ac8009173212640cb804503622a640dc801e805b0ec458a83f9168a009615e83b0803b089446040058e06089a001c0e90852108c001842b0432086c0e780050e2a54b439f93470e7a499c38084b70c5618ec00e8173005a027c17291f701b620d427b80b905aa009421f80310506268c0614031826214b4044805e804b243409887e6803b0e2c0a283750d8e15e43878572800b001401840198e6a01ba002c00508462d1403780050e82146a008c0431581001621484230006086400c800526ea0dd435d86c7041e15ca002c423000a00643de81fb0e8610a4001842b00221aec9c5870306ea446c0498119003a197402b803328d200942b8800b05ca2952019c0ad0496136200ec5bf0b11004600280190a22053417280030ae6086410d805d03f61d0c2148423085605cca7a82f300ca0dc41288093049651a4163801108ae00e41ef888e803300143a184290846000c21582190436082c00c837106ea1aec36385730af2019424594f50b3205cc0198c708033000c1058005084600740268511027615cc6358018809b0e2c1a68429085616f4027813e803b000c00287430852108c215938b0e060074019d11b012e291c948805b1b9d007610d842b0006108c214820b000a007404d809e803b1c0c9c58743003a15c406d9373005a00acac3857f08d50076084801980ea2902002c7430852108c001842b0436007400c90f7100e0bc4113864502764e2c8bf82210009007628c84290846000c0d1801d05da00cc1ba82d30d76129c901857280671d0c00e82ed0fde108c21581fb006620d415d84290006073c04993750b1615c4244870d0012) (ReplayFast.packedGroup 5 0x14dc00e81a7056e1594050401d8012009421f400d8466002429d8537087e000400682ef003a025c0d182df004b006c010c5f71419006e045801b07ba2f6a00ec0090002169402d82110ad22aea00bc181002a000c0048017001e02a4000800d00b615a4102401787a2139c0c08015000608cc29b85a5002e092400585a50322060400a80090e2e092421f8199142e022c32b86cd0e3e216c88780ad087e022c1dd866f003e01a4008401b80422e7c19d8bda802f06441e880090466148c21f81cf000200342bb81a3142e022c16f86570e161b3438f886110ca1e2400380a52906004407280a7039607340b782150f1e1dbc099811302224aac0104003884608cc04e8429001214ec00b959d00060924474800b01f2013c077819901ed005e004800f05e2000200ac5b10465004e027838b0012092492687952666031c032400b8302009401e81cf0036002c1f5842d246e00bc94580de801700f40e7802d013202ac0c0841d0016073c24f400b8aaa073c01e802d00364bdc00a801d0056002c0188217002600cc13f80e5006e00cc004803b27e6182c4d5803909063e1c7978017009601449b188dd2246010201dc43f0e0e3eec0ee902c8063073c047803c805b006c015803d039e002c01883c3001200bc016914d246e4a5c8c6933300f6155409088c3010202dc764838f205a012411a4031803600f40e7803f0859006e21193cd085200f40158153039e49dc00d8009084600f408f800b22f203dc03a8472802b0fac0058071240a0022005c181002a002c0368066801701f400a800b0d3a0f241a48007085a204c0188249246a16d410f403180161a74074400b80fa0054018800b247a27dc8e4842d1026023492a400b80624f3403e8015009a028c0d2800900020d0492a925b106e001c023800b265608dc030899905c241dc13381c5200d00c603e8053049206841048009000249543228341279a005441b838b0fd6013403e8719000e011c216807300620ea40e18135007615140ef405380fa073c0299237000e10b2029c181002a017403e80870056014c1f2800880fb060400a807d084610a4215800924ee0214007824900ba02cc94488650f120f8c08a93cd041a0644239802b0392014c122815311ce07c4445408580fa49dc21193cd0852496c00dc247003501f60c08003044501b61f580e8807f48dc0174015800e00fc211803f014a01b41248085005e4cac945841d001e47ec03e807b226202540f1805503ea00544758a8e810b0214036800f011f453403d930c80e301c4898403fa79a466c036928b054200fc03ad19b00da0a849e692770bca094a01fc42d007e))) (q (ReplayFast.packedGroup 4 0x10fc00683590302005c00a8818800f000c156804f087e00341ac824907ba02d40c0801f257e216c5c68013142e195c38b8007001e0604009843f142e125c00d8091019a010a006c43f0026000c15686cd177a2c540278b810866092457a8181000e0034007d37100ad00360108bda8007004c0e7800d00064a5c119804f0716003ca7c809f0032453404184508007004c00181cf001e56740e7800f29f217c42158233009e108c2148035005202640358089015d000e0e78181002610fc027800f00b200bc2d6924d28ea049408c800700fe00742d2842d06ee000c03b80a5045e0a3c0458a170c46004200ec41d03321762001c1cf0302003c017924d003a01640099475023201fc0018055033200ea00ec06300dd004e119801300f247dc02c401380262f8c04d8b148027017c0094017887e022c1ee8a2b00464afa009c43f01160f74119801323ee4afc42d8823221e005c1c98a2a802f10fc04583dd257e21943c4885b221e208c11991f70d9a148c40282db103200541ac833b156631f405883bd093a0044147859f0a1e024a00ac9a7174d004e119812d23ee06ba006c717004d000e00a81810006005c006849f0006003412480130016013a009c2330006003400785a50a7614dc00e83a105be1c0c0148012803b08cc001800d001e) (q (ReplayFast.packedGroup 2 0x604009843f009e022c50b86cd000e195c8f68be3174e216c1ee833b04f22c740068c25092e003c00880cd0162006c0c88004801f02941db400d887e060404586cd0026285c8f688650f12216c887800717c60f745d382790466148c001833b04922acc51587a1100202c4287828f0022017c0494007800e) (ReplayFast.packedGroup 0 0x24000804500050006000804f00160922001c003055a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35676 : (runProg 6 (evenMask 217) (s35676,get4 s35676 0) p35676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h46 h47 h48 h52 h64 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7413,(R u1 Z4 1)⟩,⟨(R Z752 u95 95),(R Z4859 u78 78),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1564,(R Z5693 u114 114),Z1564,Z1564⟩,⟨(R u52 Z2673 52),Z6713,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3982 u78 78),Z7633,(R u68 Z171 68)⟩,⟨(R u68 Z999 68),Z5068,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),Z6863,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4296,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1178,(R (R Z5251 u48 48) u112 112),Z1178,Z1178⟩,⟨(R Z2082 u112 112),(R Z6086 u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z3037 121),(R Z7003 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4659 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1344,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1344,Z1344⟩,⟨(R Z2264 u48 48),Z6358,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3428,Z7190,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,Z7445,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4893 u78 78) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2729 53),Z6740,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4068,Z7667,(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),(R (R Z5108 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),(R (R Z5300 u114 114) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7059 u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z639,Z4694,Z639,Z639⟩,⟨Z1418,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1418,Z1418⟩,⟨Z2326,(R Z6434 u46 46),Z2326,Z2326⟩,⟨Z3496,(R Z7229 u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3809,Z7501,(R u68 (R u65 Z63 65) 68)⟩,⟨Z895,(R Z4937 u91 91),Z895,Z895⟩,⟨Z1734,(R (R (R Z5771 u48 48) u112 112) u124 124),Z1734,Z1734⟩,⟨(R u117 Z2749 117),Z6786,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,Z4175,(R Z7736 u95 95),Z281⟩,⟨Z1110,(R (R Z5177 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u121 Z2941 121),Z6933,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4486 u48 48) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2178,(R Z6218 u46 46),Z2178,Z2178⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7091 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z663,(R (R Z4753 u78 78) u91 91),Z663,Z663⟩,⟨Z1479,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1479,Z1479⟩,⟨(R (R Z2400 u78 78) u112 112),Z6514,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3566,(R Z7298 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R Z7553 u46 46),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),Z5035,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,(R (R Z5798 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2787 117),(R Z6820 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R Z4242 u124 124),(R Z7799 u46 46),Z334⟩,⟨Z1134,(R Z5212 u91 91),Z1134,Z1134⟩,⟨(R u47 Z1986 47),(R Z6014 u46 46),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2978 121),(R Z6967 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4592,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1319,(R (R Z5399 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨Z3376,(R Z7128 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u47 Z714 47),(R Z4794 u78 78),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1518,(R (R Z5570 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u52 Z2576 52),(R Z6582 u95 95),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3599,(R Z7358 u46 46),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7423,(R u1 Z8 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4871 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1568,(R Z5715 u103 103),Z1568,Z1568⟩,⟨(R u52 Z2678 52),Z6719,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z175,(R Z3994 u78 78),(R Z7639 u46 46),Z175⟩,⟨(R u68 Z1010 68),Z5076,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5839 u48 48) u112 112) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,(R Z6874 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z384,Z4310,Z384,Z384⟩,⟨Z1182,(R Z5271 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),Z7010,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4666 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1349,Z1349⟩,⟨(R Z2268 u48 48),Z6374,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3456,Z7196,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7453 u95 95),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z4898 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5744 u103 103) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2736 53),Z6754,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z4116,Z7691,Z249⟩,⟨Z1070,(R (R Z5131 u48 48) u112 112),Z1070,Z1070⟩,⟨(R u117 Z1917 117),(R Z5856 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R Z4378 u103 103),Z436,Z436⟩,⟨Z1221,Z5306,Z1221,Z1221⟩,⟨Z2145,Z6170,Z2145,Z2145⟩,⟨(R u128 Z3197 128),Z7070,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z645,Z4718,Z645,Z645⟩,⟨(R u96 Z1432 96),(R (R Z5494 u91 91) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2344 u111 111),(R Z6458 u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3503,Z7240,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7508 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u114 114),(R Z4957 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1739,(R Z5775 u114 114),Z1739,Z1739⟩,⟨(R u53 Z2754 53),Z6796,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z302,(R Z4193 u91 91),Z7748,Z302⟩,⟨Z1118,(R Z5184 u124 124),Z1118,Z1118⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u121 Z2945 121),(R Z6937 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,(R Z4520 u103 103),Z512,Z512⟩,⟨(R u121 Z1280 121),(R Z5368 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z6242,Z2183,Z2183⟩,⟨Z3331,(R Z7103 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R Z675 u46 46),(R Z4764 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1496 u95 95),Z5547,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u47 Z2415 47),Z6538,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3581,Z7320,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,Z7573,(R u4 Z158 4)⟩,⟨(R Z969 u91 91),(R (R (R Z5039 u48 48) u112 112) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1813 u103 103),(R Z5802 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2807 53),Z6829,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1138,(R Z5217 u91 91),Z1138,Z1138⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨Z2999,Z6975,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4622 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R Z5403 u114 114),Z1328,Z1328⟩,⟨Z2225,Z6310,Z2225,Z2225⟩,⟨Z3388,(R Z7133 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4799 u78 78) u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z1526 u32 32),Z5582,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩,⟨Z3611,(R Z7379 u46 46),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7429,(R u1 Z12 1)⟩,⟨(R Z780 u48 48),(R (R (R Z4884 u48 48) u78 78) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1572,(R Z5720 u103 103),Z1572,Z1572⟩,⟨(R u52 Z2683 52),Z6726,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4032 u78 78),Z7646,(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),Z5084,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R (R Z5843 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2899 128),Z6888,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4341 u48 48) u91 91) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1205,Z5291,Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z6124,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7038,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,(R (R Z4671 u48 48) u112 112),Z599,Z599⟩,⟨Z1364,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1364,Z1364⟩,⟨(R Z2290 u112 112),Z6402,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3471,Z7205,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7461,(R u65 Z32 65)⟩,⟨Z869,(R (R Z4914 u48 48) u112 112),Z869,Z869⟩,⟨(R u1 Z1663 1),Z5756,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),Z6769,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z257,Z4134,(R Z7700 u95 95),Z257⟩,⟨Z1090,Z5153,Z1090,Z1090⟩,⟨Z1937,Z5865,Z1937,Z1937⟩,⟨(R u121 Z2933 121),Z6912,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z461,(R (R Z4394 u48 48) u112 112),Z461,Z461⟩,⟨(R u96 Z1228 96),(R Z5311 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2163,Z6186,Z2163,Z2163⟩,⟨Z3209,Z7076,Z3209,Z3209⟩⟩,⟨⟨(R Z649 u78 78),(R Z4728 u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1453,(R (R Z5500 u91 91) u124 124),Z1453,Z1453⟩,⟨Z2379,Z6474,Z2379,Z2379⟩,⟨Z3531,Z7251,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,Z7516,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R Z5003 u103 103),Z935,Z935⟩,⟨(R Z1761 u114 114),(R Z5780 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2758 53),Z6801,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z307,(R Z4210 u103 103),(R Z7755 u46 46),Z307⟩,⟨Z1124,(R Z5191 u124 124),Z1124,Z1124⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R u57 Z2949 57),(R Z6942 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z518,(R (R Z4530 u103 103) u114 114),Z518,Z518⟩,⟨Z1300,(R (R Z5375 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2187,(R Z6258 u95 95),Z2187,Z2187⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨Z706,(R (R (R Z4777 u48 48) u78 78) u112 112),Z706,Z706⟩,⟨Z1500,(R (R Z5559 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u47 Z2419 47),Z6550,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3586,(R Z7334 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,Z7582,(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R Z5044 u114 114) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5808 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2817 53),Z6840,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4270 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1155,(R Z5224 u103 103),Z1155,Z1155⟩,⟨(R Z2056 u48 48),Z6054,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3003 57),Z6982,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,Z5408,Z1335,Z1335⟩,⟨(R Z2237 u111 111),Z6322,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3415,(R Z7159 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z722,(R Z4822 u78 78),Z722,Z722⟩,⟨Z1531,(R (R Z5673 u48 48) u112 112),Z1531,Z1531⟩,⟨(R Z2661 u116 116),Z6630,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3633,Z7399,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,Z7438,(R u1 Z17 1)⟩,⟨(R u96 Z790 96),(R (R (R Z4888 u48 48) u78 78) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1643 96),(R Z5731 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2722 53),Z6734,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4052,(R Z7655 u95 95),(R u65 Z212 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R Z6892 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4346 u91 91) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R (R (R Z5295 u48 48) u112 112) u124 124),Z1209,Z1209⟩,⟨(R u121 Z2121 121),(R Z6134 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7047,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z619,(R Z4678 u114 114),Z619,Z619⟩,⟨Z1396,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1396,Z1396⟩,⟨(R (R Z2294 u112 112) u124 124),Z6418,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,Z7474,(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z4927,Z887,Z887⟩,⟨(R u65 Z1698 65),Z5766,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),Z6780,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4158,(R Z7723 u46 46),(R Z276 u78 78)⟩,⟨Z1101,(R (R Z5173 u48 48) u112 112),Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5903,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2937 121),Z6920,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z470,Z4406,Z470,Z470⟩,⟨(R u57 Z1242 57),(R Z5326 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2174,Z6202,Z2174,Z2174⟩,⟨(R (R Z3263 u95 95) u111 111),Z7085,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z655,(R (R (R Z4744 u48 48) u78 78) u112 112),Z655,Z655⟩,⟨Z1470,(R (R Z5507 u91 91) u124 124),Z1470,Z1470⟩,⟨(R Z2395 u112 112),(R Z6498 u95 95),(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3546,(R Z7259 u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,Z7526,(R u4 Z144 4)⟩,⟨Z942,Z5019,Z942,Z942⟩,⟨Z1765,(R Z5793 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z6809 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4227 u48 48) u112 112),(R Z7776 u95 95),(R Z329 u103 103)⟩,⟨Z1128,(R (R Z5201 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨(R u57 Z2953 57),Z6961,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,(R (R Z4562 u48 48) u112 112),Z532,Z532⟩,⟨Z1311,(R (R Z5390 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u47 Z2194 47),Z6274,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3357,Z7120,Z3357,Z3357⟩⟩,⟨⟨Z710,(R (R Z4784 u78 78) u91 91),Z710,Z710⟩,⟨Z1508,(R (R (R Z5566 u48 48) u112 112) u114 114),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6570 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,(R Z7344 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3950 u114 114),(R Z7599 u95 95),(R u68 Z167 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5055 u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2821 53),(R Z6844 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4286 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨(R (R Z2078 u103 103) u112 112),Z6070,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3013 57),Z6995,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4655 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,Z5414,Z1339,Z1339⟩,⟨(R Z2241 u111 111),(R Z6334 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3422,(R Z7179 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z732,(R (R Z4843 u78 78) u114 114),Z732,Z732⟩,⟨(R u96 Z1539 96),(R (R Z5689 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u52 Z2669 52),(R Z6658 u46 46),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3641,Z7405,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7414 u95 95),(R u1 Z5 1)⟩,⟨(R Z753 u111 111),(R (R (R Z4861 u48 48) u78 78) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1565,Z5698,Z1565,Z1565⟩,⟨(R u52 Z2674 52),Z6716,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3986 u78 78),(R Z7634 u95 95),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z5070 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5836 u124 124),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2845 117),Z6864,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4298,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1179 u95 95),(R Z5258 u103 103),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2083,(R Z6088 u46 46),Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R Z7004 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4660 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,(R (R Z5428 u91 91) u124 124),Z1346,Z1346⟩,⟨(R Z2265 u48 48),Z6362,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3430,Z7191,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3733,Z7447,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4894 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2731 53),Z6742,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R (R Z4094 u48 48) u112 112),(R Z7669 u46 46),Z225⟩,⟨(R u117 Z1065 117),Z5111,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),(R (R Z5852 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4366 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),(R Z5302 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2136,(R Z6153 u46 46),Z2136,Z2136⟩,⟨(R (R Z3182 u46 46) u64 64),Z7060,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z640,(R Z4697 u124 124),Z640,Z640⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2328,Z6450,Z2328,Z2328⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,Z7502,(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R (R Z4945 u48 48) u112 112),Z901,Z901⟩,⟨Z1735,(R (R Z5772 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u117 Z2750 117),Z6787,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z290,(R Z4178 u124 124),(R (R Z7737 u46 46) u95 95),Z290⟩,⟨Z1113,(R Z5179 u114 114),Z1113,Z1113⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨(R u121 Z2942 121),Z6934,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4490 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5356 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2179,(R Z6220 u46 46),Z2179,Z2179⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7095,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z664,(R Z4754 u78 78),Z664,Z664⟩,⟨Z1481,(R Z5540 u103 103),Z1481,Z1481⟩,⟨(R u47 Z2412 47),(R Z6518 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3568,(R Z7303 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,Z7567,(R u4 Z155 4)⟩,⟨Z966,(R (R (R Z5036 u48 48) u112 112) u114 114),Z966,Z966⟩,⟨Z1790,(R (R (R Z5799 u48 48) u112 112) u124 124),Z1790,Z1790⟩,⟨(R u117 Z2788 117),Z6823,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4246,Z7803,(R u4 Z335 4)⟩,⟨Z1135,(R Z5214 u91 91),Z1135,Z1135⟩,⟨(R u47 Z1988 47),(R Z6016 u46 46),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u121 Z2979 121),Z6971,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4594 u48 48) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1320,(R (R (R Z5400 u48 48) u112 112) u124 124),Z1320,Z1320⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨Z3382,Z7129,Z3382,Z3382⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4796 u78 78) u124 124),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1519,(R (R Z5571 u48 48) u112 112),Z1519,Z1519⟩,⟨Z2585,(R (R Z6585 u46 46) u95 95),Z2585,Z2585⟩,⟨Z3601,(R Z7365 u95 95),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,Z7424,(R u1 Z9 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R (R Z4873 u78 78) u124 124),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1569,(R Z5717 u103 103),Z1569,Z1569⟩,⟨(R u52 Z2679 52),Z6720,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4016 u78 78),(R Z7643 u95 95),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),Z5078,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2878 52),Z6884,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨Z1186,(R (R Z5278 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u57 Z2097 57),Z6114,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7012 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4667 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1352,(R (R Z5454 u91 91) u103 103),Z1352,Z1352⟩,⟨Z2270,Z6378,Z2270,Z2270⟩,⟨Z3458,Z7197,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7455 u95 95),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4899 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5751 u103 103) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2737 117),(R Z6755 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z4122,(R Z7693 u46 46),Z250⟩,⟨Z1076,(R (R (R Z5141 u48 48) u103 103) u112 112),Z1076,Z1076⟩,⟨Z1924,(R Z5859 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2930 121),Z6907,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨(R u96 Z1222 96),(R Z5307 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z6174,Z2151,Z2151⟩,⟨(R u128 Z3198 128),Z7071,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4722 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5495 u91 91) u114 114),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2345 u111 111),Z6462,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,Z7512,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u114 114),(R (R (R Z4959 u48 48) u91 91) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1743,(R (R Z5776 u114 114) u124 124),Z1743,Z1743⟩,⟨(R u53 Z2755 53),(R Z6797 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z303,(R Z4194 u91 91),Z7749,Z303⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨Z1968,Z5978,Z1968,Z1968⟩,⟨Z2946,Z6939,Z2946,Z2946⟩⟩,⟨⟨Z514,(R (R (R Z4526 u48 48) u103 103) u112 112),Z514,Z514⟩,⟨(R Z1282 u91 91),(R Z5369 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2184,Z6246,Z2184,Z2184⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4765 u78 78) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1497 u95 95),Z5549,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u47 Z2416 47),Z6542,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3582,(R Z7323 u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R Z7574 u46 46),(R u68 Z160 68)⟩,⟨Z970,(R (R Z5040 u48 48) u112 112),Z970,Z970⟩,⟨(R Z1814 u103 103),(R Z5803 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2808 53),Z6831,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4254 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,(R Z5218 u91 91),Z1146,Z1146⟩,⟨(R Z2052 u48 48),Z6042,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3000 57),Z6976,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4626 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,(R Z5404 u114 114),Z1329,Z1329⟩,⟨Z2230,Z6312,Z2230,Z2230⟩,⟨Z3390,(R Z7137 u95 95),Z3390,Z3390⟩⟩,⟨⟨Z719,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112),Z719,Z719⟩,⟨(R u96 Z1527 96),Z5583,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2658,Z6606,Z2658,Z2658⟩,⟨Z3613,(R Z7384 u46 46),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7430 u46 46),(R u1 Z13 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R Z4885 u48 48) u78 78) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1573,(R Z5721 u103 103),Z1573,Z1573⟩,⟨(R u52 Z2684 52),(R Z6727 u46 46),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4034 u78 78),Z7647,(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),Z5086,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1865 u116 116),(R (R (R Z5844 u48 48) u112 112) u124 124),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u128 Z2900 128),Z6889,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1206 u32 32),(R (R (R Z5292 u48 48) u112 112) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7042,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z602,(R (R Z4672 u48 48) u112 112),Z602,Z602⟩,⟨Z1365,(R (R Z5467 u91 91) u114 114),Z1365,Z1365⟩,⟨(R (R Z2291 u112 112) u124 124),Z6406,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3472,(R Z7206 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7468,(R u65 Z33 65)⟩,⟨Z871,Z4920,Z871,Z871⟩,⟨(R u1 Z1666 1),Z5757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2741 117),(R Z6770 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z264,Z4142,(R (R Z7701 u46 46) u95 95),Z264⟩,⟨Z1093,(R (R Z5158 u48 48) u112 112),Z1093,Z1093⟩,⟨(R Z1945 u46 46),(R Z5867 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6913 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z462,(R (R Z4395 u48 48) u112 112),Z462,Z462⟩,⟨Z1231,Z5312,Z1231,Z1231⟩,⟨Z2164,Z6190,Z2164,Z2164⟩,⟨Z3211,Z7077,Z3211,Z3211⟩⟩,⟨⟨(R Z650 u78 78),Z4732,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1458,(R Z5502 u91 91),Z1458,Z1458⟩,⟨Z2380,(R Z6478 u46 46),Z2380,Z2380⟩,⟨Z3536,Z7252,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R Z7518 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,(R (R (R Z5005 u48 48) u103 103) u112 112),Z938,Z938⟩,⟨(R Z1762 u114 114),(R Z5783 u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2759 53),(R Z6802 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z310,Z4214,(R Z7759 u46 46),Z310⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨(R u57 Z2950 57),Z6947,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z519,(R (R Z4542 u103 103) u124 124),Z519,Z519⟩,⟨Z1302,(R Z5376 u114 114),Z1302,Z1302⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨Z3352,(R Z7114 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z707,(R Z4780 u78 78),Z707,Z707⟩,⟨Z1505,Z5562,Z1505,Z1505⟩,⟨(R u47 Z2420 47),(R Z6553 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3587,Z7337,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7588 u95 95),(R u68 Z164 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z5045 u114 114),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u4 Z1822 4),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),Z6841,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4272 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1158,Z5225,Z1158,Z1158⟩,⟨Z2068,Z6058,Z2068,Z2068⟩,⟨(R u57 Z3010 57),(R Z6983 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4651 u48 48) u112 112) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,(R Z5409 u124 124),Z1336,Z1336⟩,⟨(R Z2238 u111 111),Z6326,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3417,(R Z7163 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u47 Z723 47),(R Z4824 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1533,Z5686,Z1533,Z1533⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3635,Z7400,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,Z7439,(R u1 Z18 1)⟩,⟨(R u96 Z792 96),(R (R Z4889 u78 78) u114 114),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1644 96),(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2724 53),Z6736,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4056,(R (R Z7656 u46 46) u95 95),(R u65 Z213 65)⟩,⟨(R u117 Z1058 117),(R Z5100 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1883 53),(R (R Z5848 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2916 57),Z6893,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4354 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2123 121),Z6138,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3158,(R Z7049 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z621,(R (R Z4681 u114 114) u124 124),Z621,Z621⟩,⟨Z1397,(R Z5484 u91 91),Z1397,Z1397⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3491,Z7221,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,(R Z7475 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,Z4929,Z888,Z888⟩,⟨Z1706,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1706,Z1706⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,(R (R Z4164 u48 48) u112 112),(R Z7733 u95 95),Z277⟩,⟨Z1105,(R (R Z5174 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1952,Z5923,Z1952,Z1952⟩,⟨(R u121 Z2938 121),Z6921,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z476,(R Z4410 u124 124),Z476,Z476⟩,⟨(R u57 Z1248 57),(R Z5329 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨(R u128 Z3292 128),(R Z7086 u95 95),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z657,(R (R Z4745 u78 78) u114 114),Z657,Z657⟩,⟨Z1471,(R Z5508 u91 91),Z1471,Z1471⟩,⟨(R (R Z2396 u78 78) u112 112),Z6502,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3547,(R Z7260 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,(R Z7527 u46 46),(R u4 Z147 4)⟩,⟨Z944,(R (R Z5022 u48 48) u112 112),Z944,Z944⟩,⟨Z1782,Z5795,Z1782,Z1782⟩,⟨(R u53 Z2763 53),(R Z6814 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4228 u48 48) u112 112),(R (R Z7778 u46 46) u95 95),(R Z330 u103 103)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z1976,Z6002,Z1976,Z1976⟩,⟨(R u57 Z2954 57),Z6964,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4563 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1313,(R Z5391 u114 114),Z1313,Z1313⟩,⟨(R u47 Z2196 47),(R Z6278 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3359,Z7122,Z3359,Z3359⟩⟩,⟨⟨Z711,(R Z4785 u78 78),Z711,Z711⟩,⟨Z1509,(R (R Z5567 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6574 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,(R Z7349 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,(R Z7600 u95 95),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R Z5058 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R (R Z5821 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),(R Z6850 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4287 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R Z5232 u124 124),Z1174,Z1174⟩,⟨(R Z2079 u103 103),Z6074,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3014 57),(R Z6997 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4656 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,(R Z5416 u124 124),Z1340,Z1340⟩,⟨Z2242,(R Z6336 u46 46),Z2242,Z2242⟩,⟨Z3424,(R Z7184 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z733,(R Z4844 u78 78),Z733,Z733⟩,⟨(R u96 Z1541 96),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u52 Z2670 52),(R Z6660 u46 46),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3642,(R Z7407 u46 46),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7417,(R u1 Z6 1)⟩,⟨(R (R Z754 u95 95) u111 111),(R (R (R Z4869 u48 48) u78 78) u112 112),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨Z1566,(R Z5699 u124 124),Z1566,Z1566⟩,⟨(R u52 Z2675 52),Z6717,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3987 u78 78),Z7635,(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),Z5072,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5837,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2847 117),Z6869,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4302 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z5261 u48 48) u103 103) u112 112),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2086 57),Z6102,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u52 Z3067 52),(R (R Z7005 u46 46) u95 95),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,(R Z5429 u91 91),Z1347,Z1347⟩,⟨Z2266,(R Z6366 u95 95),Z2266,Z2266⟩,⟨Z3441,Z7192,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7448,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4895 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2732 53),(R Z6744 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,(R (R Z4096 u48 48) u112 112),(R Z7674 u46 46),Z228⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R (R Z5854 u114 114) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4368 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1217 96),Z5303,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2138,(R Z6154 u46 46),Z2138,Z2138⟩,⟨(R Z3183 u46 46),Z7062,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z641,Z4706,Z641,Z641⟩,⟨(R Z1420 u32 32),(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2330,Z6454,Z2330,Z2330⟩,⟨Z3500,Z7238,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,Z7506,(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,Z4951,Z911,Z911⟩,⟨Z1736,(R (R Z5773 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u117 Z2751 117),(R Z6789 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,Z4182,Z7741,Z291⟩,⟨Z1114,(R Z5182 u114 114),Z1114,Z1114⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨(R u121 Z2943 121),Z6935,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4498,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5363 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z6234,Z2180,Z2180⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨Z666,(R (R (R Z4761 u48 48) u78 78) u112 112),Z666,Z666⟩,⟨Z1490,(R (R Z5544 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u47 Z2413 47),(R Z6520 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3574,Z7310,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,Z7568,(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R (R Z5037 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R (R Z5800 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u117 Z2789 117),Z6824,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4249,(R Z7819 u46 46),(R u4 Z339 4)⟩,⟨Z1136,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1136,Z1136⟩,⟨(R u47 Z1995 47),Z6030,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2982 121),Z6972,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z546,(R (R Z4596 u48 48) u112 112),Z546,Z546⟩,⟨Z1325,(R (R Z5401 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2223,Z6304,Z2223,Z2223⟩,⟨Z3385,Z7131,Z3385,Z3385⟩⟩,⟨⟨Z716,(R Z4797 u78 78),Z716,Z716⟩,⟨Z1520,(R Z5576 u114 114),Z1520,Z1520⟩,⟨Z2613,(R (R Z6586 u46 46) u95 95),Z2613,Z2613⟩,⟨Z3606,(R (R Z7366 u46 46) u95 95),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R Z7425 u95 95),(R u1 Z10 1)⟩,⟨Z758,(R (R (R Z4876 u48 48) u78 78) u112 112),Z758,Z758⟩,⟨Z1570,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1570,Z1570⟩,⟨(R u52 Z2680 52),Z6721,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4024 u48 48) u78 78) u112 112),Z7644,(R u1 Z180 1)⟩,⟨(R Z1018 u116 116),Z5080,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1857 68),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2893 128),Z6886,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4326 u91 91) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R Z5285 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2099 57),Z6118,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4669 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),Z1358,Z1358⟩,⟨Z2272,Z6382,Z2272,Z2272⟩,⟨Z3469,(R Z7198 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7456 u95 95),(R u65 Z30 65)⟩,⟨Z859,(R (R Z4902 u78 78) u124 124),Z859,Z859⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5754 u48 48) u112 112),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u117 Z2738 117),(R Z6760 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z4126,(R Z7697 u95 95),Z251⟩,⟨Z1087,(R (R Z5150 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1928,(R (R Z5860 u114 114) u124 124),Z1928,Z1928⟩,⟨(R u121 Z2931 121),(R Z6908 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z447,Z4388,Z447,Z447⟩,⟨(R u96 Z1223 96),Z5309,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2159 u46 46),Z6178,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z3199 128),Z7072,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4724 u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1447,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1447,Z1447⟩,⟨Z2346,Z6466,Z2346,Z2346⟩,⟨Z3527,(R Z7248 u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R Z7513 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z916 u114 114),(R (R Z4972 u48 48) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1749,(R Z5777 u114 114),Z1749,Z1749⟩,⟨(R u53 Z2756 53),Z6798,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z304,Z4198,(R Z7750 u46 46),Z304⟩,⟨Z1121,Z5188,Z1121,Z1121⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6940,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R (R (R Z4528 u48 48) u103 103) u112 112),Z515,Z515⟩,⟨Z1288,(R Z5371 u103 103),Z1288,Z1288⟩,⟨Z2185,Z6250,Z2185,Z2185⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩,⟨⟨(R Z677 u46 46),(R Z4766 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1498,(R (R Z5552 u48 48) u112 112),Z1498,Z1498⟩,⟨(R u47 Z2417 47),Z6546,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3583,(R Z7328 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,Z7578,(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R (R Z5041 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R (R Z5804 u114 114) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2809 53),(R Z6835 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,(R (R Z5219 u91 91) u124 124),Z1151,Z1151⟩,⟨Z2053,Z6046,Z2053,Z2053⟩,⟨(R u57 Z3001 57),Z6977,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4638 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,(R (R Z5405 u114 114) u124 124),Z1330,Z1330⟩,⟨Z2235,(R Z6314 u95 95),Z2235,Z2235⟩,⟨Z3412,(R Z7139 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4811 u78 78) u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1528 96),(R Z5585 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2659,Z6610,Z2659,Z2659⟩,⟨Z3620,(R Z7388 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z7434,(R u1 Z14 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1574 u32 32),(R Z5724 u103 103),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u52 Z2690 52),Z6732,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4038 u78 78) u124 124),(R Z7648 u46 46),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),Z5087,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R Z5845 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u128 Z2905 128),Z6890,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4343 u48 48) u91 91) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R Z5293 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2117 121),Z6130,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7043,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z607,(R Z4674 u114 114),Z607,Z607⟩,⟨Z1367,(R Z5471 u91 91),Z1367,Z1367⟩,⟨(R Z2292 u124 124),Z6410,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3475,Z7215,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7469,(R u65 Z34 65)⟩,⟨Z882,Z4921,Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5758 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6773,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z270,(R Z4146 u103 103),Z7706,Z270⟩,⟨Z1098,(R (R Z5165 u48 48) u112 112),Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z5868,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2935 121),Z6917,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z464,(R (R Z4396 u48 48) u112 112),Z464,Z464⟩,⟨Z1235,(R Z5313 u91 91),Z1235,Z1235⟩,⟨Z2166,Z6194,Z2166,Z2166⟩,⟨(R Z3233 u64 64),(R Z7078 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z653,(R (R Z4740 u78 78) u103 103),Z653,Z653⟩,⟨Z1461,(R (R Z5503 u91 91) u124 124),Z1461,Z1461⟩,⟨Z2382,(R Z6480 u46 46),Z2382,Z2382⟩,⟨Z3540,(R Z7253 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R Z7522 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R Z5011 u103 103),Z940,Z940⟩,⟨(R Z1763 u114 114),(R Z5787 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2760 53),Z6806,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z321,Z4222,(R Z7771 u95 95),Z321⟩,⟨Z1126,(R Z5193 u91 91),Z1126,Z1126⟩,⟨Z1973,Z5992,Z1973,Z1973⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z523,(R Z4548 u103 103),Z523,Z523⟩,⟨Z1305,Z5378,Z1305,Z1305⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩,⟨⟨Z708,(R Z4782 u78 78),Z708,Z708⟩,⟨Z1506,Z5564,Z1506,Z1506⟩,⟨(R u47 Z2421 47),(R Z6554 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3589,(R Z7339 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,Z7591,(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R Z5046 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z5818 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),Z6842,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4274,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,(R (R Z5228 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2072,Z6062,Z2072,Z2072⟩,⟨(R u57 Z3011 57),(R Z6992 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4652 u48 48) u112 112) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,Z5411,Z1337,Z1337⟩,⟨Z2239,Z6329,Z2239,Z2239⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩,⟨⟨(R u47 Z724 47),(R Z4825 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1535,(R (R (R Z5687 u48 48) u112 112) u114 114),Z1535,Z1535⟩,⟨(R u52 Z2667 52),(R Z6638 u46 46),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3637,Z7401,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7440 u46 46),(R u65 Z20 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z4890 u78 78) u114 114),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2725 53),Z6738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4060,Z7661,(R u65 Z214 65)⟩,⟨(R u117 Z1059 117),(R Z5101 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R (R Z5849 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),Z6896,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4358 u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1211,(R (R Z5297 u48 48) u112 112),Z1211,Z1211⟩,⟨(R u121 Z2125 121),Z6142,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7053,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z637,(R Z4686 u114 114),Z637,Z637⟩,⟨Z1398,(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114),Z1398,Z1398⟩,⟨(R u47 Z2310 47),Z6426,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3493,Z7227,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7479 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z890,(R (R Z4930 u48 48) u112 112),Z890,Z890⟩,⟨Z1712,(R (R Z5769 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u117 Z2747 117),Z6783,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4166 u114 114),(R Z7734 u95 95),(R Z279 u78 78)⟩,⟨Z1107,(R (R (R Z5175 u48 48) u112 112) u124 124),Z1107,Z1107⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨(R u121 Z2939 121),(R Z6923 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z482,Z4414,Z482,Z482⟩,⟨(R u57 Z1253 57),(R (R Z5333 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7087,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z658,(R Z4750 u78 78),Z658,Z658⟩,⟨Z1472,(R (R Z5525 u48 48) u112 112),Z1472,Z1472⟩,⟨(R (R Z2397 u78 78) u112 112),Z6506,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3548,Z7272,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R Z7534 u95 95),(R u4 Z152 4)⟩,⟨Z950,Z5028,Z950,Z950⟩,⟨Z1787,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1787,Z1787⟩,⟨(R u117 Z2782 117),Z6818,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4230 u114 114),(R (R Z7787 u46 46) u95 95),(R Z332 u103 103)⟩,⟨Z1130,Z5207,Z1130,Z1130⟩,⟨(R u47 Z1982 47),Z6006,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2955 57),Z6965,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z541,(R Z4566 u114 114),Z541,Z541⟩,⟨Z1316,(R (R (R Z5397 u48 48) u112 112) u114 114),Z1316,Z1316⟩,⟨Z2198,(R Z6280 u46 46),Z2198,Z2198⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩,⟨⟨(R u47 Z712 47),(R (R (R Z4792 u48 48) u78 78) u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1510,(R (R Z5568 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6578 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,(R Z7353 u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3958,(R (R Z7601 u46 46) u95 95),(R u68 Z169 68)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5059,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u4 Z1833 4),(R (R Z5822 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2833 117),(R Z6851 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4290 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1176 u95 95),Z5233,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6078,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3015 57),(R Z7001 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4657 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1342,Z5417,Z1342,Z1342⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨Z3425,Z7188,Z3425,Z3425⟩⟩,⟨⟨Z736,(R (R Z4846 u78 78) u124 124),Z736,Z736⟩,⟨Z1544,(R (R Z5691 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u52 Z2671 52),(R Z6673 u46 46),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3644,Z7411,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R Z7419 u46 46),(R u1 Z7 1)⟩,⟨(R (R Z755 u95 95) u111 111),(R (R Z4870 u78 78) u114 114),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨Z1567,(R (R (R Z5710 u48 48) u103 103) u112 112),Z1567,Z1567⟩,⟨(R u52 Z2677 52),Z6718,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3988 u78 78),Z7637,(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),Z5074,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2857 u103 103),(R Z6870 u46 46),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1181 u95 95),(R (R Z5270 u48 48) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2089 57),Z6106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z3072 52),Z7009,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1348,(R Z5430 u91 91),Z1348,Z1348⟩,⟨(R Z2267 u48 48),Z6370,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3451,(R Z7193 u95 95),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7449 u46 46),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4897 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2735 53),Z6749,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,(R Z4112 u124 124),(R Z7688 u95 95),Z248⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R Z5855 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2928 57),Z6905,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4374,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1219 96),(R Z5304 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2140,(R Z6156 u46 46),Z2140,Z2140⟩,⟨(R u128 Z3196 128),(R Z7064 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z644,Z4708,Z644,Z644⟩,⟨(R u96 Z1431 96),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2342 u111 111),Z6456,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3501,(R Z7239 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7507,Z88⟩,⟨(R Z913 u114 114),(R Z4956 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1738,(R Z5774 u114 114),Z1738,Z1738⟩,⟨(R u117 Z2752 117),Z6795,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z301,Z4190,(R Z7744 u46 46),Z301⟩,⟨Z1116,Z5183,Z1116,Z1116⟩,⟨Z1965,Z5970,Z1965,Z1965⟩,⟨(R u121 Z2944 121),Z6936,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R Z4502 u124 124),Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2181,Z6238,Z2181,Z2181⟩,⟨Z3327,(R Z7098 u95 95),Z3327,Z3327⟩⟩,⟨⟨Z669,(R Z4763 u78 78),Z669,Z669⟩,⟨(R Z1495 u95 95),(R Z5545 u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u47 Z2414 47),(R Z6534 u95 95),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3575,(R Z7316 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,Z7572,(R u4 Z157 4)⟩,⟨(R Z968 u91 91),(R (R Z5038 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R (R Z5801 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2806,(R Z6825 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),Z4251,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,(R (R Z5216 u91 91) u114 114),Z1137,Z1137⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6973 u95 95),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4604,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R (R Z5402 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨Z3386,Z7132,Z3386,Z3386⟩⟩,⟨⟨Z717,(R Z4798 u78 78),Z717,Z717⟩,⟨(R Z1522 u32 32),(R Z5581 u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u52 Z2623 52),(R (R Z6588 u46 46) u95 95),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3610,(R Z7373 u46 46),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z7428,(R u1 Z11 1)⟩,⟨(R Z779 u32 32),(R (R (R (R Z4883 u48 48) u78 78) u112 112) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1571,(R (R Z5719 u103 103) u114 114),Z1571,Z1571⟩,⟨(R u52 Z2681 52),(R Z6722 u95 95),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4028 u78 78) u114 114),Z7645,(R u1 Z186 1)⟩,⟨Z1023,(R (R Z5081 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2894 128),Z6887,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1204 u32 32),(R Z5289 u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u57 Z2102 57),Z6122,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z595,(R (R Z4670 u48 48) u112 112),Z595,Z595⟩,⟨Z1363,(R Z5465 u91 91),Z1363,Z1363⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6386 u46 46),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3470,Z7204,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7457 u46 46) u95 95),(R u65 Z31 65)⟩,⟨Z864,(R Z4903 u78 78),Z864,Z864⟩,⟨Z1659,(R Z5755 u114 114),Z1659,Z1659⟩,⟨(R u117 Z2739 117),Z6764,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,(R Z4130 u91 91),(R Z7699 u95 95),Z254⟩,⟨Z1088,(R Z5151 u114 114),Z1088,Z1088⟩,⟨Z1931,(R (R Z5861 u114 114) u124 124),Z1931,Z1931⟩,⟨(R u121 Z2932 121),Z6910,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,Z4390,Z459,Z459⟩,⟨(R u96 Z1226 96),(R Z5310 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2161 u46 46),Z6182,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 Z3200 128),(R Z7073 u95 95),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4726 u124 124),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1450,(R (R Z5498 u91 91) u114 114),Z1450,Z1450⟩,⟨(R Z2347 u111 111),Z6470,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3530,Z7250,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z7514,(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,Z4978,Z917,Z917⟩,⟨Z1760,(R Z5778 u114 114),Z1760,Z1760⟩,⟨(R u53 Z2757 53),Z6800,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z306,Z4206,Z7754,Z306⟩,⟨Z1123,Z5189,Z1123,Z1123⟩,⟨Z1970,Z5984,Z1970,Z1970⟩,⟨(R u57 Z2948 57),Z6941,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z517,(R (R Z4529 u103 103) u114 114),Z517,Z517⟩,⟨Z1299,Z5373,Z1299,Z1299⟩,⟨Z2186,Z6254,Z2186,Z2186⟩,⟨Z3341,(R Z7109 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4769 u78 78) u91 91),Z705,Z705⟩,⟨(R Z1499 u95 95),(R Z5556 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u47 Z2418 47),Z6549,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3585,Z7333,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R Z7579 u95 95),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z5042 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),Z5807,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2810 53),(R Z6839 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1153,(R Z5220 u91 91),Z1153,Z1153⟩,⟨(R Z2055 u48 48),Z6050,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3002 57),(R Z6978 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4649 u48 48) u112 112) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,(R Z5407 u114 114),Z1331,Z1331⟩,⟨(R Z2236 u111 111),Z6318,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3413,(R (R Z7141 u46 46) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u96 Z1530 96),Z5586,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2660 u116 116),(R Z6614 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3632,Z7398,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7435 u95 95),(R u1 Z15 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R (R Z4887 u48 48) u78 78) u112 112),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1578 u32 32),(R (R (R Z5725 u48 48) u103 103) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u53 Z2721 53),Z6733,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4042 u78 78),(R Z7654 u95 95),(R u65 Z208 65)⟩,⟨(R u117 Z1053 117),(R Z5088 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),(R (R Z5846 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2908 u116 116),Z6891,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R Z5294 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2119 121),Z6132,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7044 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z609,(R Z4676 u114 114),Z609,Z609⟩,⟨Z1394,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6414 u95 95),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3488,Z7217,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R Z7470 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4923,Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R Z5761 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),(R Z6775 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4150,(R Z7708 u46 46),(R Z275 u78 78)⟩,⟨Z1100,(R (R (R Z5172 u48 48) u112 112) u114 114),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5895,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2936 121),Z6919,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z466,(R Z4398 u114 114),Z466,Z466⟩,⟨(R u57 Z1239 57),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,(R Z6198 u95 95),Z2173,Z2173⟩,⟨(R u128 Z3242 128),Z7083,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z654,(R Z4743 u78 78),Z654,Z654⟩,⟨Z1469,(R Z5504 u91 91),Z1469,Z1469⟩,⟨Z2391,Z6494,Z2391,Z2391⟩,⟨Z3545,(R Z7257 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,Z7525,(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R (R Z5014 u48 48) u112 112),Z941,Z941⟩,⟨(R Z1764 u114 114),(R (R Z5789 u48 48) u112 112),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2761 53),Z6808,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z328,(R (R Z4226 u48 48) u112 112),(R (R Z7772 u46 46) u95 95),Z328⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨Z1974,(R Z5994 u95 95),Z1974,Z1974⟩,⟨(R u57 Z2952 57),Z6960,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z526,(R (R Z4561 u48 48) u112 112),Z526,Z526⟩,⟨Z1310,(R (R Z5383 u48 48) u112 112),Z1310,Z1310⟩,⟨Z2193,Z6270,Z2193,Z2193⟩,⟨Z3355,(R Z7119 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z709 47),(R Z4783 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1507,Z5565,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6556 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,Z7343,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3930 u103 103),(R Z7593 u46 46),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z5048 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R Z5819 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z6843,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4282,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1165,(R Z5229 u114 114),Z1165,Z1165⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6066 u95 95),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),Z6994,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4654 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R Z5412 u124 124),Z1338,Z1338⟩,⟨(R Z2240 u111 111),Z6330,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3420,Z7178,Z3420,Z3420⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4842 u48 48) u78 78) u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1537 96),(R (R Z5688 u48 48) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u52 Z2668 52),Z6654,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3639,(R Z7402 u95 95),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R Z7444 u95 95),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1646 96),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2726 53),(R Z6739 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4064 u91 91),(R Z7663 u46 46),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),Z5107,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1887 53),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2920 57),(R Z6897 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4362 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5299 u114 114),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6146,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3180 u64 64),Z7058,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z638,(R Z4690 u114 114),Z638,Z638⟩,⟨(R Z1415 u32 32),(R (R (R Z5489 u48 48) u91 91) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2320 u46 46),Z6430,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3495,Z7228,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,Z7491,(R u68 (R u65 Z62 65) 68)⟩,⟨Z892,Z4936,Z892,Z892⟩,⟨Z1729,(R (R Z5770 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R Z6784 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4174,(R Z7735 u95 95),(R Z280 u78 78)⟩,⟨Z1108,(R (R Z5176 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u121 Z2940 121),(R Z6928 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4416,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1254 57),Z5338,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2177,Z6214,Z2177,Z2177⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7089,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z660,(R Z4752 u78 78),Z660,Z660⟩,⟨Z1473,(R Z5533 u103 103),Z1473,Z1473⟩,⟨(R (R Z2398 u78 78) u112 112),Z6510,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3550,Z7297,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R (R Z7535 u46 46) u95 95),(R u4 Z153 4)⟩,⟨Z956,(R (R Z5029 u48 48) u112 112),Z956,Z956⟩,⟨Z1788,(R (R Z5797 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u117 Z2783 117),Z6819,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4238,Z7797,(R Z333 u103 103)⟩,⟨Z1131,(R Z5208 u91 91),Z1131,Z1131⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨(R u57 Z2956 57),Z6966,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4578 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1317,(R (R Z5398 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u47 Z2207 47),Z6294,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3375,(R Z7124 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z713,(R (R Z4793 u78 78) u114 114),Z713,Z713⟩,⟨Z1517,(R (R (R Z5569 u48 48) u112 112) u124 124),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6581 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,Z7356,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3978 u78 78),(R Z7623 u46 46),(R u68 Z170 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5066 u48 48) u112 112),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5823 u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2836 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4291 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1177 u95 95),Z5234,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6082,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z3036 121),(R Z7002 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4658 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1343,(R Z5421 u91 91),Z1343,Z1343⟩,⟨(R Z2263 u48 48),Z6354,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩,⟨⟨Z742,(R (R (R (R Z4852 u48 48) u78 78) u103 103) u112 112),Z742,Z742⟩,⟨(R Z1551 u78 78),(R (R Z5692 u48 48) u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u52 Z2672 52),(R Z6674 u46 46),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35676 ok35676)
