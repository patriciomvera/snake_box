import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 118757188632596) (lf 90117)) (node (lf 8412526040113556504708) (lf 963882479503720524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 12214501430) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 1022408384273760268) (lf 1859747) (lf 1859747))) (node (node (lf 1187973) (lf 3211601) (lf 990910671452045344) (lf 1187973)) (node (lf 1062946280693907620) (lf 1026940570734198874) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 15435874388) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 15234203680) (lf 2056363) (lf 2056363))) (node (node (lf 5570207763) (lf 3219847) (lf 999900278654730296) (lf 5570207763)) (node (lf 33538661834789) (lf 11543363628) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076821) (lf 1135030265090900044) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 2056252) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 1026919677798285319) (lf 120960238452816) (lf 14698111123)) (node (lf 11511308765289750364184) (lf 1008926174976098350) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189211) (lf 1135039055815114836) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905708437720) (lf 122055186694156) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1204359) (lf 3309861) (lf 8191183113528157863958) (lf 1204359)) (node (lf 8486322021408760414342) (lf 119855693643854) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 981884780365332534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563297027211302) (lf 1022431474152505358) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2885902347) (lf 3342681) (lf 828752498369429540) (lf 2885902347)) (node (lf 97318524510351) (lf 139653010219134) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271347279) (lf 131956025983066) (lf 61029271347279) (lf 61029271347279)) (node (lf 16175177933) (lf 1022431475628900388) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122323) (lf 9060384773) (lf 972881979022753852) (lf 46732801122323)) (node (lf 134702322458773) (lf 123156845674540) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470487) (lf 139646433132622) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007157) (lf 15235334214) (lf 2007157) (lf 2007157))) (node (node (lf 14966546583) (lf 981884783251111990) (lf 14966546583) (lf 14966546583)) (node (lf 136901614280857) (lf 1008906384169156660) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605909) (lf 9372026971011221946454) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 738668411193950222) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1351813) (lf 3424565) (lf 96767358402586) (lf 1351813)) (node (lf 12416524455) (lf 119852807913477) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 1135030263614505014) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 1022439171136667668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11611021453) (lf 3408231) (lf 122056797306916) (lf 11611021453)) (node (lf 1450033) (lf 1117019160485757030) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 136354877866086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735119) (lf 124805710676006) (lf 8523735119) (lf 8523735119))) (node (node (lf 118209782161559) (lf 1135001673158066220) (lf 8117450202418946539582) (lf 118209782161559)) (node (lf 30239992635415) (lf 9372080991117006307372) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 139653010145358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 14764761180) (lf 16443547829) (lf 16443547829))) (node (node (lf 19327623192) (lf 14362402902) (lf 19327623192) (lf 19327623192)) (node (lf 12819292335) (lf 8855355988668131672116) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451415) (lf 9372026973210245202010) (lf 69825364451415) (lf 69825364451415)) (node (lf 9408965512754617893054) (lf 118756785979406) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 139269) (lf 3178821) (lf 12348489760) (lf 139269)) (node (lf 26941055131661) (lf 138546787287047) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 138552156323916) (lf 44535388921925) (lf 44535388921925)) (node (lf 909355) (lf 124804904779802) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3408241) (lf 120957419880486) (lf 2214731789)) (node (lf 16174686353) (lf 9371729710346070769708) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 981896874993287244) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 1022431476971077688) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 1080959577141149742) (lf 118760409858116) (lf 5973155865)) (node (lf 135801968320663) (lf 136351119769646) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495359512) (lf 1135026961187029076) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 1080987067951743028) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 9372026978707803340900) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 96766955749396) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 84672461881366) (lf 155655)) (node (lf 56628540203047) (lf 1035940073407561804) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 125356540198966) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1253521) (lf 3375445) (lf 14764703776) (lf 1253521)) (node (lf 1062946280693858444) (lf 1080983766262743130) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 17046683732) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 124809065988128) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422773267) (lf 3441021) (lf 8191237175415384080440) (lf 3422773267)) (node (lf 33538930286613) (lf 15033794604) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 9150611993433217990732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 1022435875420307518) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 1116991671687872519) (lf 120960775323736) (lf 10403094669)) (node (lf 12416639157) (lf 1080987067549089838) (lf 12416639157) (lf 12416639157)) (node (lf 104576584816600607743361050) (lf 1008926177660452950) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905708208312) (lf 666610817155891214) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1335435) (lf 3309863) (lf 8117450180428713984022) (lf 1335435)) (node (lf 2751782949) (lf 126452763508814) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1144014369366589494) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 16845488142) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13624254603) (lf 3473755) (lf 11006345252) (lf 13624254603)) (node (lf 131403519221903) (lf 1080989262411497479) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 15302656100) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 15235055652) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 819749699107340332) (lf 13153894460) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 1008923975818592300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1117010363385823310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 124808529248336) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819030159) (lf 1135007170581987382) (lf 12819030159) (lf 12819030159)) (node (lf 68723570810925) (lf 12080283700) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218715) (lf 1035951074228093018) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105000128732) (lf 91268994875406) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 188423) (lf 3178809) (lf 114359544709146) (lf 188423)) (node (lf 828759099802173604) (lf 125353251864660) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564335817) (lf 9371981917422762115126) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 1022407285433204758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3211625) (lf 101166210285606) (lf 1171471)) (node (lf 11216124826914795094032) (lf 1144040758250029158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556881) (lf 138554572243056) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 124806381404208) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429905047) (lf 918829990421299246) (lf 8191327250706466537534) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 9371756733043346669614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1144040757645852750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 1859688) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (node (lf 12819308721) (lf 123157382545460) (lf 12819308721) (lf 12819308721)) (node (lf 123710025195735) (lf 1080989269927788644) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 9530310670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3342661) (lf 122052099407904) (lf 204817)) (node (lf 33538393350181) (lf 123159664697430) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 14630469710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 1022425977399590938) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3359091) (lf 101166881374256) (lf 5436088337)) (node (lf 3691405347) (lf 7527091331768779194412) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 1080976068271833164) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 15235219512) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393365) (lf 1144009971924451374) (lf 13154189380) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 918829987132964910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 131956428636244) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 96766418878476) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 8855464075059188760628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 9298240003512342544486) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260687) (lf 8191183112428646236180) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 10066591766) (lf 548875)) (node (lf 127005338443943) (lf 1117004866700378188) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 138550679928886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260004) (lf 124803965845516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1646745) (lf 3408215) (lf 7674593222366639472676) (lf 1646745)) (node (lf 34637904994319) (lf 1135026961791287386) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 126458199326806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 1859616) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 3359103) (lf 114361557975096) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 136350985551916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 9371981929517390020684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 124807723941956) (lf 2023603) (lf 2023603))) (node (node (lf 10335977612) (lf 12214902838) (lf 14764802140) (lf 10335977612)) (node (lf 12416639129) (lf 8855464071760653877294) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350171) (lf 9298140915524447191126) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007707) (lf 7674521152677973508110) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3359023) (lf 114359276273686) (lf 1597603)) (node (lf 3288670245) (lf 136348502523982) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1008923976489680950) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022407285298987028) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8117450188125295378468) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1117018060974129252) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 16913268860) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 124805710315558) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 94566926106668) (lf 13959299132) (lf 810731505810817156)) (node (lf 34638441930803) (lf 9371927868729675431980) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110882003) (lf 1080983764853276750) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564565) (lf 16846028880) (lf 7852564565) (lf 7852564565))) (node (node (lf 104463940632718) (lf 638981) (lf 104463940632718) (lf 104463940632718)) (node (lf 174826577117230) (lf 125356405981236) (lf 174826577117230) (lf 174826577117230)) (node (lf 16980353243) (lf 8486529214475047567450) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 936826793187835918) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1237127) (lf 3309881) (lf 855774093314916384) (lf 1237127)) (node (lf 10994466657705893576714) (lf 126452897726548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107553867) (lf 13690896460) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 936831192509579286) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745239183) (lf 3359083) (lf 11140562982) (lf 11745239183)) (node (lf 11879702697) (lf 1135043454465704056) (lf 11879702697) (lf 11879702697)) (node (lf 1080987069898653896) (lf 139654889193596) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718383) (lf 11811971120) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 95663149137925) (lf 122058542137406) (lf 2214797335)) (node (lf 101717107957911) (lf 11677581358) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 123159664312404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 78074720927756) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 1835143) (lf 11208532131) (lf 11208532131)) (node (lf 1556656) (lf 1026919677798547508) (lf 1556656) (lf 1556656)) (node (lf 15101321431) (lf 1135033564967960678) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3342663) (lf 936853181466918944) (lf 598041)) (node (lf 59927477723149) (lf 1035945570965700694) (lf 59927477723149) (lf 59927477723149)) (node (lf 59929625468941) (lf 16107044942) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941675) (lf 1022439171539320858) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3506547) (lf 107763951239216) (lf 14026940559)) (node (lf 12148170915) (lf 8043600165833586163756) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 1008926176989364300) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 124807857881148) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 918833288956182580) (lf 118760544075846) (lf 1269787)) (node (lf 31339772813353) (lf 1035923578652573742) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 1080989262411497556) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440295513) (lf 7969849200743446724620) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 125906229436579) (lf 17046683653) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 9150620987438333214772) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 9372081023002843512934) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227925) (lf 9932603412) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 90170020102166) (lf 1204357)) (node (lf 127005875298467) (lf 1144026464464650316) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 9298077847537477845046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1022407284896333838) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3178841) (lf 792723701350400036) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 125359358771207) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 139652339056726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 1022418281489170468) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 3473791) (lf 120958627840056) (lf 12013756563)) (node (lf 99517816152213) (lf 8043699245025388494892) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 9372081008709192351820) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1022435875957178438) (lf 1859795) (lf 1859795))) (node (node (lf 120956615032972) (lf 918834388602028086) (lf 120956615032972) (lf 120956615032972)) (node (lf 12416622761) (lf 9372026949020989390894) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 1144037465016746070) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 855761998686978062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3211569) (lf 10067181590) (lf 303109)) (node (lf 7046832169) (lf 139646433083399) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 8486484158687564480566) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 124804502355988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 118758262374436) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1144039658738401380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 136354743648356) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 1022431475763118118) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 1035922481221517356) (lf 14898937916) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 9371972904725949218860) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 125359358771278) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 124809066119256) (lf 16712114405) (lf 16712114405))) (node (node (lf 122058542596238) (lf 1089620) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 9150621008329054142554) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 8117459183229922230286) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 139271) (lf 3244351) (lf 936839987327189024) (lf 139271)) (node (lf 11745452195) (lf 136347495596037) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 125358016593996) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 1022439171270885398) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 3506539) (lf 8117504232420335550502) (lf 1140973581)) (node (lf 132503030833321) (lf 6641611587432091074604) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898621072) (lf 1035940071326990412) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 124806918275128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 1035923578652311559) (lf 108864805060676) (lf 3825410069)) (node (lf 135802102669463) (lf 15033810990) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 1026940568519524436) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 82472767504396) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 15436128358) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1008923976355463220) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 1144052858850623612) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 9932374036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3490125) (lf 990899676335603744) (lf 1187975)) (node (lf 97318390243469) (lf 1117010364258517078) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 14362001492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 124805575901216) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3424633) (lf 118759067680816) (lf 1204243)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 9298140910026889052236) (lf 51132995625029) (lf 51132995625029)) (node (lf 974899) (lf 15234564156) (lf 974899) (lf 974899))) (node (node (lf 155037179535370) (lf 963869285229969460) (lf 122059079008326) (lf 155037179535370)) (node (lf 66524279136281) (lf 123156979941422) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117012018962432152) (lf 1117019159478976596) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 114358605185036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229502117) (lf 112159112151116) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9372062981116543303732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 1022395190134030348) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 107762072190996) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 120956211920916) (lf 155653)) (node (lf 8412526040113757855876) (lf 981896874993221637) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 918844288368394372) (lf 117659958689846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1022413881831981068) (lf 1876069) (lf 1876069))) (node (node (lf 1253509) (lf 3244369) (lf 14496235552) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1035947769988956250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 16107044948) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 124807857881120) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3375485) (lf 12348522552) (lf 1812127763)) (node (lf 33538661834773) (lf 11543412780) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 1144037464345657420) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1022425979815510078) (lf 2056437) (lf 2056437))) (node (node (lf 14698111115) (lf 1035926879268028468) (lf 122059750096976) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 8486484154289517969454) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 1144046255204073556) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905708437688) (lf 9396092940) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1335431) (lf 3162407) (lf 101165136543766) (lf 1335431)) (node (lf 8486322024707362447494) (lf 119855827861582) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 123157516763190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1022435872199081998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9597722763) (lf 3359067) (lf 101166076067876) (lf 9597722763)) (node (lf 105015240155303) (lf 1035953267547095140) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 136354072559706) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177901) (lf 936838890701586468) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801155093) (lf 131950455947269) (lf 104460584468540) (lf 46732801155093)) (node (lf 828761849185206420) (lf 1144008871808450604) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 47834326425623) (lf 123159664312398) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389599349) (lf 16845946950) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819062927) (lf 1026920779524898870) (lf 12819062927) (lf 12819062927)) (node (lf 16711622825) (lf 8855256909476329340980) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 9298276023513268551766) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088509751603462204) (lf 90169483231246) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1613957) (lf 3408183) (lf 101165404979226) (lf 1613957)) (node (lf 11879653541) (lf 119855693643860) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1144037462869262390) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 124804502716436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758505101) (lf 3424615) (lf 11006705700) (lf 13758505101)) (node (lf 62125695688749) (lf 1144040757645852677) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 138553901154406) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 15235072038) (lf 8523735087) (lf 8523735087))) (node (node (lf 12282159251) (lf 1144008872278605868) (lf 108864402407486) (lf 12282159251)) (node (lf 34638307581975) (lf 98967723868206) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1035953265466703950) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135043461982748852) (lf 15235514460) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 19327623184) (lf 14630469637) (lf 19327623184) (lf 19327623184)) (node (lf 140200551833775) (lf 9150503893848021368884) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 9372063002007264231514) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 8191345238716696985614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204805) (lf 3195205) (lf 104457765879840) (lf 204805)) (node (lf 33538124898341) (lf 139646903238740) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 1022407285701640218) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3441009) (lf 122056931524646) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 98967589650476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933443) (lf 123158993207372) (lf 5704933443) (lf 5704933443)) (node (lf 132507057660081) (lf 1022435875017654328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 1116988374025961518) (lf 120959433146436) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 1144034160575987796) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114783975) (lf 7674584201973245181964) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1135030263480287284) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 9298276031209849946212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 7231952420594004721684) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 936831191234117654) (lf 548871)) (node (lf 88858040197222780681601030) (lf 1035940073541779532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649892996) (lf 126456051843126) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022431474018287628) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384593) (lf 3424597) (lf 14898937888) (lf 1384593)) (node (lf 1433647) (lf 1080983764853276679) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 119861129461846) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 122052435230752) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3473789) (lf 107764488110136) (lf 10134659219)) (node (lf 31339638464533) (lf 125355869110316) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 8855473095452583051340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056439) (lf 12751495230) (lf 2056439) (lf 2056439))) (node (node (lf 14832328853) (lf 1144013269854748677) (lf 122060286967896) (lf 14832328853)) (node (lf 101717107974313) (lf 1135030263077634094) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825607806998102042) (lf 8486484176279750525014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905573990584) (lf 81373390077966) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1597579) (lf 3244331) (lf 107762206408726) (lf 1597579)) (node (lf 3288670247) (lf 131950321729614) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 963870381587464246) (lf 4899528773) (lf 4899528773)) (node (lf 1071983720075411622) (lf 1022399588717477908) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403045515) (lf 3490139) (lf 7674701308757696561188) (lf 10403045515)) (node (lf 96218744414351) (lf 1080989263955099748) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 15436873830) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 16845668388) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645284720644) (lf 11543814188) (lf 999907975236206652) (lf 10182981059645284720644)) (node (lf 1098977826827436180) (lf 9371909854331165917228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 1135024762163740750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 138002668781648) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966513807) (lf 1144014369366392839) (lf 14966513807) (lf 14966513807)) (node (lf 173726931255340) (lf 117659824472116) (lf 173726931255340) (lf 173726931255340)) (node (lf 15101305051) (lf 1080987070501879898) (lf 15101305051) (lf 15101305051)) (node (lf 139105000063196) (lf 7674638246268285353998) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 319495) (lf 3211577) (lf 8117540254620284813338) (lf 319495)) (node (lf 3154485291) (lf 125351037140999) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1022408384944848918) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863553039) (lf 3228009) (lf 855775192826740774) (lf 43433863553039)) (node (lf 11216124826914660876304) (lf 1144046255204073477) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 139654083887216) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 1130517867491098672) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026202252887867526) (lf 918829990555516974) (lf 972881980096708670) (lf 7896026202252887867526)) (node (lf 93696104703966975552176150) (lf 100067235512366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1135039055815114830) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 2056296) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 1835013) (lf 2617548835) (lf 2617548835)) (node (lf 12752191664) (lf 1144013269854961716) (lf 12752191664) (lf 12752191664)) (node (lf 140202833862875) (lf 1135032465456332900) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 675621310113693716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3162439) (lf 491552) (lf 335889)) (node (lf 26941055082509) (lf 123159664713814) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 1835086) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941731) (lf 1022431474957811738) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3391859) (lf 990888681219260464) (lf 5436219409)) (node (lf 3691405331) (lf 819749695416352812) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 1117004865827668044) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 12349038648) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 819754097153851444) (lf 8117504250012521594950) (lf 14563877013)) (node (lf 9076653869361651826838) (lf 9298077843139431333934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 138553498501204) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 101164465455116) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274414891845003001860) (lf 16912523388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9150611980239078457396) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 9372026979807314968678) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326223) (lf 101165002326036) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 738672806287671318) (lf 286739)) (node (lf 127005875314855) (lf 1117004866834595916) (lf 127005875314855) (lf 127005875314855)) (node (lf 98530627489893313900199942) (lf 139650191573046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 15234859020) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1646761) (lf 3424599) (lf 747687705076613156) (lf 1646761)) (node (lf 34637770743823) (lf 1144034161046044762) (lf 34637770743823) (lf 34637770743823)) (node (lf 8117504253868195217548) (lf 131955757547606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 2056224) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 3383707) (lf 8117540271112959230008) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 138550008840236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 9150666036628746534988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056419) (lf 15235317828) (lf 2056419) (lf 2056419))) (node (node (lf 120956615032972) (lf 12214919222) (lf 14899019870) (lf 120956615032972)) (node (lf 16711622839) (lf 9371972905825460846638) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 9371927891819419615318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072827) (lf 82472901722126) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 118757322850326) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 138547391594574) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8486466144289054965814) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1022408384810631188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3514795) (lf 107763145932836) (lf 1155085)) (node (lf 131404458745999) (lf 1135032459349426276) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 17047486590) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 1022421580158320678) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 94566926155820) (lf 14496235580) (lf 1237015)) (node (lf 31339772796967) (lf 1035951071141085228) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1117012562409111630) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 990910671921840216) (lf 7852564533) (lf 7852564533))) (node (node (lf 122056126677134) (lf 1089614) (lf 122056126677134) (lf 122056126677134)) (node (lf 174830805049390) (lf 131953475846196) (lf 174830805049390) (lf 174830805049390)) (node (lf 139103322218701) (lf 9298185953719744233562) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902398014) (lf 78072305385486) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1368199) (lf 3244349) (lf 936838887815544864) (lf 1368199)) (node (lf 11745468587) (lf 131948912214021) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 117661435084876) (lf 6107521035) (lf 6107521035)) (node (lf 909421) (lf 1022431474689376278) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 3391851) (lf 7969849215037097885734) (lf 11745222795)) (node (lf 11879702673) (lf 1144050653720461432) (lf 11879702673) (lf 11879702673)) (node (lf 1008921229187940496) (lf 112155823816780) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144046262788341934) (lf 15235153968) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3825410071) (lf 981880385204600878) (lf 12751536190) (lf 3825410071)) (node (lf 105015777091751) (lf 11677630510) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1080981565829988436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 6493920523659648335884) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (node (lf 12752191664) (lf 1116991671688134708) (lf 12752191664) (lf 12752191664)) (node (lf 17114603743) (lf 1144040764222718054) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 84672327663636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3375437) (lf 104460584468512) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1035945571099918422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 16643981390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 124804905369626) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3252619) (lf 108863462883376) (lf 11879456909)) (node (lf 12148170899) (lf 1008906383632285740) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076883) (lf 8412697194487219961932) (lf 51133264076883) (lf 51133264076883)) (node (lf 958547) (lf 124808529051708) (lf 958547) (lf 958547))) (node (node (lf 155032951603210) (lf 98964972617780) (lf 8191345269503022563398) (lf 155032951603210)) (node (lf 31339772813337) (lf 1144009971320078382) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570696) (lf 1117018059967332436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 882782499758440460) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517413531813) (lf 17046741118) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 9371981916323250487348) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 9298276037806919712880) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7305766418486741418004) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 7674593214670058078230) (lf 1335429)) (node (lf 127005875364007) (lf 5637783557) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9371864823832450269238) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022408384407977998) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3211609) (lf 96768029491236) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 125359359058020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 15034171482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 124805576097828) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 3506559) (lf 122058139484216) (lf 14161240211)) (node (lf 101716973625493) (lf 8855355984270085161004) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317923927) (lf 117653516222542) (lf 65427317923927) (lf 65427317923927)) (node (lf 1859763) (lf 1022438074980466758) (lf 1859763) (lf 1859763))) (node (node (lf 14765162636) (lf 100064484245558) (lf 14765162636) (lf 14765162636)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 9371972927815693402198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 936826793187606542) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 565253) (lf 3309873) (lf 10335027226) (lf 565253)) (node (lf 7046897705) (lf 117653516222469) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 8855419040162426601526) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 1022425976996937748) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270329483268) (lf 3457381) (lf 8191345250811324891172) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 1080990363332509798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 138553766936676) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044238889312262) (lf 1080958477495304236) (lf 852028) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 9371981911925203976236) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 126458870415438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 14496325720) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581216882830) (lf 1106004) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564847) (lf 918833285265195060) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520908) (lf 9298194960918998990938) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1148555360443678910) (lf 108861181181966) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 204807) (lf 3350935) (lf 11140382752) (lf 204807)) (node (lf 11745452171) (lf 136347495596039) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 124804636934166) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 3539307) (lf 114360350015526) (lf 2214731791)) (node (lf 11879686289) (lf 95669054717996) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 1135019264605536332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 1022421581366280248) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893717) (lf 1035923580867362862) (lf 936856481612562500) (lf 5972893717)) (node (lf 100617327796375) (lf 125356003328046) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1035947767908483156) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 84671790792716) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 15436144742) (lf 12013887651) (lf 12013887651)) (node (lf 97322144410151951708749891) (lf 1008926175378751540) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 9298194966416557129828) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 7231862348601457147924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3359055) (lf 13153894432) (lf 1253511)) (node (lf 130304007577741) (lf 1135024762768031830) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 14630469716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 124805710135328) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3449251) (lf 120958090969136) (lf 1543675923)) (node (lf 33538930286643) (lf 9297978762848117375020) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 9371927886321861476428) (lf 51132995624981) (lf 51132995624981)) (node (lf 811091) (lf 811068) (lf 811091) (lf 811091))) (node (node (lf 1269907) (lf 981883683739484212) (lf 13288407110) (lf 1269907)) (node (lf 66524279119897) (lf 1135002771931168814) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 1135033558256894036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 118756651761676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641602578041397330052) (lf 112159246368844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 9372080995515052818484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 1022398488668962828) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 891794097059708948) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 122055723565076) (lf 548869)) (node (lf 1368103) (lf 123158993608780) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 119858981978166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022418279878557708) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384581) (lf 3260753) (lf 999920069864292384) (lf 1384581)) (node (lf 1062946280693907596) (lf 1035947767908483079) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 16643981396) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 124808529051680) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422740499) (lf 3391869) (lf 7969876246530466807864) (lf 3422740499)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 8486529206778466173004) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007267) (lf 1022431477373730878) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 1080962875541815348) (lf 13959495760) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 1026943872020545582) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 1135043453861691476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 7010429358823966933006) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597575) (lf 3227943) (lf 10066821142) (lf 1597575)) (node (lf 8486322024707295297670) (lf 15033475150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789254) (lf 1026920777310126134) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 124804100063246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403029131) (lf 3391835) (lf 855774093315112996) (lf 10403029131)) (node (lf 97318524477583) (lf 1035953267681312868) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 138553095848026) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980484325) (lf 1022435873675477028) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 783720902088310828) (lf 12751192124) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 123156845723692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641372183) (lf 1026938369496236110) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 972891875365814352) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966546575) (lf 1080963975053443126) (lf 14966546575) (lf 14966546575)) (node (lf 16711622809) (lf 112162266251316) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556749) (lf 9372062999808240975958) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703836) (lf 7305658328797149446158) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3424567) (lf 990876586591354906) (lf 1105927)) (node (lf 12416524453) (lf 15033475156) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9371972910223507357750) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 15234924564) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758734477) (lf 3457383) (lf 792724800862027814) (lf 13758734477)) (node (lf 62125695688721) (lf 1144040758115811430) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579145) (lf 139653412798566) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449731119) (lf 16845684774) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642899) (lf 11678031918) (lf 936853183077679166) (lf 14429642899)) (node (lf 65424633159703) (lf 1008905284254859310) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 1144039658134208590) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 14898978910) (lf 2023543) (lf 2023543))) (node (node (lf 158331889188880) (lf 14630821978) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325175) (lf 9371864822732938641460) (lf 17114325175) (lf 17114325175)) (node (lf 69825364418639) (lf 9372081016405773746266) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 120955809267726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335877) (lf 3260741) (lf 114354578489376) (lf 335877)) (node (lf 24741897609229) (lf 981902372551442437) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 688206) (lf 51132458688525) (lf 51132458688525)) (node (lf 614443) (lf 1022408385213284378) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3457393) (lf 11140923430) (lf 5435957261)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1026932871938080844) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990160) (lf 124806918635576) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12416393367) (lf 1135002772535476270) (lf 999906876395864132) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 139649654702126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 125359358771284) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 90169349013516) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1144037462735044660) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 9372063007504822370404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 7969822183543728963604) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 972859988789952534) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1080976068271767557) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 1022435872064864268) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1646737) (lf 3473749) (lf 852000) (lf 1646737)) (node (lf 26941189349415) (lf 1117012563281772634) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 15034138710) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 15234564128) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 3506557) (lf 108863999754296) (lf 10403094675)) (node (lf 33538661720085) (lf 126455380754476) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 9150621000632472748108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 15235268670) (lf 2023651) (lf 2023651))) (node (node (lf 14832328845) (lf 1144013270325116980) (lf 999920070535397468) (lf 14832328845)) (node (lf 136901614297269) (lf 1144037462332391470) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350227) (lf 8855419057754612645974) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 6124994650483552600078) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3457325) (lf 108861718052886) (lf 1335443)) (node (lf 3825541159) (lf 131950455947342) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 981884780365381686) (lf 5436416071) (lf 5436416071)) (node (lf 1108012517094375590) (lf 1022401787740766228) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11476787339) (lf 3162463) (lf 7969849213937586257956) (lf 11476787339)) (node (lf 105015105904783) (lf 1117018060839911524) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 16107962480) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 1022413883576811558) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 11543085063) (lf 13288128572) (lf 12147925139)) (node (lf 1098979476296204436) (lf 1008926174841880620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215052822) (lf 123159932780622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566549) (lf 13959454800) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966841495) (lf 13691297868) (lf 14966841495) (lf 14966841495)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 1135030266030424154) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 96766553096206) (lf 2089087) (lf 2089087)))) (node (node (node (lf 581639) (lf 3227961) (lf 118757591285786) (lf 581639)) (node (lf 3020251171) (lf 125353386082388) (lf 3020251171) (lf 3020251171)) (node (lf 5302231115) (lf 9372062982216054931510) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 124804636573718) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961448974183116652550) (lf 3260777) (lf 891803990382575654) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 1144046255673950320) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 138555109113976) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1022439173015715888) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 95666437734446) (lf 118760007204926) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8855256906177794457646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1144046255204073550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 639588115048153100) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885984291) (lf 1835141) (lf 2885984291) (lf 2885984291)) (node (lf 12752191664) (lf 963869282075836468) (lf 12752191664) (lf 12752191664)) (node (lf 15101321435) (lf 1144039664711090276) (lf 15101321435) (lf 15101321435)) (node (lf 3383707) (lf 7674521155976508391444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3227975) (lf 882809985133166624) (lf 598033)) (node (lf 33538393350157) (lf 1026938369496236039) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 15301640270) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056429) (lf 972862188551864346) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3424627) (lf 11811651632) (lf 9731956877)) (node (lf 11289650596080848748562) (lf 819749695819005996) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14698569923) (lf 1135019264605585484) (lf 14698569923) (lf 14698569923)) (node (lf 132507124760752) (lf 16845832248) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14564139161) (lf 12080685108) (lf 936857581124190278) (lf 14564139161)) (node (lf 9076653868811560468630) (lf 981880382318821422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 139653010145364) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577650871) (lf 9395732492) (lf 16577650871) (lf 16577650871))) (node (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412128323) (lf 9371972909123995729972) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709958095056) (lf 9298276032309361573990) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178773) (lf 999880487445430292) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 7674584207470803320854) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1135019264605519879) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 918834384776822838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 1022398488803180558) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7379454317793767374980) (lf 3473751) (lf 91270471270436) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1144034161180262490) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 136353804124246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 1022408385884373028) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 3408255) (lf 118759604551736) (lf 12013723795)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 9298239989218691383372) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 16845930564) (lf 2056403) (lf 2056403))) (node (node (lf 14765211796) (lf 918834384642424837) (lf 14765211796) (lf 14765211796)) (node (lf 136901614297257) (lf 9371981913024715604014) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 1080987070233444438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089211) (lf 84671925010446) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3457327) (lf 990874388373667862) (lf 106501)) (node (lf 7046766629) (lf 138546787237895) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 8855401025763917086774) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022413882368851988) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 108862657576996) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 1135032459483644004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 126459138850916) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 1022424878693253158) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256632912558071889926) (lf 981879285692973100) (lf 999920069864292412) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 1135030262943416364) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1135026961187029070) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 1022438076188426328) (lf 7852433461) (lf 7852433461))) (node (node (lf 122058542629014) (lf 1105998) (lf 122058542629014) (lf 122058542629014)) (node (lf 12819292335) (lf 136351522422836) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 9371972930014716657754) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 9529950222) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1630343) (lf 3162431) (lf 990882084149297184) (lf 1630343)) (node (lf 11611234467) (lf 131950321729620) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 119860458373196) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1022435872735952918) (lf 893027) (lf 893027))) (node (node (lf 783705509597364358) (lf 3441003) (lf 107763280150566) (lf 783705509597364358)) (node (lf 16174686383) (lf 1144050653854679160) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823225868432) (lf 963882476215320652) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 11812167728) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1026916381478387758) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 105015777091735) (lf 117659421818926) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (node (lf 1507504) (lf 1135006070466052148) (lf 1507504) (lf 1507504)) (node (lf 140202699612375) (lf 1135039062526099568) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 936830091722489876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 12751192096) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1080981567239487574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 16912449614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056431) (lf 15234973722) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 3375481) (lf 8117504237917893689392) (lf 14026940557)) (node (lf 12282388643) (lf 8486322023603420708908) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 8486484170782192386124) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 124809334456380) (lf 974947) (lf 974947))) (node (node (lf 1270064574753816586) (lf 98964972666932) (lf 990900776652734534) (lf 1270064574753816586)) (node (lf 66524279136309) (lf 963865983540953134) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 1135032458745249876) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 107761535320076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905692598437) (lf 17046683655) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 9150666023434607001652) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 9372081028500401651824) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 7674701299961603538964) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 91269531746326) (lf 1597573)) (node (lf 6715398561535624495238) (lf 8926167118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044291) (lf 100061195911222) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 124804099702798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885787659) (lf 3227993) (lf 828752495416639524) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 126458870685798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 125358956118106) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177957) (lf 1022425978070679588) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 95666571689989) (lf 12348883000) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 9371864818334892130348) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 131948912214094) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 1022439174492110918) (lf 1728691) (lf 1728691))) (node (node (lf 10403111055) (lf 100061195714565) (lf 10403111055) (lf 10403111055)) (node (lf 16711622837) (lf 100067638165556) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9298194958719975735382) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 9529720846) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3162419) (lf 90170288537626) (lf 1155205)) (node (lf 11342766245) (lf 117656670355540) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 9371927874227233570870) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1022431474555158548) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3506533) (lf 990882084955062308) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 1080990363466727526) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 139653278580836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 1022438072832983078) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282175639) (lf 1116987274514333740) (lf 7674728344649111994430) (lf 12282175639)) (node (lf 34638307680295) (lf 9372026947921477763116) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 131956428636238) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 15235481688) (lf 16980549861) (lf 16980549861))) (node (node (lf 158331889188880) (lf 14362001413) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 9371981937213971415130) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 8117504219226196017166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 335879) (lf 3547567) (lf 936845484885409824) (lf 335879)) (node (lf 1417261) (lf 136348502523988) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 131955086458956) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 15234940950) (lf 1007727) (lf 1007727))) (node (node (lf 3288473615) (lf 3285391) (lf 118758396592166) (lf 3288473615)) (node (lf 16174686381) (lf 1008901985585709100) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1144026463994495052) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 882806688678707256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825475609) (lf 1080959575597105157) (lf 114362363281476) (lf 3825475609)) (node (lf 105015642742935) (lf 126455514972206) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1080983764853276756) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 936825693675978764) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9150566944242804670516) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 9371981942711529554020) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 90169885884436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3408207) (lf 13288128544) (lf 1384583)) (node (lf 130303739076749) (lf 1144031962022789206) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1835092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 124806381305888) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3473785) (lf 122057602613296) (lf 1812111379)) (node (lf 31339638579237) (lf 9371765739143089799212) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 1026943874033811532) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 1859644) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 123157382996020) (lf 8191345275000580702288) (lf 1269899)) (node (lf 11511025036863824265240) (lf 1144009971320127534) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454455960) (lf 1144040757645852756) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775325369) (lf 8191345237617185357836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412490009117514285188) (lf 112155823800325) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907571876035) (lf 112162400469046) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 124803965255692) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 108861583835156) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 9932963860) (lf 90119)) (node (lf 56628540153895) (lf 1026932874152804428) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 15033876534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 124803965485068) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646725) (lf 3342673) (lf 120953259130912) (lf 1646725)) (node (lf 1062944631225090188) (lf 1035947770123173978) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 16912449620) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 118753900298272) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 3416479) (lf 8117450199120411656248) (lf 5570224147)) (node (lf 33538930286629) (lf 119858310889516) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 8855464088253328293964) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 972881979761164350) (lf 2007251) (lf 2007251))) (node (node (lf 14698111115) (lf 1116991672560844852) (lf 8191345279398627213400) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 1035951071275302958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 1144050653250650196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521802424) (lf 7674512145478718750734) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1204363) (lf 3260711) (lf 7674701301061115166742) (lf 1204363)) (node (lf 1384489) (lf 125353251864654) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 1080963973643878454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108016365720846534) (lf 15234875406) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11476770955) (lf 3440987) (lf 90166933291044) (lf 11476770955)) (node (lf 105015240155279) (lf 1080989263820882020) (lf 105015240155279) (lf 105015240155279)) (node (lf 43435743043599) (lf 139652607492186) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 124805576458276) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981044251920580612) (lf 810742499852582956) (lf 999906875724562492) (lf 10182981044251920580612)) (node (lf 1098979476296319124) (lf 1144008871808499756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65427317907479) (lf 1080981565829988430) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121131093) (lf 1022435876628267088) (lf 8121131093) (lf 8121131093))) (node (node (lf 14966841499) (lf 1116992772072472630) (lf 14966841499) (lf 14966841499)) (node (lf 9150418326558640242840) (lf 12080234548) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123709890977997) (lf 1026943874973335642) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105000128748) (lf 7674593210272011567118) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 122887) (lf 3473719) (lf 10335256602) (lf 122887)) (node (lf 12416589993) (lf 15033073671) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 9150620988537844842550) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 124804636344342) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 96768163708966) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 1144040757645852679) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353741) (lf 136355548954736) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1022418282294476848) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 11678048302) (lf 114361960628286) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 8855247898978539700270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1080990361923141710) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 15235530846) (lf 8523817079) (lf 8523817079))) (node (node (lf 158331889188880) (lf 14630469639) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325167) (lf 98961684283444) (lf 17114325167) (lf 17114325167)) (node (lf 1576312102422495310) (lf 1035953273654001764) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3416479) (lf 122055320911886) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598021) (lf 3293509) (lf 120952453562400) (lf 598021)) (node (lf 33538124898317) (lf 981902375437156438) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140421) (lf 14362001486) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 124804905009178) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3482023) (lf 828759095439196208) (lf 3288604689)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1035940071327039564) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990128) (lf 12348842040) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 122058944790596) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 918829986730311726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 126458870415444) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783927) (lf 91268860657676) (lf 17114783927) (lf 17114783927))) (node (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8486529193584326639668) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 9372081021903331885156) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244303) (lf 8117396136133673811988) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 990874387567869974) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1080976069815566412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 136351656640566) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820260036) (lf 1022439170599796748) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1384601) (lf 3490133) (lf 747687702123823140) (lf 1384601)) (node (lf 26941189316623) (lf 1117012563415990362) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 125358687682646) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 811040) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 3539325) (lf 8117504242315940200504) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 131952938975276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 9298194953222417596492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 1022431477776384068) (lf 2023635) (lf 2023635))) (node (node (lf 14832279693) (lf 1144013269854748679) (lf 122060555403356) (lf 14832279693)) (node (lf 12416639145) (lf 8486529190285791756334) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350219) (lf 9150566962934502342742) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3522861) (lf 8117504223624242528278) (lf 1597587)) (node (lf 7046766631) (lf 136348368306254) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 8043744286519220420662) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 124804502126612) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624270987) (lf 3211615) (lf 104464611000356) (lf 13624270987)) (node (lf 105015105872015) (lf 1117018059967332359) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 16644833400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 1022418281623388198) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147957909) (lf 918828890909671468) (lf 999913472794427452) (lf 12147957909)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1035947767908483150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 15235416144) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841487) (lf 13691314252) (lf 14966841487) (lf 14966841487)) (node (lf 69823216672815) (lf 15033860148) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 1144037465285181530) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 101164599672846) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1171591) (lf 3277113) (lf 10335617050) (lf 1171591)) (node (lf 3154468875) (lf 126452763508820) (lf 3154468875) (lf 3154468875)) (node (lf 6107537483) (lf 13690847308) (lf 6107537483) (lf 6107537483)) (node (lf 108807751488355205487591464) (lf 1022425977131155478) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 999890383050080294) (lf 9961593089371192508422)) (node (lf 132503030849709) (lf 1135043453861691397) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 139654620758136) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 124806381764656) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 95666571952174) (lf 120959030493246) (lf 1677910037)) (node (lf 101717107957927) (lf 112161863598126) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1144050653250650190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 7674485122781442850828) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422855203) (lf 1835015) (lf 3422855203) (lf 3422855203)) (node (lf 1556664) (lf 123157382594612) (lf 1556664) (lf 1556664)) (node (lf 140202833862871) (lf 1080990369439416422) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3260743) (lf 891817184522125344) (lf 335897)) (node (lf 33538124849165) (lf 1026938371845161046) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 15435874382) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 1022435873004388378) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3473779) (lf 104465416306736) (lf 11879456911)) (node (lf 12282405043) (lf 7896026213243641315372) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 9298122895628379537484) (lf 14698569875) (lf 14698569875)) (node (lf 132506990543024) (lf 124807320944700) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 972878684850667668) (lf 12080021511) (lf 114362497499206) (lf 972878684850667668)) (node (lf 1515577) (lf 123156979892270) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 1035953265466703956) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 7674701295563557027852) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 8855473082258443518004) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958062288) (lf 9372063008604333998182) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195157) (lf 81370840268820) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 8117306065240637866006) (lf 1138821)) (node (lf 127005338427555) (lf 1144026463994478597) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 918834385179476022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 124804099473422) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3490135) (lf 6789194542823244169252) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 125359359041636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 138552827412566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 1022413883442593828) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3441023) (lf 8191345261806441168952) (lf 14161207443)) (node (lf 101716973740181) (lf 7896125292435443646508) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721043) (lf 9372026965513663807564) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056371) (lf 1022431477910601798) (lf 2056371) (lf 2056371))) (node (node (lf 14765211788) (lf 918834388467810358) (lf 14765211788) (lf 14765211788)) (node (lf 136901614297241) (lf 9298239972726016966702) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 1135030265761988694) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056411) (lf 792711602964267022) (lf 2056411) (lf 2056411)))) (node (node (node (lf 172037) (lf 3522863) (lf 122055857782806) (lf 172037)) (node (lf 3825606697) (lf 139646903238734) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9150548930943806783542) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1022418280415428628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 114360215797796) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 1144039658604183652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 131956697071716) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777027746147745798) (lf 1026915281966759980) (lf 14764703804) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 1144037462198173740) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1144034160575987790) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 1022439175700070488) (lf 16980582645) (lf 16980582645))) (node (node (lf 122058542629006) (lf 688133) (lf 122058542629006) (lf 122058542629006)) (node (lf 1564855) (lf 138550545711156) (lf 1564855) (lf 1564855)) (node (lf 16980386013) (lf 8855473103149164445786) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 107761669537806) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 57349) (lf 3211583) (lf 11006148640) (lf 57349)) (node (lf 11611234443) (lf 131950455947348) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 15034056780) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 1022438071759241238) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 3457387) (lf 108862791794726) (lf 1187857)) (node (lf 11879686313) (lf 1144052852743716988) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898653840) (lf 123158993158220) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856913489) (lf 16845766704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214797333) (lf 1035923580733145134) (lf 891820485338775620) (lf 2214797333)) (node (lf 101717107859607) (lf 119858445107246) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 123159932780628) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 81373255860236) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1144013269855010868) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 1144046261780856944) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 972858889278324756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3457357) (lf 972885277557686304) (lf 1106053)) (node (lf 97318390292621) (lf 1080981567373705302) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 17046683726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 16845586458) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3408249) (lf 114361021104176) (lf 14027202705)) (node (lf 819754100241744018) (lf 8855256905078282829868) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48933972369429) (lf 8855419052257054507084) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 124809468690492) (lf 974931) (lf 974931))) (node (node (lf 155037179535378) (lf 98961684070407) (lf 120959567364166) (lf 155037179535378)) (node (lf 66524279136297) (lf 981880382318870574) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570648) (lf 1080990361923141716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 108861046964236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 9372026952319524274228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811075) (lf 9372081032898448162936) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 8191237155624174780436) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 96767089967126) (lf 1138823)) (node (lf 8486285992611741450374) (lf 117656670355534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 963870381587415094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 1022425976594284558) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812062219) (lf 3277145) (lf 8191183121224739258404) (lf 1812062219)) (node (lf 97318524510375) (lf 139653010202750) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 126458467762266) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 936838889090973732) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 100064618266629) (lf 936853181466918972) (lf 1220629)) (node (lf 134702591025301) (lf 963864884029276204) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 138546787287118) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 124807858159686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12819062935) (lf 100064484294710) (lf 12819062935) (lf 12819062935)) (node (lf 136901614280873) (lf 8043600170231632674868) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398294605) (lf 9371981935014948159574) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020088513050675216444) (lf 7674584203072756809742) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1220741) (lf 3375413) (lf 91269800181786) (lf 1220741)) (node (lf 11879653543) (lf 117656804573268) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1080987068085960758) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1022435872601735188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758472331) (lf 3359079) (lf 120957285662756) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 1117019160351539302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 131956831289446) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449927727) (lf 1022439172344627238) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 1135001673023848492) (lf 7969876249829001691198) (lf 14429659287)) (node (lf 34638307680279) (lf 9372062976718496792620) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631447) (lf 138553498501198) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 124809334554716) (lf 16980549813) (lf 16980549813))) (node (node (lf 158331889188880) (lf 14362386518) (lf 158331889188880) (lf 158331889188880)) (node (lf 2089151) (lf 1008918478797242420) (lf 2089151) (lf 2089151)) (node (lf 52232909938767) (lf 9298239996915272777818) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555359906676926) (lf 114358739402766) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 598023) (lf 3424579) (lf 11811553312) (lf 598023)) (node (lf 26941055131685) (lf 138546787287045) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 16845553686) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3375473) (lf 8191345251910836518950) (lf 5435957263)) (node (lf 16174686377) (lf 8855220876281263800364) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 963882476215369804) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 1022425979412856888) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 972885278631592004) (lf 5972959257)) (node (lf 135802505322647) (lf 131953073193006) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 1117012562409111636) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16712130775) (lf 9395503116) (lf 16712130775) (lf 16712130775))) (node (node (lf 29140078370853) (lf 16107217008) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 1035951071677956148) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 9298240002412830916708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260685) (lf 91269397528596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3457359) (lf 13959299104) (lf 1646727)) (node (lf 792728653582860428) (lf 123159933132890) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301387) (lf 15301640276) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 124806918242336) (lf 2056395) (lf 2056395))) (node (node (lf 3422724115) (lf 3187075) (lf 11812012080) (lf 3422724115)) (node (lf 31339638579221) (lf 112161729380396) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 1080987069562355788) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 1007676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1794203) (lf 1026919680013271092) (lf 990906274210873424) (lf 1794203)) (node (lf 11511308765289750364200) (lf 9371909855430677545006) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1794139) (lf 1117024657037197396) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 120955675049996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526037914533249156) (lf 963882479369502796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 12214452278) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 114359142055956) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p35790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ec48452bd82ca025295dc2a3043d34ae0e28d2b0ac14ae644c87f991fe1fe295bc57101294ad646288a891d7241c47586fea3b7397c19d8ec48fab1f5403a4ab3837e1fbe55987fc8fb724043f742cb8fb6476c16552b3886a158a958c075016a4abe4eb87d0a55b20440e34cf19aae16946784ce38b46168467152ab81f604da6d7cd231a8216fc6cc4d238b82170c6914d899b5e34b42e28d889b5b36b4680859f1ad54aa60de91f9a3f21f6a953c4cf01294a8e1d78b629e97245c422c8fb10893c8e39988ed91f623b437f489d91e6227278ac80d1d5723fc3f14d35837e34ae44e8ab391e6204244ac7550a52225430e49db9102275e48087da8e271c4c2e08d2a8e2736442e28d348e17275c55986750dce1b94385804100863d2c75586051e291c2e07b87030e161e0c12392a70e2619d404a91e100aa18a44ed8f4b1d8a186c79149d795661c4c38586750e064a9c4eb86e70dca183c3c18611048e03dc02180950046091c1ce82dd03f5275e55986752552275c12386e695671c2c33a87030dca11243c049d7a5522acc17089d695674aa495386810cea1bac5598f0113ae03d4142839d25462ec24ebc9d713aa470a559cab3156a02542678dcaa5531c2c3818782a54f1c2c3818781254b05b43c152a387522c2a950c7db12021fea692c5c10b86349240ac83b038e22c440a529f80ea07a494ec81b0fa11f563ea812711ba1fca901c0752406227a94cd2990fa54a6e44e929991e6220a40ec8f310392ae655b8ab901294a5e0788094a52b167c6ba529382da0252948c2d507a534ae2e18d2aa51f0b8416f8094a51b467439686570f354a2e27383e5083d49fe3cb85970b2a19dc93f5289a4f6166434284ef09da095c943c255006548de3ca87630d9a1eea449c8fb1125234633386db246e2342942c16d048e4a0e07b8094a5030b341e84847908e231647388c4a33f174c8cf45518962154293fc70f0f8121ee481891310f548862fa9220a4fb1d3c35d87aea4f719ec38c8598a4f3104430e52778d3e1e9a93ac80d100b23fc4025273902649c69018074909b23cc426485191622142937c13d012949b635a87aea4d71b2c37548d791ae199a934c6c90f71499e2d487a90e0e164a932c7650f7124163968bd28f8f1f1c4825263896a1b7a919c791089e1a5c91952618d5e031414248a39226228a3dac78f0f69497e36487bea4bb1d4c3d9457786de0b041e545738ae602442bb525b8eda05241b6455185821b7a2a5c5510e1e152a3d8c6c30f1e1d4c1d787b0a4b31e3c3cd921124af1e3c3a786bb0f6118862fa86208f471a5c39687a2a4ab0f0c3dd5253847a1842928c5fd0c02087a469c391079d1f363e688d10ccd20ce333829911a6241c41948ab85aa0f423e4c7c9115546c634b85a31223170c3c792510f36240c3e688a3122246c2928c5c308a21b043c786f10de61ebc26b8582a49f241c452524d88ba116c019524b88b2115401952498f5e135e26b88a4a4331abc90c52479186245a922c5ff0c0200ca921c4e70bae166a920c7510b8a1eba91fc90b10ef239c43b523d8b661aac3d5523b8dba48e6482890711c1489e8cc88de90631a3c91386dd106248de48988dea46b13842cf8582a46724543e388a512221f3448185a30f361bcc2c152318d6a48be3c787b0a45b12c416186dea4571db40a48366a423484448848378e3a154a3e5c7cb106d48a61d683ca918723ec461522784960b0c14c5225922e1eba911c6790cd20a028d0d1a10ccd48862088620912b23144738894a43f1edc906d20d0531487633388a911ce235a90dc2dd050148660628286a42f137c294521589ce1db42eb81490aa51ebe3c787ae90e7160c23c88a3122621ca909c8a32423244c481520f8f1e1edc906829c906b239c41a520d906a239c48c520b843a1b3c1105209821604c2903c053043a1b3c8ea5205870a01d4427920391ba1f52900c3dd08410cb6020823d03a207fa191c3230e120cb28ffc053047e0a8c10e51fd82ae03f409281c123f71fbc8fcc901101d05e6273859482ef05e40068176a3ef03840de51f58222043c38f51f385de0d9a8f8c44109a947be01f8169012947b62fe86230d0947ae0e881fd03f61d0419351e983a207f28f2c05523c9479e11f823d050147961f1841ea32f465c21291e3887e110424851e180a6090404a51df801e000411981e6a3bb094c35784570d09476e4808838a3b3110426c51d7a11a1b6483f481b9202206a8eac23d00a6074411051d385464746029823f0445473e0088007000201d420987cf10d723fc43551cd8f2a1d6c8e444c3898602528e5c5d30bd5472636883bd0f75471e3c986a50e7a1e9a8e2c7930b6e1cdc3d451c387460e9404a51c1811215d246cc8790cce1f2446c51bf8ebe15ac2a44187830a061c01944d78f8e2452268c4d1011a135a8d4c5f30e661a548d451bd829215328ddc5fb0c1d46e63fe88f30fcd46de1608272a36b1e5c22b8598a36705240da51b18f1e1b0422887af0dee160a8d7c4470f0146b61ff8032a3571cbc34c83a90f3946a60f2860aa34f1e3c45188a50f9a1f1c48189150f36194c3d751a58f1e1b0c12587b12347199c48a91a1920e234a8cfc795077e1efa8cec79109c216842c1519b87ba10fc39c8406a333244c488519787c6109a8cac7670f81) (ReplayFast.packedGroup 6 0x232e22788caa32f00d49574ff38f2e4a22489c78f243d21ce3c88872920f16d42f548958bea2252480c78d251920c6161883091ff1b0c90748fb808247aa307c5fb0c1d23e63aa927891e71e5c93348f180aa465a477c5f525e523a63b68ff291cf1c3c98648e58f2a495246ec0492555236e2fa92c291af1a8c97748d580a64aea467c78f25ed23363c7925c91971e4491a46078be6181a092c037024918762fa861c83d300e40f441eb807207aa0f3c03903cd0fe601d83f887ef00ec1fb43fb80760fea05cc035017102d601a80b4816f00d405b40bb806a02ea09cc049027104de02481368277012409d4135809204d2094c0370251033602380cc819f011c067420d80960832107c04b041d082e025820a825700dc0954127806e049a20ac04d0829105e0268416882701342094419809a10623d9c78f0f65187e2fa861e916f241c45b47d992261f6245fc913117d005646e801490cb2374432482791ba209a40fc8dd103d1f7e46e87de9167237446647e991ba1fa2442c8dd110921be46e886e90db23cc465482591e620923fec8f30ff91fc647987f090bb23cc436482f90ba20ba44bc8b3112d223e459888e90f322cc43c48b991ce235a458c8e711c90f6e47d83da915b23ec47c484191f62102445c8fb111521a647d88b890b7216c43448a190b62282443c85b110d21c642d887090c722c4467483b916220ea414c8b110512086458882090bf240443148079202201a176c8ff05d91f0e47f87c290ab23fc456483d91fe2152411c8ff10451bfe47886fe905723bc37f47d991d21bfa333c8db0ccd1f5e46a866687b7217c1ed42ed907a0bb2128c82b04a101d63ec80748fa31f5c03a47cf8fa201d23e2c7cf00e900563e28014914b0fd4349873108f602cc14381dd0c15162e48a8907114a162a3cdc78d0f351e863c687a08f6f1e3c3db45878f22161a2c5c7910b15160e3c885828b0b1e442c245898f221622304c5f30c11182e2f9860a87c701541f1506f8bfe41ba847c795211d4b763ca92dca5ab17f496a53018d424c02385c7930e154a2e02a928aa4bf1e5492f52778f2649da934c79524d149963ca9264a40f08f4903520b80a6482a929c5fb24a5482601f9208a4030154900523d8f2648f2920c6c12481490e3cb924282f31e5c0bc51e9847a47a28e4c79523910876029821c843f014c10f422180a60882112c0530449108e02a8422884f0154213442180aa108220fc055083d109602a84248f7b1e543de47bb8f2a1eea3dfc7950f7d1ee63ca87b88f831e543e051958f2a4652111c053044507f602081fc8b2f1e5c2cb45958f2e16522cdc7970b35164e3cb85928b331e5c2cc47a98f261ea21f4c5ff07d1035602780d48c5f17f4317414b80a2052a063c03d018d04c601f81308c2317ec30846158bf61852316c5fd0c5918ae2fe862a8c5317f431446278bfa189a0fdc04103f5080e020820283ff01040ff420180820802202c0430809100e02184028813010c20444078086101a205c043081546ae3c691aa8c2717ec30946178bf6185a3d5c7930f551e9e3c987a68f4b1e4c3d252db8f1a4b6a8dbc78d236d3e660208f98a63b1a7496452eb8d464baa93dc79724f549460299250a337010c8cd531b84da09a47b247c38f86005298cc0af0d094c4e03a81250fb61f42275c4e909d600ca987c67d0cf602c492252fd8336065405280c6a5e71aec30f43e387c61082974c7050e1a1e02972c5fd04364bf296dc79119494ade39c8780a37b1a540f28272a36f1e443c78dc4a0f31d3c3a88d9c9fe717448de4397872e3fca82ad2f322d1183e39c91af0c1d1e2e83c860520a91e263c487010f1541c67fa85f0a0df110c22383e89feb15bc95b4ff3872a02527ccc07d004607fa7c2cf851fea127c7f949d9a0de3e6424f907080ef4b3c01f804125ca01da416c5f50d7e1d5c98c407780ee25b23cec76125b501de02192c913aa1c2c03b930f211e1e744a289d925d11e7603b930f128a27ac98b824b03ca26441c986990e5e1e343ce890b11ce20b48db83d2a5d301040f290ae93b30ebc4f9407792da010c96489d5128a4c4c987801b00ee0214197821d03ca427402092e913b14c66104861ea62f00f402092ef12da4c561d4892aa6270edc4c85311935a16944dc530f807a0104977892aa61b1c1c2998784a6171cac34885f30f1a22d441f89030c160c4c28387a0a6131cac34893078f1a1e7284ec5fd25f9423e3ad92dca0274274809833b211d4c16473882ca60742a47f8830b22054c0601e8043098e126a97fc45123391e7e3c6879ea5fb1d7496a52fb83ca42a297cc6c70dcd4bde27285c10b0921fe473887ea5eb17043d752f3a1aa186c8ac52f185ee1c7a963c73b258d4bbe16e8288a5db00fc02092e4a5d700f402082cf04a60a0a974c20921294b9e41f830ea5cb0e7419152c7807e010417792c6a5c718147a452e184523b02957c075255e02ea96fc3f521654b7636487baa5b70e4c1db8364a5b30e4c96bc3b707a54b563638628a5a71d7c968c5670f014b3e36592cd85aa1b9a965c3930ec21e0a964c5fb0e72183a45dc8e711754b1e1c983288fc7011c47f87e3019d4b1640981c4a5871aec30e52c1902e12fa3e9c8f30fa601d240bc887037e216c40b5299897e4a6403a529d80ea4a740f352bf9172)) (q (ReplayFast.packedGroup 6 0x189aa57c6c70dc952b62b485eea9571b2493254a9917220aaa53d38308060f742a454a5917622a2a51d49f08f552863038473293f21e445e51afa35e102aa4ec5cb0f71526e17387d8a933246443f84aaa92f0bbc38f549585821b72a49c1d1043952463888324a903520448c548f83f21aa4140548d916e2382a0ed41d122d522e31e8609290e1ddaa44c63d0c0d521e45b88f6a90b4664917548385e604b4193548191621b72a3fc70f0f0d489e91387aea8fb186c8c853b58d524ed2a3dd2270db52cb6396879a964b2c9459685a1166951e614a820aa8ef036c0de54758616079aa39c14b022b045c08a871ea8e3104c3f5c8710fd5126e33486770929124e24d866f0925205e074881709791fd6092837d10a21fd242dc42b07b2049c42d83f6a8df186c106546d81d24ab2a35c16504820d5c1d354698ff204d23eac0e1006a012407d87d4a8cf19c43418496a8cb34d42af5463863604c2a30c5e50dd5517e3a086168f8321c4401463f8d9a1f0231cc04b0072072c31c820d104620643e2863f03d1517607b84daa8b7122426d545981ea1362a2bc1350026082aa2ac5af2729514e3348677092d216e42d87f6a53f1b648c94639807218e4318929ea8a3024c04584d8a4771a2c91d544f88621f4a41bc76d029220dc92d544d8ed61b3c10d8628a89719bc3418280a8931cfc3d254478902122c342436b846600e4024815324e10d8e1b5871106c520860ad80fb0a3e04e21c1c1cb00d201ac41488511042083c1c1863303d5290e50e85c314855116462882aa84303b4a10411982321c7aa21c1d503fd51062f28574a87f049400680b4a87b14ec9b5435186b20d4438f543b903a1f7405a543981fa049aa1bc7fb0fb6049aa1ac00d016d50ce07d81270fda1fe446e543190462062a17c8210fe950a604c94288fcb275c3f2542d87ba100aa14c0cf28521f92a15c10302ea04dc3fe8808a853275c05b54278e361c341b45425848607fa91dd23b0f35508e3b08364a843028c063541f8b6a4dfaa0ec8ad0eed506e2e091a68ca7194c91754198ef2505e3ec88f4a82b040c09a505d81ba036c82e5413813e033a7cbc0e901be3e5a7edc037007600e47ed541188723ca2a07cf191d76186c79c540d8a02049aa05c7d110c61942907c43f241d50264568916a80f072c0f3540584f207f2a01d1bb0802483aa00c1250fb61fea9ffc84106214ff617393aea7f708d493853f98d264f4a9fbc44f08f51ece3a387b2a7b71d849ed53f584360db205cc0e50982276c05c53db8e764f6a9f9c6ad0f4d244e3618912a7e307943998608a7df0b9c47653ed8be623b29f5c4e10e8e4db29f4c6c30f694f9e1c483cea7cb0e4c1e7479f8e5a1e7a9f1c36f06cd23963b386d111c94f863a488eca7bf1cfc3d353dd85ea087a9edc38d0f094f661298284a7af038405d4b1b8d2e2c6a9eac4e10b094f4e1fa860aa7a31e6c90887b2a79f159c9db53cd8ed21c7a9e5c6a727931d048dd53858e724e129e3c6630b054ec6397869927614f1634b8cfea7871d6c3de539b8da24e6a9e0c6990f354dbe39c936ea76f1d7c9db53bf85ce1cbc9d753bd8aae14aa9ddc5570a114ee634b933aa76f1cec1ce8784a76b07e43084b1b8d322c6a423c847068d4ece3a99386a7630ea43d053af8bea1d5c476521f8d8a487a9d6c0c50d5e094c1668284a757214c3f88124a7531f6448153a788764e9607493a3a4e606f29d0c2e717654e7e3418284a73b196c3d7539b877a1f029ccc7db0f9d4e5e3548616a72b115c9bf539389be14229c8c4570b5e16629c7c88b115a23b428682ff0ef1469e3a38723234d4e3648a87c70f354e2e348872b0f354e260f68280a70f13849b652c388ae4b0a9c2c75d24a54e0e1f08402a7031d8c36687b8a6ff1abc0628496a34f469c2c186570cbe1e6c90887aea6fb1cd4476536d8e5a168448091a70b0624549b6537b873a1e0a42ec85d11054de68cc858326db197c3d752538c4e18b433486cf24a64db410e5377a4224c1a9bac6cf0c4d4dce0ea81faa6e3223c48642bb81e20aea9b7c75d0f021e0c2aa83a30a521034313862d0cd2482c9b6c1d10c214dae1ee841ea68b1d2c9a29369881a189a9b3c72509ca155c93c53358b664cd29b2c56f0f014d8e2d0869112214d862db87a4a6bf41fc83e849f1f394d769278582a6b716dc2f3535987ee4d5e42d8074a6ab1a9439e87a4a6a723e49a8c775269f22fc47a534da10641f428f901088031a9c20091baa69723ac48a53378d4a4cda93cc3f524f14d263e388f6a68f1c943198776a68b13942ab919d268714a444988a6a68308bc3e9483ba11a420c3b9906085931f4441d82c8a67f18cc91ac693246949e62cf927911954cf648a924f11954cee90987a0a67316d42f84901a49e1f1c48053378e7a46ea99ac6ab0f494cce33787a4a6631d6c3dc532d8eaa4cb448b532f85a60b4404a532d912614a42aa8788a6570ef436887bea653181c993c509264b223c45e53238d2e1e6a990c76523914c7e391930d8d2e168c97792130f354bde35587a6a5e716e435587aaa5df13942d1844f0b054b0e2d38592a577090c10152af8e6e1e0a955c4e1251b11442c1528985b60b5c04a52798a12499e44588a6a4bb172492ac4e70b2548d61fa8606a43f092c45c520f87ba108a8f5c5570ee9) (q (ReplayFast.packedGroup 6 0x2ac922552d871a296aa95c05100a6509aa94c17d248938e671c8e991db20c3471b552781b63882a92c6d91d0938be717815b1d11548e35695218e0a1e9a6b7c6371add544623480e501753c4618481590249344e0a780fb026933ae2fe8f1119d60fd46898d0d8c623432788c63d0c66342c1fa8d7697cf17ec2fe8be717d618dc5f44f0f9e1e3c442198f28a5c354449708ea6aa3f0c34a03551d82be055c71f551b8cfa546438c871b0bf617f4300870500a6479c110832d248a0c9c1ab811caa33010401e8286aa2f49c43b9884f070d54560709513813602d2a12c5fb0c0250925fac16b0af92fc65fa8bf09c73544c71c83071c61544e184830b1d35544611a822f1d293c3e21d84371e1d543e0e5929caa1b03840748e0aa87f1f6ca1f550b891a10226a3cd471c81542618d8a5a9c37012c0238e1aaa0f028c06a5505aa0a3b3c1158ec0aa0b08e41178eac9c6b05b4221857c9af31ffc09b4d478bfa390c71e8e351c661b6471d849d0c36351a675c5fb0bfa35fc673cd730c6235e2672cceb19ce18cc6725503826e4ae42af4bf58c622fd252dc5fb0c02296aa7bd4f71b8e18f46e754f78c6618dc6e4546b82a204daa2dc04d0092393a9dacf491e7a1dcc77453298d260fd499452039e26140c79e4f378bf617fc203486390c61f4278ec485088a101216cc2d90dcd260601f89809cb303d4a2d4aaf81ea134a54cc4430f01296e12281fe94973c7479b851f1cb1262616786e693030434052924492ef03dc26c48658d6a1d1c917460d8e824ed2005c04900163e4a1fdd2030abd04a619694f500b31aa48dd405782ce14ec0a5400b80963ea40268fbb00b2002c1ab8faf00ae1cec3a081151f820fec21f812887f71d0439d804d1f761894094cfb71f921dcc4328a5b1f46140c1908f8a822b059c29d805b888615e202bc04b1f52002c1ab8faf00b201347dd92091f16015c7e081670a76110c2bc919b0e723edc19681151f91015e9048f8b00963ea400583571f5e01640268fbb00b6140c7db843f00ad016e0258fa912ee0c2c7d1832d0e723f243b98a5a80af48247c58059009a3eec8cd83dd00b5002e02c804d1f76015c29d8fc107f626047c5800b1f6e466c1ee86250e82016e3068fc8801726047c5804d1f76015c29d8fc10a2a012c7d4850300b6002c301832d1f4618147e4405b8a061454004805b00be0be409487f71142157a4c0c3fb009a3eec02b853b1f8201649048321063e1cec3a08fa31f5e18947db8fc910cb1dcc3028aae8c4b0f7420343fb809a3eec02b853b1f82150c28a805900963ea420d8441087e47547e48fb71f46181400585031f1648243a085ef1531002e005805b00be157c1fd862390ca227a02bc05900963ea40268fbb00ae3f243128fc113020244049843f02963edc0168113021608847ca8f8b0c46140c52d87731f5e51ac17c91fd1f3926063128fc1009a3eec7e489810296058c0b28f8b1f5e1e243b98a5b0a064dac7db498180b201347dd802f0216108c7c586230c1a1d042038fb70a06296c52587730c0a3ebc18e8fa28c1b01640258fa928d63ebc3b98a5b1312140c1858fb71f4618342034623809a3eec0258fa90c461c0439d919b0e7253c47db8fa30a0618145254625809a3eec0258fa91f9201640b38443029615e4085873b23361dfc39c8f8b1f6e3ebc19681159f460c2c302898080b3012c7d4804d1f7638a4713805902ce14ec221857929ee052c01781150c4a108aa7bc36106ae1e0a02cc0591f390d6e1f2841e80bb15042a3871e80b3012c7d4804d1f7638a4713805d0a82151c38f835b03b201641108225047e0904536c3bb07a501660268fbb1c4e38a42a385410e3e14547e0804b1f52002402c805b29ee3f2453687731f5e51ac17c83171f1653ee0e2880f0fb60492536c05900b6017c695405d9f82012c7d4804d1f76016402d805d14da186431294f71f9253ec19783571f5e1dcca80c38529ff213495654fb9c4e38a408a804b1f5201347dd805900b6017c02e94fb1f5e1dcc52d814b0122058c7c581c50a0620447db886d07ba19343018406a9f70594a35814b05e6045c38f4a6d9f82012c7d4804d1f7638a4713920f1f6e53eca7f91d51f4618547e48605149629b42ab8aaea9ff0d841ad871f29fb0f9421354fba9fa53ec0b28788a9fb0d841ab8784a9f7052c016878929f3090411054f78c4a1e02904c163241153d60e881faa9e708fc31654f1865a18a2a77c6a707fe185aa76c6af050d52263929488a9d703dc1e854e981e603dc24a54e78dc61b8434241bb80a2013c0dd54e588ae169c2cb536d89c2170c9b654e385ba1b9aa70c753245d537e22b8592a9bb091410153b9a5de168c9dc54dba6ee1ebaa6cd4d90f1215bc2b886efa51e1bb637786690dd9536626785e3099a470c3c454d78d42131c37248f98bea23e2a6ac73724ed534e3cd94d1a4261622a67c79b24264a32a66c79b26921dd2a65c2e70eb21f62a64c61d0eea10342aa8548a98f00b410e4639846a18e2a59d4b30db54d4e35b85f50c6e4d4aa62c8bf1205530e48588b10db553062738548a5eb1d4497a54bf8c7a1dd2a5ec5a1122121ee43d879aa97717240bc54b98b924b0a41cc0e3058e02d44eb8838a90f521c3ba54b7908222b4476831109ee1de2a5ac777296722b447154b18ed2) (ReplayFast.packedGroup 6 0x4d4e3939352912f1d642fa84112ac21bfc1a188970a5d46b60f891aca6bb4bd427285c126ba2452b1cc2dd0d461baaa48c70129214e2612a9388ac4752042bb9622ac6f22ec458860904d21b72b1ac6cf0c5158ce0628196ac631a443958608a49b1c74179924d0b3558be2e6962d8b5658aeb1481870b2a165c277845d006558a6276845b0b25294622b80c50d5e1262264c5fd14a24912261c4c90985589e344863d117622c4a4484670db5589622d845d030e00cc0968194ac4718f4a0e8864ac431a7c96e87010f4d520635a868910ca18f4a40561f849646f2423c209108e5876319882cac37159c27388e8ac331ccc31e960ea973139ca5c56178cd21c043dd48f38f5619bc479561587a20f3c160836f296b52d436e48b78d1218c445b9612921f0ea412582c3235646f4417c82f121d4dde9bb922ea54f133495356138c6220b2b08c3bb07a135be31e8d6eac1f0dd43a68776aac317d4ab0538d8d164e32943c68b250d57660ab95d88c4710d4311535988564d62a1cc169287155060269540aa3719aca8d51fb82ae47ea3fac1590fe921ce2278872abd30584af455df887a577a9c9c72d272556060819580ab731d1cadc556d81c255b2b06c151037d348e6918c9a8fab05443ea560b82ba51daa01c6a7280550b6222942ca4f31cc493c48318d7220c28fec03723f923ee11e88faac0b1b34b0254e18d6a5382af8c1672be10d660b28358abbb0104aee55d7888a575aae2c3892b8955360ac954caab3037caac555d81be55726d6c4371b5955460aa9550aa3f08a4a8f42d98d460b62a14c0d9285151be117946ea8eb08cca3a54ad8ba252b29b2c75d26c924062d08900a68f1d249a345f7888e15e21edc5f707b557ee3b195faabeb059cafa555f8bc6557aa03c229280d52263449488a8c705a4a3148f98d7a23e2b04c69d295d50161219404a0bb037c82e4f9781d63e5a58dc68b163523be3a788ee91bb053c46e48db8e9e236a46ac23f11a9524e11e94928017011c0054625887e1892a83c0ed2a0d581e2238f368c7f1d8c31f43e388820f8a385c66d0e15481e0e89206a40310fc90051e9808247a2b02c7630c4d4e369c694e0ab9f0bccae75287a6ee53827f9c0c50bf6115c7f984990d0a06040c183ff250d4f6616793d8a9df1d6c93441f98e8207e490c94ef04ae095401982f3025a0caab01c5b126a9580622b85af0b2d57feac68626abfb135c3db55fb8bb618fa949c247252557e6367862aabef090c0fd55f58a7a052aaf9c8eb10860d1aaf8c3570a66052aad5c4032b56101aaf7c43901d61f12af6c4490af157ae42f88c886b30d641d3875f029557a63b98384abcf024c0468279280a00a406355e58ed218b2af1c09301220874016814aabc301240aa87d2a79307ec9e481fc83d308bc30281cb03d154e639c8610a63303bc06a95392631503607e815b2819577e11d81610fa557768f494f50e8210028fcd1f923ed1f8e406800d0fc5576e4eb95acabb3141c8fd55d7808603d42438095004a1012aeac75f0aa5574e07880d4823703d408d55d1890e5632ae7c2f10065573607884d2ab971a5c22785a308e5188e31183f6ab931d9496e54498b7251229c9c5a52725571e2268472a47348e436f55c585de0c92ae1c737266951fe383947e91cf152c3af88e70a9157062208420ab7f3aac3fc80cf057b003409a42b5857a19e415a55bd8f521cdc39f8bb4ab77139c2ea8592a3e70e248f953538eaa155c9a955b98e46536aadbc4110c622252adac447092149562eb9254ab6717643de556f88660f6424e956eab6349c444f85608237121c063411982360462ad7c46b2b5b026406c80b6ab571a9c30855a987b2560aad3c1cb0415569601d843324e1568e010801902d6112404a52a9a55202daad0c4430129556604f9558ab3f00d4074959d82a2558aacdc77d0efe47d2accc45f2b09565e02693a2ab2700bcac955958136561a144c45f080509fe13f86710511564e29d841e8c47188c2af55918882107aac7c1fb00b207faac6c3dd087e100aac5c48709a556262238574ab0f039423480b6ab0b026c05b557182ae55c2ac1c42d082556060a8957f956604daabec135070a2144400557b8132036406755798d3a1b9aabbc7db2ae555d6221841eaae7203c0e3557181f647eaab7c525082555b64eb885f2ad155ae3b387bcaad311bc1fb8011016d513e026944eaacf075417b431d802e007c04a4315863a0c5438f543f93ae50faab2c46f016d558e02493a2aac323ac4608620a6b301341ec9358a87304c418b831f0e3d02a60ab9438814f029c0548684aabf11240b385370ae9557625180ceaab70a5406654f5847a53d2aacc49f019d555e1ae91feaaab022c04980c70056100a6d6c3d90c361052678c723260d338e6718cf11b59338e6718dacaaa70a841548684aaa3147c09b554f81ea120405480c6aa9b03f418581248fa31f44aa5c85106f9552601c8155009210f49fd554782a2040c5598134aa8b1094213808d005603528e0c08d2381550e11481cb03d550ce0a79432aa8321bc9388005082554fe07393a2aa7b1364269953b8d421262a9cc0ad054203528fdc1bf23f6049a9b5c43f26d554de01d843524e154d62228485080554ce04f80ccaa63147c72d48b78c1222dc46051e7a3ce23541b38220aa5f)))) (q (q (ReplayFast.packedGroup 6 0xbd465951b3aec2175c0bf91b2a7c7137c44988ad277a4f8cb2757638cf24982310c6bb0c414fae9f58cb2aec30bd4b9853e382664f8a71ac54d1c6a154abafc74b0aae137c44993690a515d4e90481908aef18dcb5985770db95cae2d78a50ae3304bc19142f587720bd491b92dd2ead0bd63b3876f05ea496c2ed81490e3a20dcba9836285eb4c843b3876f05ea0d5c1c885db2bf65cdc046972a85eb4c84b8c85db2bf6052417a97370116087abacc7050bf647a419252dd8ece0ee496e4bbfaeb22efabaec76d09ce05242eb854cae3f1694991417982fe05e2addd5bb0cee5c7abadd13322761dcc881575997c212d45e441798bae05e2babd35319595d56020803f06555d4e71a854caea3243499155ff8d8e57fa35fc5f50d7e0824419574fa492232aba6c5c126cd57feaff91baa007400c8c4850322c55d2e26b97498b864aaaba3d24f278d5d162e09386ae8731ac48b9240a7d7348c9f557418d8648bab9fc76b25a95cce3619732ae7b18f4a4484ff0ee95216a428902ae77135c94656859956495cb428914ae7318cc9a3934f11dd5cde0dc81b52e6b02ac06a57338d822dbab98cc9b19664facb97c5c318d55cb689991290a063fc29f5cc9b19624fac659572b8afa5ca62a6854b09d21082b93c0db2a8d4d4e6468c6b26a632aa2eac7650baa1ef2b92c5db0f795c8e5d793ef180d5c86a5b8908ae3f1754932571d82fe580212cc4570b5e4e4493d84ed09de0964342571b888a102ab5ec0fb029e5af2b8cc3c524555c5e31e8ca8ae2b59dc24c563d83ba09fab0cc727175e32a4603961905ce17cc3a6963ca9371d34a4d5713888e102a46cc8d92b8d5c462de863eae1f010c0208616a4f3138493c56a598ae167c64d567f89be59fa0ddc5ab0b9a1654387871d2dd60f040dd96a506c95c360b481308c0f1dd427f8606ae1717d435e845111714f862fa93e0ae13155cb708508ae0f222c396878d0be648d41fa88ed0ee21422b82c5550a1149ce0df804b24e55c0eac691baae03039c11c93a2adff484c9c556fd8b4a168467d56fb8cf61c7aad8c43d2b614936178924cadf305fc2d585cd036a48240ca56f7ab9e1c7a978c72d0f1a137c97856f5896217a2b79c133040a0db228dc51b11d95bc62df92feaddf085cb1a56ed8c0a0fe2b75c03d007e064ab74c5710ace052a6d2c5a11b495b9e21d87d2adcb1c1c2cc56e387ea571ab70c3eb23755b7e3ae8626ad5b0fd4b5656dd8e121c443c356db889a22e2b6cc49d0c395b5e40e87dd2a255b563ba84f529115b4e02980550c5d209eb6189548417082c41387feada30fac30956cf8126087ab66c1712d3559e62709678ad97113c23c56c983a2087ab63c6b30c6e1d2430f56c5974e183463656c38d52184ab60c0cf2d7f3c540df52a98136038495456bda80204d2b5dc0fd02495ae607e96b782ae53eab5ac03700761442b59c6370e921ddab58c6a70c255a2635b86dca5e317d4b44425b805e00c4978425984b6096401956af896a571ab56c51127ee5aae08f96a98166064236bc3f50e6217cc227859f0d1a22ec43b88b9246a1b5c23956a788ba116cae7803303da0c92b52c2152c5d3f9e1e08fe6ad47231447c56a1825a0c8aa33c0c528ce4982937c1b7036a0344937549fa93e4fda37fc509111e1bfab4fc17f0b9a1652b4ec4e70e3d4fde2cf93f6ad3717448d951eb8e4e47aab4cc76b0c59593e393964ea777137c9dd56858e4e5a12b46c6b72d195a5e1fa9488ad2b101c249569384360d92b48c6ab289147ae3a591eaad1f03a4ac054a387ea528ca4453258e4e0fd4a4493250a215a3625a86daad171adc31e868907ea12d4a44948da91a1b6a0ccc68909c21c9c22783f52cb652240b888bd10f2223c23d85110166047c0cc54e58b9a05fca7256898eaa23b2b43c20506de0d9293fc17f24fd5a162fa87492c755a0e2da9632ad031b343b18628acff155c286567d821a04c2a5bc727296d59ee2238402acd3167cb34546d8fa651b27f2c0bd032d3f8e09791ac9b873f947f18dc2acf311442c4566d8b3e113cb3656778cde1a0c143527f8b9616ac93f5195808200f413f43c38da20f0c8ca567588c61b7a9dec74b277959ce0618492acc7167cb3153ef8e9a4fbab38c44d08f559be07980c6acdb4874b3452638d3622e2882c1ed050d3f966e185010a0e44127f1cfe309fe3f928d6c5b51be703140cd4ded8d6e498a6f4c7412359377e6f98ddf0c6637a2247c63d1bd9120e241848f0d0959ae2fa8757041257cab31c73107ea598cb34c4e12cd1229645d88771149522e344948aacd3113c2c456678d1218f4b329488acb7167cb2d5665a91a1b72b31d4a50c155986334965f8cee12421efc3df081159762238406acb71cc4344863d09c20fd42278607294a1622b2cc6b90db9595e3ae8628acab066c07992fca35b1a9c8dd91ad0c21594e1ef8402aca31ce49c286110c2a10fc1ee86a70805593e3a585570ef159360b58130ac9718f46ee564980aa107401956478482087ab22c05b0c4d590e173963aa7eb52349f851138962124a883c8bf11bd3f9e3b593f49bbb18dc6ee4dc3a2263f9c28191069b4b13842c444f180a2013c0dc43e787ce13c26a7cdc31a9e16fc6d256418e921acc31b861f269e1ddab1fc493092e010c925563d91ee58ee3c884e111d5) (ReplayFast.packedGroup 6 0x301c3a685c30f6e245c48a9723249e17cc9468ca90b3a4d52257c7690d8e14ac64d84e10332301c0c0869f27be2ebc17383750f1e1d3439382d52af21bac65484b10be658ecaf9887d040a0ad431780c9081a31acb9786c1095d14ae0c0869f0a5632ac33192cf16b1198e0cc8c070d3e4f7c5d782e706ea1d3442391c7195114ae0cc8c0703021a7c9ef8baf05ce0dd43c7874d0e4e1dbc363852b0ae6323426f85571e0e57cc10286290e0249da295c6c703021da492a94b118ae5634b48852b19520fd42d891408a571a7c39e95fe867f066460382e706ea1d3439395f3040a4b5212cc909120623b445193c683871384480889111ee07063a685572c9e0ce42954183838201a40e14181830206646588c070f1a060c12c8c9b09c2198c92f93e12b9216f419f8c8d277a224492797888cc732c40c1825919360664603874d0f1a5e1433142598baa5e2c96d41838332301c65881811966060c646825919564c94ba142598e4e32c4659818103064fac646904b2e3e315c3cb8199180e0ebc5ac874d139a27442fe86cf23ba2c2434c817f1e1a096465686a70d6a5c5cb0a4f0d939a27440bf976d21013c2e2d28a51a646484492041839966060cb98421786621dda0c1c199180e06041d78b5919625a442eb84e70332301c3a689cd13a21c9c0bf91b32ece06d42cd8c57028a31ac33786830cee116c34b93230d8200cc4858903117621dc46288b123321ebc0c182b705820b546f68cac83070664603874d040a085c0e88cab267e1884654849d2da2571a0c0d14d19623c2c39385d519665e4c6588f0b0baa32cc78684e70332301c3a689cd13a21e5c393876918d61b0491789150f8e5c7c62b84570b5e4e440c1818114a232b49ca8b092356588c5d78ca90e821c7c17897692b9d29467858727196217546598199180e1d3463586c1245e24543e3971f18ae16bc3b489cd13a21e5c36397910d4229447f993538c4a189a96dccad25b64d4abc9ccab24ae24543e3971f2e22315abc8ccb319622c2434c8f0b0332301c3a6872718d61b0491789150f8e5a443cd578f82ca052a279c4f311d94e565289395088a53ac26c578d8d6a4e32bc5c5d924bd5c462d78178ae131c9cb8452db8bb218fa785d71125b61c9cbc3874d1962326c27085a127c232cc7858652a7c31384658874d0e4e48dc65593e1114e198cae48c8d2f135bc46355711af0e32c41738baf2e22326c2d087270f36240c8cc97892f0a32b4a708cb2af134534ae49730a29b1dbc8a657878332301ab88c9cd13a21a5c348869918ae32a40fc8b088cc713843938cb1195a1684345879b1212240c47693e11146198c65597110b055b56393863d2da9521e31e948729115e163938cb1193632b42d0868b0f36242445697852c9e5acc64695fb19555e163938c9b0b4232b4345879b1206228c48588c50dfa0cccb638cab0c7e16f49468c6aae9b23b49de83352c9d495622b85ad24a9498e2269262ae13137c2ab8f0711d94cfe393933eadc30824b6356918b3a05e2329c78d11d623b448a89090ca54c9645692f10662593a935c6370c3938d63a3926c91571ad497a485789be5c222dcc2d524d50bd62ab84df0e4e222cb70850e8333215c455974d2f0a06642ce85b9264a315a0ccd7852e9a15fc45582f52d4a066462b42f5af0a5d342bf88570ede0bd43a388ab0d6a5a443558baf0f4a1c0438387092f0221943d783ad0b7a38d469157818c7a1a243a387272f015e16ba682f511561ad43a388572f0a16e462b972f2e9d5e1642b935519515d3642b82f511565d346548c9b0b625e0aa40c2c329015e0e64d978318ae5a2c63557838c7a1a2435a87470e4e5a443558baf0f4a1c1c8d985bd0f5e5e0648c89172d5622ec45682fd8c120bf43bb574d90ae4d542d88c9a9157215c17a97830e8e5e14bc085b90ede315cba68cad191a49dc455876d0e0e1c245ac86c32e9e16f41db8e35a456052471a5781af02215abc2cca90e7a49dc656578390ae326c2d89781aef232b2bbfc885109d5df61db922a91570ed4455577b91da229c2c152678a1a499c2c156ab8c7a17cc3a3878f0e4e246448b88bb115a5b5447653d38d264f4c0ee94a3a4461b9a992c68d089e1384b2d9325294605c4b5557798d3e1eaa9fac6b90c7a4fd436e577785de0e241b257758aae2252bb9d21d2cf15dc6362844d0f995dbe0f2930aaedb1b2c3cb86a104b15d8616e83d0a9bf0b5415a485790ae32c29f1c7ef02754e3e1db93e6a44b19e41424857876e215a8d9c5af29bd462636195b89e671a748dd48578ede46cc2b982f52ec21c9c9f18c8d10ae3ccc2d7908198ae5c7c825c903233249046354f3382fe155c26f87470f1a1c9c799904b21024624b8f890911164e3c8fe850ca3135cccbb7876b2449215ebb082f50e8e1dbc8d985732eda4f9c64684df27c6155c0bf857f0f1a0cbc393828b231216bc1d88baf18ae215cb8f8807121205dc736938ea3135d8417a876f236615cc64693e30aae46229f1c5a5191a05fcbb7876b289a5ccc912cc570e8e58049c885bd0e3a4f8c912576f98ae58049c885bd0e3a1c3c9f18917248249f469d46538ca61e6abb6c76f236645362b9914d19195dae0cb9507036d45362ab914caed359241ff83e886f71c9c2ae837b0ef15d9e0c1845d0b355d9631988ee85eb)) (q (ReplayFast.packedGroup 6 0x1dea7f9d1950f2e16bc7f9579189fe3fe246cc44d11b15e2e04484d4af131a949ef57258eca0efcb9257878eca173c1df87bcaf0b52b43765783896217babb6c5d10bd534de35b8d36aed716dcb97576982fe06cabb1c5cf295537b63468decaeaf16dc3d5574b8b6205e2202c3dd0809262635186cb13115d0e35a86daae7b03849d1573b8d82498aa81c1552a055b6e34b96daa9c70e641cd94e2ae6320440c154d7898e535ab2fc4c70b6a535e2f685f10ba2535cb2f8578ae5f1cfc3d457238b6e5de2b07c7292c1d52fe39294bea29b1c948a6565f82da05ac1e781a70329535e35084c7088e597ca6b533da67a1edab8bd6910b865ceab84c051027e4a9a0ccc6c70331590e2d581792c855c0e1cd92a6adeb1ab49ef48f38b5223cab6ac43d0fa516e626385b8ada30eec15b56a58d82352ab48c6c10b861eda999c5950b2e1c1c99956858d8217143db567f877606d2b36c083025e5952a24c5a72891590e2d585cd02fe58cc2f5816b032958f6b19816d0bd558ee33786770dcd58d63b496348b731a842dc56338bd657b42f656238dba1b6caf78774ac430f548ff83ceac330434b265603898e1bb2affc6c70c5557ce36394d6ab930b34b0855c78bea511441654e3a54e1bb2a58c2df254e52b20b7c13f025e0e6c0b754ad8ba252b42f78565251d106e3b486c70836189aa43c36f07a952162da9449898e17b29ffc2d52c214fb63608d308dff17cc1fa86fea7d706cc0da83bb2a0d4f862e08c66a79b5d3c2e18c7481a705f406981b6a72b05ec0a281b48bf34e5465042e98bf20ba43ec53c7817e05f40cb53bd8eea1b6c2aa96f4a75302fc22c8496a59b1a9c92592cd00654e569b68c708aef1acc2bb536982fe065299fc16302954c962d58178a5b716ac0bf85cd2ed54b361ff849090af1c9c42b5287921648ec45d82c12c7a58c20c0c1812f0d494e45687270be6494a19fc4e1067d20c631b82091061494eb6a88ec89c717f427152118d9e52c2331c7690cc5412e908938a92271c9cb9e49018042412a47dc80d0305233635186e68ef71a84a7142f58d8e55e20c0c181077e0bd2329c6a329c50cfe2d0865285eb0cfc3bd82f503020eb46598cad1962326c47d8865122a493c480433f8ef60bd40c083ad196632c464d878f0d3e49dc27091c727be1c046548baf0be60b9c19f96848ca7194c32a865b290a1e6a3bdc2f50f325cc2257c72707ea521a17ac2f503020efc3bd82f5095e32c23bdc57f196632b465885b12c065e0c65442f583020eb439382f5077e0eec0bf877b2282494a3bdccb302fe1d340c083ad0e4e2c245ac88cd195a1dec12582c308ae4e44b008917248613742de8893115a323448993bd0676593a92ac68b0f1a1c9c3cd89cf1216242445d88ad2da93fcebb18ff2a4a732cc6568c570b4a5e328eec6b5250d453631e9636a293210418742f583020efc1dd82f4a28316bcb1942f58e9a1c9c65982f5119b315cb8f890323321dec5ac42f583020eb4659817f0f1a115c2d786a12722580492181950e0e13742de811f119a0bd448b43358d8e5d7a17ac8ad11261d343938c8d2c9e0bd49de8ca9066a4fb2869c7272cfd4206345879aa09701ec0984f0d848e47ba783c08905c5348e34d966c939f17cc9d4938a912f1ad43608d3c912b014402781b083331a740cc47bfa7fe24223bdc3af2e81175613793f689c7139c9e644af8b625de216cc24524460b620e0c9170f6d0666b81862a830306040cc8727180e1d340e09237195612bc656863709c632342ab85d526561efc5ac8669105a4f7c4628baf11fa0dd43bd45d58aae137c35986370b7a22542088c6a89c748dc65585f50baa1d9464d91c90f762d64334882d27be2304b218bae895f0604b1081c1833206043938cb3095e070427189cf191a137cbab8cab0d76301c3c7869f27be2ebc63582e70b8a225a271ccb3038232ac0cc8c07095e0ebc5ac81810e4e326c2718cad11f616b44538900939f32ac35d8c07075e2d6492a8c5709c632b431b868d0b5a238c36d8847896a31aa2d6c6370e9a230c45696c7066e1dda0e0cc6b0382326c65981810b8616b46568e3511f65d2a2d6ccb30332301c25783af16b2211c0c041c18332301c65984af075e2d640c085ad191a211c65681c110fb171463541c189be38d448b8893115a0702423c6cf0d3e4b322d6c199180e32cc25783af16b21b3c0c094b124aa31ac62b84e3195a5a2c654873d0d4a5c0a271c69f259d12be659878f0332301c3a689cf1396060439384af195a219435a8919122e245446288b1115a21f428a8847195617d431b96b32d8e236c3ba837906ee0cccb55963b11da32a464d84e326aa16b462b868d0dba1b6c25a95ef10d6560a423c865122a493c0c08847193623ec480d74918d523ee64d81990b3a5a94355944926aa5862423c78f10ca245c43e89191176211c0c0487d915a0664603874d03021c9c3b78573191a137c2ab964f2e1247ac783836f06660b9431e972321a632a439f86a50c1a184417a811f11f5211e0cc92550ed2315cb4b8ca90e7a1a94331d70324a514ae2269369095512be659819903021c9c34f93df0a56326c2708847095e32ac35d8662908f32cc295876f0ae6323469185570bba4522257c1810d3e4f7c2958c9b09c2066439384af16b21b0c331cc6b0f1e) (q (ReplayFast.packedGroup 6 0x52ceb5188a8a90b1c046bb94678e7632baa0fc4e12d59507639d8ccea5a30b8c1e94d85877e56ca6bbc3bf1b090a3639d874119720a343a08c7e877b2424456890b118a1d2439087090e02187cb438776851b06041468d770e820ef4383941ca4270e241da8c24851b0a3490992d127014d163908701268a5d7c32b89090f354b460c085d324271d0465e51f3acd2350e90995f0984b1c2438096928b2700dc01d8512851b0a340c044a5a9fe0df2146cd37051a35dc3a08cbd193a0ef63a3941e851b06048cf828d0ba60602146c7410d921ac433b8701077a35dc39087070f7a0ee465b85930d4a1a2c3cd890b118a1e342fa87490c6e464c8f9923b04120a3461288b9094a18722c9c59d0b42164c64e4c8fa69257c21ded2d1077a323c3a08cbd0e021b4636887ba877b323c3a083bd1979323e0c08d43075a1d1c6bb87410e0e1a9492b8917122a224c3e395f118b2507c64e94b92586323c2de84df0aae14a42088c6ca83f4e1c2e18c6ca6c3169c8da4d438e8e35dc0c0874126c234dc6d893870b86350a9b0d36125a15076b4f8c9ca6c335dc3a0936127fe32da9b0c6bb0e8e1c8434586372c294b463a08b5aa50b1d249a888eea4971d243458637299947ce34596c7298a1e6a8d7c3892ef9378e36085c30f5d233e2e095fd119d364e22893609b0b174c3de4d7f8ba60f126bbc7410e7e32ea6bac919122e22ec4568caa828f1a2431e81469a6f1c1cb4f4b738e8e507471a4a958d6e1ae45b941478dba599c47184ff115a52fa0a0c5a11a6e5bf43a085a11b6a1a2c2ce8721028223f447b88b10f8e1b7436d9307058212c4b1b9467166105063a08db50b3a1c8438091eb1b2605043bb877506de13fc1e682c12ccd050654a8a930daa1d243a68dbd187a5ddc1c491f30432084c10d83cd0282051c16084c32496599ca0f83eb2ce60b8a6b7cd711afe18cc6bb4ce79ade339a662cd811b0a18f46ba4cc38c6e18c46f14cc183ca327a431c26508f5193e431864e996b5e0471a4cab8e8e244a64fc8cb294a4fe2648c6692ead320622184228c1f1a74abc92b70c1e1b94637d2850f05316e24f90308d4b32042d9ccc3195616cc91e8c5a8b6716cc648845f0d4a33049688c9f089e167ca4294b3196a0fd46628cc30e6e16cc648875b235e31bc2df9166a967330cbce8caaa90b32ac2d98c910ba633166628c6f26c31b049ae51b38d6a4d72352c5b31922137c66185570e4e46cc9688c9f0b3e14241fa8cb50d4a1cf442b52d199564ccc66151b38b6632446558cc3111246648d98c9f11e64b4466251b39112228c2d98c910b3e5efc63747ab8b621eaa8a8c75124d9330e66181851955302e1df908e830b4d8466285d3030a33040e1c3bf278506169b08cc50ba60f142d98c910e4631bc0e18c5b261a061464f41c3a6c233142e983c5181631bc1df87bd0e1e16cc64891b3193e16fc8a881c319010f161e2956aa61b16fc98653618b6632443a88c8126c25d1464f53619902539462d95f1120646642d98c9125a349046375265827a0e441b34b5d8b9a4b0a2d9ccab2e4a33149688cc118de2d7464f85c30b6632d464092652f3a330a932c4e124ca469a990c75f0ace4ada968ccab0ace1d7c2d992b7196932fe3a387ae96bb4c946554b0d8d3e1e922d9cc810b6632ac66192650d224c822d9cc810b6632ac637933526c2316c343869f25a232fcb458cc08b672d746378cab2e4a3314640873719821d1c2d985d12e96467464f8b0d0b861a548c7974f2966521462d45b38b6616a462d97cd193d5f3e173873511d55f362e1974ea5a35f343af873725a152ce2ce97cd0ba25c946628cbf16ba4d542f585ed196a15542b384b119821d1ca5f863d29655f36661932124ca3202990d725198a4c849928c9ea643244463752658b4a168462d94b9193d15461e885510bd92d76358932116ba1b0c66285db24c94c869908cc50d8231ba0ebc23f03ae0a7c10e52f5a3d6502497a550f8452543aa2bc7fd104a515abe5c09901995f26acd8130af8f06fc3f78d12af8b43e47f0850321e15f0e83d90830a063f62405d23507ea527a00ac015101605cabe0c10109f647ea8a4d3b1075207948a48908aea31f24ba857bf89ca16fc94657bdac624afc9c557bb8b7e4ee26e2d69f1b895d6622788b8ae3f1c6cbac56ed886e5bb2af4c23b2bd15a7e2d5969ead0b1d44b4244e38f2e138a9fcc73127f118863a78620abe31cb4b8f52358e6248d29f8c69527e1045e08b95f0af731a7c9ef57b78d421b9a2e5c6331bc106162e5932b2e4a467c1df86772b660f441e7870f0b360614bc797b5ae6e03bc0dc57b38ba64caabd8d3af0fad5ebe1ea82dd25f958d61ea86eb07325c0a67bc5a10b4a33da6cdc14b004e044c06a81b69a8b35142df8d9aa66716dc0bf85cd2665134e22484d2a33b1ab43d5465589c2168412c87a10caa195c47688a723391dee16e877a84230844b1a57ad8d421b9293fc3bf24fd23ce2e588f285b30b7416c51b38b9646cabd5c5ed2c665e2e048978aaf5358f42f585ed2c660f5422480892cda0b7426a57a784860f52bd2c3bf24bd5e8e364919eaf430efc3dd579faeae19a48cf579d8b6e4d52bcdc707272305fc9c85339898e4ce2bccc7110c515e5e4458856af2b138426f8d92af2716d47a052618d4a5c3a3bdd2610cf2) (ReplayFast.packedGroup 6 0x4e1c39d87210ef2593c18f8321876e597c61d431f879e0c7c1c48c2f0ba20de2124d41d0ab60a3439082491c6a1ad431e96ab2f024e341988b7284931c1c0c2858516ba09242ad941d0e8e4e1c390828d2efa17cc19087af122e13e46c595f31b1913e645688930e8e1e3c26f974c86431c1c0c2858516ba50742ad8747270e117c3619776849350740c0941d051a1c84124836f064218f45b943218e0e06145ae941d0ab61d1c9c38721051a1a4422f8a3504920c7c1b785d10e0e06145ae941d0ab61d1c9c3845f0e420de43bc88f523320c821bcc7410e0e1c042aa84ff0a0215243128ff684931c1c0c28b5d283a156c3a3938708be092447a91991c6a0c863d8977684931744383818516ba50742ad8747270e1c84146977d0d22117c3a087010642528c3ba87790c8619141bc888309f2010c1f586252d8e15240288133027e1594bbb83af0f62246448b88bb1116211430581dd00720c8c50a811f01ae143c04a86fd069a0814316824905be36da27cd41d051a191432194a30ba2459c01d81850e420a34a0e855b2efa1d1c9c3870716ba220c1bc85d1142a422c01d81850e420a34a0e855b2efa1d1c9c3870716ba220c1bc845f0be654fc06d8a5f09f25ddc3c783af0f6223fc48b833311d9297e383818516ba50742ad8747270e1c84146869108be28d69e883af2eed28563e98811038a422a441ca8b2be62a12190d41d0ab60a343a387410e421c1c38085550a921894190877322ca1a443c784f509fe273c19893d08643507414687210eee442428186051fd20c8484f455b8f1e507414685f30e821cec39f82f90e42156c5308a5f1a3e1b044418d6108a228546628d811c6a1a24a518b73123224548d08161117622c4a4486090db61b7421a823304be073425c929c942b156c39f8185142a155499c8d6a942b06142ad873f1a3e220c6b0941d0e8e0a343908de3122e22b43ba86331af657cc6b548838ab6061439f870716ba35aa431c73f18e9156e2ad941d0302061439f870716ba32922add41d051a1cfc4318b690ab65e046a5455b8e421cfc146941d030a117c43184e10e8e285445a888911be23d4b5a8b750eea156c2ae97d10d121ad436d86dd0c1208c407584bd110628d43e94b758c7a352a5b4c185283a1cecb2f8180942b228c9bc4863830a5074146873b0e7e28542ce81812f02218a50ac6c1283a1d1c92492aa90c7535c66444d789ae378a229c17f0b3a16542e68180862b5a7c0c04185a83a1d1c50a831510c64e1c0c286c30f5e24543e395f11a6e31520c2c315283a218c3a393870e420a34bbe8453142a4ffc14687410e022d5c2e68b4f030a0fd4363935322cd218e22993ff0e7e2d8c9c7873f10c60ebc6084863862a114c39f8c61283a1d1c36187b7123222ec3c7828d0be61cfc3908863162631d4125973a862b114c50a93ff283a1cfc3838cf9062a2dec5ba8b69263e5a7c5bb43158d8633e450a941d0e8e0a3439f8c870f5e245c48a88ad0f8e4e2c2ce83150aaa17ac2e68c7918a24c7c63d43158b3a28542298315283a1cfc1468c8719f21d1c39d87210e021de43ba836f0c660f3c1ea82e11aba069cb758197018e007cb3681849abb1674bd44cf988a628549ff941d0e8e0a343a0873f05f21c842e88c8721162d4c36187af122e245445687c7271616742f685eb030613342aa880f08161de43ba87db22ce05740958605200a0c848604a1598fa16160c0941c88a7507422981810b0a114c6b44585a83a0a343908e350d121ad431e8b7312320dbc45886dd05820f52229d41d051a1cfc3908d371aba38d434486b50c7a528c5b98919122a058445d88b1249e522430486db0dba00ec1198dbf27da5aacbc0923507de13d40e78a1519f2160c2c295ef08a604243e153ed8d6a1a2431e88b10db61b7407588bb291210d401d8ced14c235841fd844f2c4e4d726dfd41d051a1ad471a8919122a1f1c9c597812c4e31426aecdbf27da33a46ae91b11a394fb6a0e828d0e8e4e1c67b938b120646649f687ae9b7f50743a3873f1b7e360468a96a52e9d4b060af80e9258159b636382df2cda4a9cb2285f0afa31cfc6a557cd87921bb2bc0cd751c695df634887470c6649f448c8917122a22ec45687c70c0e4e2abbbcb5718aa16e4650575f8d821b0c5a85687915a230ca0e828d0e121c04bb29687268d5d2e0ae84a4a8971a4471a86b50c7a246448a88bb11621f1ca4496310db61b749c583eb08ce077425882c10b3a3144a2586af0921538ea7183d4ae8b0e241ea54a38e8e38d4a0494bea7a7063424843158e0e1c1438187010d460b741ea83152945218e35182dd27a519963328862adfb092c8d056f3ade614bab1ac6a305ba58d297fd2ff0b424ceab6cc4e107ea167c28856c78e0e1c042e88552a80303ec0a794008c9f113c2cf84e10d260fd43c785f3193e232c93c88a9114e22ec43b88b9111648d423d84730d76144411a843b01ca056c327549f87ea527c9fc56ad870e207c42756a38b5617b2162c2c509761b7aa33c38907995076a33873b1a6e5074651568b8e1246ba91fc6890b4a0fd491f95f0accf1d44ba2541d8e763214b33828d0d22507439d94bd18e559ce3a99716accf1cec39f8cccaad71384ab555fd89ca533aab5c5a1299d531631888f8a47f48fcb575485adb21b6aa0ed4852839))))) (q (q (q (ReplayFast.packedGroup 6 0x47620c2d287271504260c2810919110a6635193d8851b1a44ab542658e92532212fc6a1098e115c2d3849082135074084818082832424af84109a83a09940c2828d0e7e1c1c08488fd11ee22ec3e39235062a2d746688331194d0426a0e810904ca06148f58c9913e627dc43194b129c504260c28ccb0b660614a0e828d0e0e220c2c2810911ee1f1c0a041098b0a0a34a0e85b3110606143838109121205061f9833107bd04262c2828d283a16cc44181410d2209940c287210e0e21a408483f306624e2c5ae86070e9a30f2084c721051a09942d9869110d21824a0e948907de00ec2c2888302821e340c285f30e0e242c48188b11146097c3ba92530eee181c2ae81cf063e04241758c6313ea2d7463b8ca70d6e1144b3c9623117202843e141098b0a0a34a0e85b3110605043488265030a0be439087071356306c5ae8c3d18521dd42ae88b10d6e59e4b11810905d9097e48188a3121622c43c686f70e9a306c5ae8c29187a1adc22885a10dba22e42c4825f02e25a0c57e4141851a16cc14c8265030a5074b458da10282242c458855b16fe0f04a268d9f0d660ef22adc6910d721b74160974482830a34a0e85b31106061438383f30b6650740a081808533061439f8cd10e0e1cfc146941d030a0a6413291eb11ee1f1c18a833103020f7e5ae8ca6862b0fcc68c41418e0e2d741328185283a0a349c583b702810a66132828d246a22f444783f5030a507439f87210e0e155c26f93932652156c6ec4265a83a0a3431e818505321c8417c85b30e82345c6c182651b8235341ef81808533061439082f9051a50742d982990e821cec18a8c8904cb168c348878d0c8a190c2f984e107ea57c48f9890b1212240c45d88771116228c9fc97072b964fdcb6c85092d6a232c08480e50136056c33381250fe61f7c51c80b509420994931473b8c8a18cc32182f91a222b1c5618d7d0ccf0fd4270859f0d2257c48f9890b121222ec43b888b2e0e572c9fb96d90a120424072815b26250a66146941d0c66061414c8dd3051a50743198185053235242d9828d283a18cc0c28741053234446be83df1b790a660c28b690532329c2d98741062a06141ef8c7685332da40c28d63030a34840c28a630e021b1c96a82050e820c54b69828d0b661a443c685f3089a1cec37286e7259e133416082dd251e2df4593839b0d8a092c33387cb05322db61d683ce8e771d040c28a630e761c04351866f0d8e5b4c96a85ab24ba59b41ea86ed04825c0a3a0c74116d30614a0e8a15830235b23a0c7412be62852545c4512ee52a1610e83992c4128560c2941d051a18f466548c3a1e2181484d48638ba21c1c3808569027e15323a0d79b0b660a34a0e86330c7a06146f58dbd158a2b246be84c70b425bfc6a496f12f0a367a31fc5ab24b916ce0c2873f19a1156e2cf8dc487bf169414686912716242c43b96e3051a0fd422f87410e0e12c42d5916307be1024205906f0be11546197949288a74d246784315830a0c5463143f386624e2c2298cfa862b0a3439f8721062a1a441f983bf0c7e57ec2de85d30bb2337c6698ce32bfa33821f9c31507e6168414686910d9a507439093810b7a176cab5934519a90fcea0e81810d9a1c04a4e8c54862b1cfc63042518c7a1ae4161923a849321dc45d86910be60fd422696db246a4fe423d81cd0cca191404e81e7103a09420c2d41d0e0e092418a8184866316849c5421787ea57c49b89392830b1cfc10b8ca5042e06142e18862842f156c1248185283a1d1c3c7828d05f21c8410b84e10b8616844e7938b1216242448188bb116222b48cc833118e24ffc5a842178ab60924a0e828d0e422d5c1f985b3242630142a88869115a230c10b93ff1941085e9c5890323321d1c31e8865042e4952461c5a519565ddc0c045518ab62d5c1dd941d051a1a4412481850b7a238c484938b2be206042ce97770d6a15421f9c55b16ae0eeca0e828d0d2209240c285bd0d760fcc4718909271657c40c0859d0aa25dda1f9c28d283a18cc2ad8b570d2209243a3872110d2230c4568a152eca4d1c3038c05066e4962198c6910e8e1ad431e888329121b7436d94bf10ca58c43bb83f3046203ac2ae8331097a5dfc1be4a1587820924b43944d0b65220eb4b92bf2be1156e3618249030a5074146873b0e7e220c2ad83ad076e28542e18c7514c31d1c2d0904b245d156e9f38883030a16f42788249283a0a3439d873f142a170c2e0855b07a20f3c1cd8a61192e27aca584a618b424e2c52fc903233228d63d88bfe942b329460287b1122a1f1c9c595f11aea3154b2f8ca091071614124455b8d860924a0e8747051a1cfc441855a91ff0ebcbc64883a83a0a3431e86890e4258522adccc9181a168482587b089f346643d8437991fa4ef2124c249030a31ec2e18c64849334dc63e418586f20924a0e855b051a1a440c2873b0e42597c6418e350d6a18f4a2589192b7258dc5814379849231f218fc645046658c2124d41d030250743a3855b063e1ebc3608249270e06143838b5d18420614a0e87470ab60c7c3d786c30d824e1c390828d2efa1c1c5ae8b6d242634ba190d54b10010c7e18f836f030a5074146855b122a1f1c0c0938b2f0209243a393870e0e2d7439d8321079d0c7e3838185283a0a342ad89150f8e06045ae938b2f02245c45682490e8e) (ReplayFast.packedGroup 6 0x18041b2828b044a2ce47614cc59c9a0cec7584c4ba9fe0e1a59cc6a504122d92564cf4906ca412c339867d0bf619ac2fe8cc51cf62b2437385cb1bd6312c1ce820914b63a541408d9e959333145648ccb048e2ce40b68365074e1c1433587a70ce61b9403b844913ee4a3a564c247167205b4339871b0bf619ac2fe8705073a5d542e586e505c211249478ac9157139ee6628b3902da19cc38d866b0e0a39ec1238e83073a5d542e586e5259e0b84224896901293a0e1238b3902da0d941d38ccb0e0a19ac3d38b390ce61b9496782e100ee11244b491c29cf7331433586730dce332a662c5fb0bfa331465e4b3f84122cfa5cac5fb0bfa2e545cc863117252ce638687050f0239ec30085fb0cd619cc37382df05ba07f438292770dca1c343c08ea91e922ce477e826f1c2632f4884839b2bae378273dc5cb1e91370673d8e828b9737042fd85fd198e172c6f54f27a35e10f421d8f26a35f504479c4f1d8bf617fc78e4e7b9cf6186c7464f219e423d22825c5fd0c0253e2790cec30c363c826f0cf491e2618147544d9f9bc2367c5fb4ddd8bfa1a921b2cddd06ca1c1493b4b3b8872130259cc5fb0bfa2cec59c4ad58bf618046db436586ca2b546ee85fb1df2412c52d8ea7235e44268d0910917f546868d08b14a35f19f4335921aa3430ea45dc504b87120d9275ac6730cd61baa6cac5fb0bfe3cdc20485b51b2937de9018e449be30a140fe445388a61dda6f7c28f1cf5379e11982371d2d37962fe86011bc90d966ee870d0e3617f430083b706ca0f4c6f2c2df05aa087a56ac70525962b525fcc5fd0bfe14ec2114b3f9d2a181475a4ad58ce619ac6ee86e70bf62cfc6f28ab715aa379c6ee4b3f95aa37742fe8b3f17f237c46f78de79bce4ed26f8c633199d379e8be81672a5619cc335928f08921b9259fcac50c662b4a59dcb3f0c662cea56acad517f319ac6ee86730dcd2b566f38ddd0bf617f4825838905ba2fe456a8b3907523bf256acccf0c661a92564cac90c662b526f3c7050bf6379c2fe8df10c664b2c6fb517d8e1a1c6c2fe860106ce2354a13517385862e6a8b2c66b2a4144266f381e516812fce2fd85fd17e5427e18587f4a0df08cc9d146078cf619ac3034ddd99963774825c7052595371630085ff1b8940161858ea49fef1ae43598b9497e72fb43188bf29fd33aa4769826b1c2537767a48dc18bfa37026e2c18724f537066e0863d0c6237ba6e0c5fb0bfa37746f24dbf8db23b4a6dec10b261d36de12181fc9b433a34a928e7c9b3f079459e4d958cf617ec33585ff088a125c2044d8ba90602f49224d838c663d226c0d3b5198d35f6089952e8c3f1d24392863326a2187a6bac44909b135a650a8cae97f32fe45f6863317e5358e2e787bc9ac30384545c15703791af62fa86bd1515357622492969a971a2c4884d49a4fa491c3104cdf830232ba655d0f7216e09ac7bc4c3d8062086421049e78ba25cda4ddd1f313f123ce06a81b08f7f1efc3d046cd89ca506a2d4c6970e4618dca619322878f0f1c4e88c3d00f20154027807f0b52159cae18737138226d43668cf90b8a16fc4fb88f313911b3626a85e5161916a603d807f0af20f1c4e88c3d00aa01444dd89b50d9a27242d484e724ba154c33787010f491b364f38cdf0d9a27dc36085c32e9e32aa366c9e700aa013c36697630d4a278431b91931f9212a48bd43c793a215544f783c7136a35242b394b913ce26ec4e48cdf0e4616849b689f70d9a5d8c352924b13c135266a4804f00aa30f44da89c11a9627242df8cf89a9b45f47e1849f22e5352e1e394e513a135264e883c7136a35246a589c10b7e53944e44d4b93a230f4028804f078e26d40d9817113de131c4f0868b0ace52e44f389bb13921c8c27084510b42534a6a4c9d10bca30f41e389ef231e53944e485a1137533ee02780512ed10f1e4f783c713c226bc03c807f19f626d426a84b500aa013c697cfbf1a2f12a48b74d118e46492a67dc3c713c226bc61e807900fe26d425a84d523050f1e1e389ae99f3460c8bc849f1f8d0f1e0278c3d136a01441e389f723625da44e443c780aa26d402992690d9a497ca5587670d4a27044c9841121ae08241e3894699e31d7c2be4ce180f601fc2ba4cdf8e8e1d244fb86cd0d4932fe3608cbe987b274461e85cd1391331631886a4987b30f44dd85a10b3e27bc655d23d135d1d8e03d807f0af11b3636687632da530f64da85d30ba217344fb89c11b26272261dc6992df930a6221959300ad306e120821c96ff36542e08daa96fb014402a855296f70b9c1ba94b696ef05fc9214b7584e202d25b4c5190a3e40da593c46b094650a2563c0552b410a7695a855a852f0a7433082969587091c1714a398b464c8a431c5ab0b9a218a4d5c70f0e3a0edc9324863a9ca05e4bd547df8b6a32ba3e5c4410845156e3aa855a8f5704243cb867b08ba5bda3a0c7972df6166a39fc74f0f6d1cee0bf85b10f5619bcb7287a88ccf13849be4657858637b2303c0bf093111f61d6976088eb11f432b84748b671a5c2d196ca89f313e44814585abe24afc9fc455d8d164c1a1ffc3ff0931156e35e922087e71e5cb4e43298212010401f832887bf0bbc8d742ed8d3a5e5a084c2ed283a04240c043bd8096543a18fcc652f7e31e218ac6af2e290bb663e810982121c046bb42eb81ea)) (q (ReplayFast.packedGroup 6 0x18942048773046a0dcc1138239110e01ac9098298910f19f42fd866b0c0237c474b42998bfa180410f828b20960cbc7898deb053238c46ff8e491c325f2c3efd1b91a250a662fd860103fa54b414c8d951d2901be037806b044e17ec3008e331c024b8452d81fd05f2097444347738c4a1024037806b044e0dcc74885fb0c02390c3ef8a5b03fa0be412e87731c22221ea1f95728fbf01bc0358e9125c2412c19783572f8e396a312c40906e63c4c7418f1d1d2217eca84862525c2062c82583570fbe39cca8492e120960d5c0358227046a3a7472495811cc51f7e79c82351d49102679e8f130812117c8d74635aa0e0b34a1044099e263a0c78e8e910bf617fc3ef8e831e263c7479383731cde10247028e9102be0dbc44386351bf6384c3e789d72b0a35f471d818b1cd135f678e8d7d031639d26bece3d1c5a127c24e8e15034a390231ac6351e25221e7418f131e3a3c9c1b98e6f1c0a3a440af803724d110267028e9102be0dbc7898f1d008617ec2ff8f37081201fc246950d1bf61f3c03a89d7110e12f478b8e0b2b0a39ac05b95ad239e388428f8d7d1ca537ee01b8039006a4a1c6fd4e05a4ca484ca2d47dfaa1654323b9cf131d0618d62fd85ff2a150dce7898e830bf617fc31a83730ee6542c70847739e263a0c31a83730e1a1c143c385fb0bfe10242468e0d1c0a1dcc3ef46358e1a19f438d85fb0cd617f430082271c7e08e411d8235045e3b1c74c8eaf03fe07f459c80531bd618d48f34e3f844e17ec2fe86011dca08dc11682331d9e3b047538053044237ac0ff8b3922fa18d60c5863486e73a449318f131d063c7479383731d22038401a8f130bf61894acb8f1e86e73c4c7418f1d06e63a44070803524c63c9c72795971dbd0dce74880e1006a1c34382878724c63c4c74185fb0bfe401494b8e3f0812189422f8f19289e1f741b952978ee632bc78985fb0bfe16d420450059d2202cc38687050f0e498c7898e831e3a3c9c72790050ee6365465750059e3208ec74880e1006a3c4c026944f0fba00d43e787db0bf618042ff8f370812024c22f80b7232e003412e812503fa4012737ce4f1e25388e11c8231046e3a9ca848ee486e702dcad6809b1c460dcc73742bb8ce619f42fe86010482087c11091e106a603dc15d4e9d8bfa1804a8492e11d3a088428f83571c914a1e6ff95091c0948862fd85fd0c7a18dc5524e7b80a239ea2afc439097a4a6c2af4e839e2648847414e5582be054472a527b8a3e0fea934d3a31d214996026804b1d6d3cd679a8f1a9d0719cc33585f125d232bc3728e831e91498e0af8ee382ba3b8a928c22724a24b8292cc0e92a4d359e6b386331ac92f3e6578181179d39ce7398f291cb65a3c5f8cf392a623c7a5f3c5fd17ce2fc41b2863d17dd494e0819502a4970be49044bf18bfa2fc45f352499e52127c78f522982f654a2910c4451e6d486e2c085252855484e1ab904a9e6b3cd428f8e56a407137c28851af8bf617fc2044e4f8bfa48026dfcf491b7e3cba525ca4b235e146428e8e4ea35f3c642928e548fcb1f9405a4bf988862fe247dc7f911f5442607095809fef1c3438c8f4b80a201542a74eef81c2551a76cc66b0e0a1e9274accaf1d0717ec2fe94f69cf7042c9224e4d9d5623ea1b9c04f06e51f2e2fe85ff0f9538762af81810ac137ae11f82a524a1379604d80e3016936f634994a09b3f026405a4d8b861a04926c1c5e30ae9313606c97ca97e703a40df4b99809608bc3e74b398e361c141939424902b09bca0342c781ce20541634ac98ce619ac6f286e6916f0e4c82543658c6618c466342c99e960d3215cc37516210ade15b8bf305722b241b28205059231321b2cac905720d9445b85cb245122de15b82c91d810ade2fe860106ca089415b88b722ca2fcc5ca8b391d610ade45b8bf315920d942fe8601056e08945dc8b391d5e0dd45cc8cce856f0ae41d688b706ca0adc33e866b059a0a02622c6730cfa25a60278053057d0ade339867d0bfa4754a1282b6916f360c62281dd22ca2fcc2fd85fd15aa0b744b48cd10d4a32f4665872b116d360e564871b0e0a0c92626cee5066e3b02622cac907a90ae615c8bf395921c34382878306ca17f462485fb188a360c6264b998e1a1c143c145cb8bfa180411f822086e700fc30085ff0156043401942c995921c343358705259e1e0c2e542b99b3e377415c8eef15923b645cc871b0e0a0b24726837306520c9c08581a9248a3a0470e809702ba2d2606d96bf01990dce1b983bb169118d638d85fb0c021c141948325064e50146de42c986e62b2476c83650e3617ec2fe86010e0a012419d81531d62088411282af23a647541138e1d1d920c9477c80dd13162fb45f9863505910dce1b285fd0c020dcc75883bb04490dce5648ed906e60cec726819f0352399c7408e1d198b036cb5f9532973301440298cc485730ae46cf83650cfa19ac2fe9165172a2d94166828123aa2e625cad1a119a10ae66cf8ac90e361c1419282b917292e6e7258e5b0c36393a5cacb950e0a2b2438d832515aa0f525ccc6730cfa5b425cac70515921c6c19281dd0cfa19ac4b482850e360ca43828d8a92d3548c2fd85fd05820b3416e8b9317362e645ca86911fee37aa15cc3650bfa4754339867d0bf6180403e804f12d207f416682b89bd75994b184d9f8bfa) (q (ReplayFast.packedGroup 6 0x1c8c3a3877711de0cdc4cd4df18f4a020c0408085010e086c5628903233249f404280830102021c10d89e50f4a2b1469bc903233232fca268a28958b2a345518df915012a8e6fd892a95231ad434594da951b27ac4dc89a9030227924d4c5b713512a068d5896c94fb113c2d1935c94f71eb470a8e2694f300f40218a719f0645a42349184948b0794bde4a43a5d624c2519c6371545114e391830d0616114a510c5f31e4528762ef87b88f4b1e948e689f28b6316c44fcc7370f5126ee39c93968f171e2c84347a58f4a27ca4d4c03f007a066a3d2c7a52f6629123d2c7a52f6632ba3d2d7b30301187e20892168b4f275439e89ea8787268c39e89a8853f07942cf83f52161086e10d8df1012a0a7c5218df1012a00741e19215289a10821e1c29f043637c404a8a1d0b8a28f214fc21b1be202542de83c314c5086e6f88095003a16f41e185a7053e086ca268421242a2a7c23fc47f14fd086e2de83c102920f0c10d925b0e1206d40bf817114ea27cc30f89c50b8626ea10dc5bd13f2159c00e83c1029228cc2aa83c304361084b6392150082010c30a820506de16f40da817127fe29c451087a494eb16dc3d44a7194322adc5668ad32cb62a4a519c76d06ce0d8c38e821b0842154a38ac9730b8625ea30fca330b862a4214fcdf1012a010402196b10b7a37c404a85a7053e27e42aa876d02920f0400e83c30e2a52e42b3944d0842154c41b871d040a48ac1b787a514422adc5668a3715a62b1435b861e9443170c5138a292e7228ba3d2ca8115262a245418a8d0e6218c494247158b7a27e400e857d289a10843b68149078216f42a9871d072648aa23fc5c314490a7e4fc876d02920f0400e86cb0d4228842be92e50842154c41b87070e2a1c64bdb80770dca0a7c3d2847f29cd28862da930093f31db40a4854d2e521c747f345a79be2025402185bd078629c453c85a713f238545108a9304be2a7a510c0430b8a288412f8a248b4f37c404a8a7114f216f41e185a713f328642e289f88b4f37c404a8a7114ea29e400e85bd0786513420f8e1514f6169c53e85c5145218c45154a7d959a18c456245a7807e010c53e8a37158a2a4c2088a9f1ff6455c2d3850722e929f62de85c52e3a288253dcab90b8a289a53cc5bd078627fc2de8e152e3a299a534c0431c2a299c12f8a6894eb29c46f880950082010c53a96b113fd29d66f8809514e229d42e280410086184c35389f894eb16f41e18a190d4e5c3c3838e1515264b0c54f4a719be202547108e2d0082010c2de83c3289a34dc53e8a1f14e229e453a869d0c2529e639e8a7b0b4a1b040208043096a16a47068a789a6f007420f944d0e7a117c2de83c31c622b5c51b8ac50b4a104454f8d3709aa2b3425a85ab22d534de34e8d372e1d38c62e289b29c5b16f41e18e151526389e53385c51441385671385c11c29389e53e85c3143d38866f88095137e16f41e18df1012a5134710801d0846117c01e80430b8a137c5148a2707ea1cc47138a2b09aa18c48ad8f7322ae11ac28c93289c4f171451383f514520074211804325d624c471385191c5a15e4517863322bd38b60208043258e25cc0f290b29c4f0fd402191589c4300fc01e8a7d1c2a2a4c54f8e198b5605fc0c94e158b7e28da647cc8f23d5383639c86149c130fd48d44dfb859a465239ec73d24c137e608482ef2ea9094e12986ad2a3137c602780510b7a0f040dc4ddd81e247c26d8c0ef05c5101607884d4815f10fc20240ad81aa00ac01480ad015e47b4b6784209b1751d4a17954c84234804108936a9737037cad2498186163fba3e5c7572b8d0a362e1828c8c4b5024b2741eb9d2201a607080691be2036c6fc8deb1c02543470887411c12186c6ee40699be203a406b85fb0c0200f4a0281eb24b23a8402780a31bd63bcc75c87cb0c4a39ac0348e7b1c7a0c348fe46258c0217eca028ea100de0fac33d866b130238f4a8f825d27a6031a034c0e903d6394c47d80e903d637c492c804f007a028c92280f91bd63ae40348135068618923e5c0e903d618046f885fb280a3a8492c8deb1d72013c01e80a3248a03e40348819103e1fcc5cd8e5328d21f2c19d8f0507923b825cdcef3007a39ec6c58e3c8f9701a41a1946883d7036c71381eb009e00f4051817b248907ae6f88deb0c0217eca028dfb0e821f2c0f58ea88f9717f45cd86a48e8317f42ff95c083d701bc7a486050146035c06a8df1009e00f49228deb0e1a1c6438d85fb0bfa1c1473d81ab028a1d049cd87cb056e07ac7208e331b6238ea0f5c0a30e1a035c06a939b056e1c6c38287190e8201bc302804f007a491407c8deb0bf617f40f5830d1dee3ac47788db19a4a186c6d841eb80d201ac2fd81250fda1fcc402881f2a8607ac7328ebf001e34940ba4dfb8146035c6fd80d49bff0f642094dfb9be2028c027803d248a1c6438d8133023a0a9c47d80f91be237ac027806901ae51ac09a85150f9637ec1a1833b1e063b6caa8824702d235747844dfb81f23acc75b83392aa23abc75d82472b45082e10581349be3039c76940a986e602a26cac42d28d935f607e91fa910f10b49384773886249c2312cf0508130a9ca8343738fb6203c0c1412baaee04aa037cf132c0e3c4c74185fb0bfe542c03742998bf61804a82940525c101be2048773045e18941b98e9100de) (ReplayFast.packedGroup 6 0x1d0e2c280770d161ad401e80430f620ebc48c978d1162167488986de8e2b086c49287b11251161610d894500ee16144dc931113221cb447f45859bf226b44dc89cd0b0a0eb438a89bf2cce5be44e2471593725a6c0b891f3138a586c38a458580ee26e4af889032332219491889e50ea226fc2b384f387261e2212fc7470ef1092636396de80ef26e43cc8041008609244ef825f263a01dc35092ed0b0a281c279897107524bea2c2c25f25da1e6403b86a300864c7401f874307261ddc49389370b0a0fd47fc830b22151dde12f8043263a1e6403b86a325da1d0c1c989d52be2242444585a50e5a00fc021858507ea193c0f08ff922161fd43c481012e091d0e4d189290c9e25aa27ac72d0b864bfa12fc99109ea097c3a389e488ff1a7423f44f5922a1f1caf889ad122a1f1c6fc86a1262e1e7c66f859d2601097e4c884f504be1b0c3d789b3076e16f43d6821b01024904b9b814914d227fa12fc21b008625244a6936d04be254a27ac21b09ea5d0491786c112991c5610d80830102021c0a4975d13ce15f227ac3ad09ea27143bb85ab19bd13d6af889031146599cb348cdf2d9a26fa124c9df043609244a2447f8082010c309425384362512124c2530f6224543e395f108fe09243cc80770d424bb44b842498f6224543e3824884bf097c66f4249abe21cb412493c10b3a337c98089ac88ff1ec448a87c72be21d4c19780830086021417c91ab09ea0e9c23f8a112e5624f227ac7b1122a1f1caf891ab09e61e6403b44f38d421a8c497447f922e22b4396803f00860dd43bc8555030216ac6e1425384a627143a9821b26da25343a993870e5a0ebc19f82e70e29094e08487530e5a086cbaa82e5128a27141d7833e849300f4020892b11ae277a10dc24925da13d412989b90f4a086c6fd847f126a4db4498447f9bf6086c3d287530e9e24a4a268938843713d412982490f4a1a644b9821b0e8a1d443a9874f08fe29fc4d08a6713762a0a23fc7a50e9e1d4c3a8874504a626e42d093b11206228cba4899b1372094c2d087a52e9228941248393076a287c3a18a28843723bc27989df04a61a644b983a911de13d44dc872d04921e9435a94db0b7a086c53f8a7b0ace241a10dc2530f4a1ad44dc872d0d320ea4a6d84f508fe1e9412989b926da168427091ab010a020c04080870d6a1cb434c83a929b6086c48488ef0f1e266c173979311d925ce27a825313721e944bd85a1122225ca477c25313721e9447788db2766265a502c2e71441265e46d88ef04a626e412487a5270e599c3a2874f130628144cb89ff141226ee1da83930e85260e6a188ca92f3168439686972676232a477c8ef09ea11fc3d248ef8f4a23bc36a85bd09ea0924040808714f613542b385ee91df13d43d288ef1512170c51548ef810a020c04080870436094c4dc82490f4a010c98e88db09c216842e185c11486266c3d2875304a61e3c47782e7276224245108a2691df09244b689cd279e26fa46dc4f5138913ce129879909e609223bbc17f2dd51d0e2b38c250f09193e1fa85a50621185e39c833689eb273401f803d1c3113ce350807684a7169c4f5824925da25b4129892b03ca26e4020804309c74bcc96f89ac869704249bd43378082010c353861686671ad436e43298082010c4dd4311a7624afc8d4428d8e62193a124c9b906221e9454689e50e46020c0408085010e092410d8ac52efa34da124c991062217cc55187a5151a27943a3878f066625b419489e50f4a0c445518a8d0e461d1c01f804102120c8cbaa836f05ca09244ef86b524aa522c1348146849326cc3d2878f151a27943a38aa3062217cc199872305161b0414689c5066e26b498895f10492242a19bc03d0086115c2d7953a865300fc020832906de0c8c54689e50f4a1d1c18885f30f1e2a8c199896c865327941888a8d0f4a4c2448488ad0f1e1d1c55185f30666180c3918799268e1de4b27833711da0b941a583290e86260c4bc84e312f64db44b9434b810602141d381092ea90cde01f804309ee13d47fc4333a3560ea41ba82e72e410c4655187a5151a279439187470f1e020c02180851be20cdc48488ad09e60e9c1998a49134625fc1ba83a906221de2199c4f3066e240c8cc8909115a21141998df10f4a2a344f287230082010c30a86130e021c1c334869d069625b419b8909115a37c43d28a8d13ca1c8c3a388db0eee1de246dca8d15460ea46f88085010613cc1d3833712121e944f287230e8e1e3c0218991062321041ba82e7296e0c442818edc86971d1c4cf8a4f12ea2954314837505ce38d410287790b7a0d2c2aa81330a3a153451e477786ea2642279c0410086042430a89d4866f2a34551869913ca1c8c020804311b50cce6f88a8d15461a643d289e50e461d1c3c7803f008217d419b8919122e245446288ad0f8e46ac3cd89d516f623bc3bb877506de0c8c4b58975066613ca19bca8d15461a644f287230082010c19b88db8f36275446d945f0d4e4c4246dca8d15022a8a19bc7a5151a27946f88aa30e8e1e3c484833716f6275219bc909115a242c45888c50f4a2a344f29257075a49f435d8df115461a6439187470eee236c4778e0d06de0cdc24e86db252226925bdc5f50082010c31b86130c2a1a7408489a514aa26141d48b7a9c1b2424456890b118a1e9454689e524ae)))) (q (q (ReplayFast.packedGroup 6 0x138c4f5401da5da005a00cc0811f91005e00e808312da138c10d803f0082185c0439237043e006400b89651292255c345803d12c61d2480384532185087e02080430c2a585c30940178036021410d8083010e48dc10f80170103454c14a90e48033020c04392370c2e007400c8305010200f455f8631155900f60438083003200f2040ca090c62281a00bc21b002e020406a896d007e01047d08f89061a3eca043c3bf010500f6040803d0086021c9e1847f0cd219dc24d84990bc2136200ec01d003228ac5128081010e117c26a808304a628a42d38a2f0c6e29e22d3c08309fb1d6c6bb401d8102021c00c845f09aa086c01e8041010a169c4af84b5003a0b8c6558924803b086c00c85a712be12d435b84e312ca1a5c2268081010e117c26a808312da006c0208085003a16f435584fd121621fc45884ab0db610343419605043e255c30d90908d57010c8ae44fd8d2e1cbc983879b08de13f2341c21b0082010c3028826803b086c00c85a712be12d4040808708be1354041801d270210843418d1723051a0e10d8017010203547df45a78b4e185e00c89de8b4f0204043801908be135404180170436035402084b50b4e3a7c7518f9f05260efc85542938d1a0a441498ded2ee2237a2d3c03f1ffe25b4186913089fb00fc01e80411eaa0c347b1408380ee020c54f43378d061252041c07700322b342718ad70d16086c4b386b9007a010c27e890b1162298c041859d0b4a168450c8a932e56124c916894286530b0cb0f408380ee25b400c8acd146e13f44858a631162169c19b8ad301060ca42da8a188653138c03b8ad70436259c6f6923f05862adc1948942810701dc00c8acd146e020404380831432135425a9180810701dc00c8acd146e13f448588b112da169c19b8ad3010602040208043010a021c30b8ab922c6181485f433780ee086c4b38041008618f455b83370c2628643548ded0586250a2d3c4e300ee2b5c397821b12ce1ae491d82c1058646544a144fd80ee0064566896d007e00f427e859d033513f6271807715ae1cbc840447f8eb61eea129c01d010e094cb02401980ee006423f8c0b131911fe271803d0082235c23f931513d511fe01e804111ae24ac021931d0f4a275200cc03d0082235c27180770436020c00c801b010a13f45698987127a2b4496e83a9043a0e9c4d3847f155a07948099725029513f64b684fd25ba1b248cf808501060e9c2d3808501060e9c88183750302267a27ec07713e5138e27e84e302125d549ef87110d55138e27189a912f9138e27e873d0436020c040801700360104021808505f21d0c3cf84e3215244a41859103074e0ee491b91252276087c30290d101aa255414a8fb489c71e7c3a182f909fa086c0418081007a005c00d8041010a169c18683a71eca1d9c96e83b9246e1eec85790c3043e19a433c90952a32035411782e31f46426c148809909c620e23cfc74305f213f439e8083007e00f40208043010a3fe47ee8f571fe209bc2d383a70ece0ee43dd90070cd219e43029519126d1d0e27e87158eb61cdc3d386ab8cd25e822d3c93111fd0c161828a3289fb01dc4d48a9e878708242ad43058c7a18cc55d4253a702173c20f40778f3e094c2c280770d5a5d5c657425380ee0f0c3cf830504a6169c27e893d0d561cdc02187a7124e44a2355c9290f3e01dc27e893d0e6e094c18283c30b4e24ec344874311de1b0c01f803d00860c1c18687a711fe3d5c7fc86ab07261814497871508d251ea494c79f00ee13f449e873704a60c141e185a70082010c85987a7124f1aac49783f5126513f6129830507861d0c477879f0b4e079427e48ef930a0b0c4934743860a0f0c040821b010a0b8c01e80410e86249c3bbd09b0eee3da23a1c081060a086c04282e3007e010484d8fe1061a43b22d3c08104360214171873d00822a9c49b897f0586426c876803f007a09bc1868f5280ef094c2d3807705820b0c8ca892a8b4f0c144ef40778f3e1cf41e180770d5a169cbab8a968b4f1d1c12986c3007e1c94344863d0dba52d4471896d10d21d0c3044077860a086c040808505c624ac03b85a7008218f484c81e512d90f0e3cf830504a61b0c03b803f00825bd46fc832306de23bc3a38935134a0f0c49487250d1218f416194b4926b0c141298077075e277c49594810b4d23be97689e48eef09bc87644fd89fa138e01e804126350c163bb80770082010c182879f11de24d42d3830d09c626e249ac03f007a01047ee826f1ead24c601f8041060e0c247ee48ff807e0104851830d1fd523be3cf97b912d90c1603b830513d51e960f284fd808242a2182c7a50eee020c01f80410086021c39e94d524ee3bec8548ff122521c8418281e512ea0fd42818971226648f42be43058f1e25fc5568a4906160c143a3850309fa50623d2d7b90f3f01dc4f54777807a010446b879f127a01dc3bb89332e4606023bbc03d00821dda3cfc077007a0104a6a877791ae24fa3a1c3071301161639b93f2866f010402196b080ef1d0c49580770b0a0cdc35a86af0d1600f4020804304fe59dc1608499092a1674258923921011d0e10d89450e86161403b8041008637e44b6890f2d6227523a1c585066e01dc3bb825305861d0c4c84777843625144c88585066e00f40208743058209fc49543378e421cb439583371491) (ReplayFast.packedGroup 6 0xd0c0e283bb20e900064f186a508221aec3a792411232231430e82d1000201840338065006a1b5498e869d259e194490788c71eee3aaca8380cd1f750d061a0852e88ef018c033852f0a5a137c2b14475875e26b2225d32113790f8e3af92b68283222c0a042d18d4a2a8c168869307c62b3c3958a93117a223c22585b914b1112e3498aa3159e2a4c45e888f10f222d445f872b006a00ec52c85a508f611d454b865f0b250f8e16886a50a1e11dc3498a93117a21e436e888f116a22fc395803500760f8c23d8475152e112c32f8593147618fc520459380c2018c0338065007600dc2c985110ac21bdc44f88852a8212fc318861c87c716742d28a3b1482159c3af925d0b9253041f185e688ef1a4c54988bd111e21e445a88bf0e561a9401a803b0b72248c2268a97298a11dc2ce84b10be215c42b789210dde294a491c72b0d262a4c45e888f0b72286a36ec0350076113c2d1847a8b7300ec01b85a524050b4655189e305a227a2287caa313d10b4601d80370d221cac54988bd111e0b4436e89b70b72248c2aa85670a1e137426f8b5d14c9248e3488a930b6a22d445f89dd1246241c3c449238d4a247449196130f120e4c48f49dd898e17c2483c3a50746130c2f846dd8d222a4c45e888f0e561b744fe85b90b56280a36ec691152622f4447872b007600dc4fe85b9140617342f585550a1e1374b4f45b98b422a7a169c39d07a90b4635282d1239a285c16993ff14190b4e3488a9310d2238c45a863106660b0455642d18d4a16e4168863113b90b462dc91cd0d222a4c43488e3116a466436e8923159649f42de8aad05a20b4c4ef89068dbb473435986dd058227c4556d19924ae2a9e1d683d0954747144f14a9f89c25ad254bc035007659c254ac72d0b421384b5a888d10ee00d401d869727ed2a4e01c803b0e56182a546c29112d92a2619d96bc9507547c186881f0fe624c215dc3090fe9005e00b82ba9503005c9144a7f802e39ea53dc0171ab929e600b8dc48f57005c3d54a69802e2b1a533c0172f091bbe00b86ee94c7005cb1a4a55802e5eba527c0172e11292600b94ac9487005c9664a3d802e58b251bc0172d4d28ce00b9648945f005c6f44a2b802e5952514c01724dd130e00b84c2944f005cb154a25802e4932264c0170991287e00b962e9433005cb124a11802e4a9a0fcc01703f1282600b95ce940f005c9494187802e061a4ffc01729b113ae00b84ea93e7005c99749eb802e4bf24f3c0172511279600b9070872f005c1cb49df802e3fd24eac017251d273e00b9244939b005c8f04033802e00ca04ac017012927160aa927a919f1b0c46749ad841226b24dfc26d04d23d8a4ddcf6d04d642a24dccb61075e303a4d9d60f128623d24d6c55b248e5a124d4c01708924a0a4d3c1530269269621c92c08cab1e3432a49a38d2a4532443c04d110d199e3c886668c1f183ca4949a181c258324cfc78d187509463918250877b00e41de46658d265b8a32cc6590cc9266e0c08c7c932f1ad497a48cf8ea2233a4c8c72f22912636396956a930f1cb497f494d8e562532355d6070d55138e25a84e2930b011c5cd46298cee18a24c0c727277525fe39896d890171a4c405497d8d26527a4bdc6932cc524c60a7893092eb03f47884973885637fa03bc44300ed25c611495a692db036ca99496b8eca358a4b3c6b51529259608495c492c70424a41432582120c92195c10906550c9e084832692bf1c0c38287070e0250e24abc16902d61e2237fc7310dfd2556344963692a71a9c7f9494d8f1a273a19fc72d067d09663c8825892930384ab449458302355a0ddc17f0375250e394949a927f1ca49f746d78f221b5a49ec725291524ee01d9358927333ac037493787ba564249ac68d2d5d24ceb5f955c926303ec092488781d2221a497c4690b4d24ae0a780fb0a4a033c6bc44f989f24c8a494c2cd14d9216e28380fb029e216a2a7c7010e0e153a493c05500a2139caea49259196529491a460f802e1b2c8ea875d131253d48f481090c1d24160e58d8a91ff34d470e48ef82be071a46dc109241100f63508249213a17f438592f9295e00f40eb91e529cd235e1368de490df005c8e148278a4a56023f4c44728791e9606d8d7c819f1fa443780cf0022104a3cfc31703b20bda3a1c1cb2a8618cc107473d886600ec074815d0f9d1bce0b581310212518c22385790efa56ac1f094388d5705ac223857d0aea1dfc3be959b2872518c27495aa8d0703840748f788c2f0e54a11436786c64f741b346138e461cbc48245a781c25612295c4330876455a289c5c52945142e35b887f096a14aa271c44d0d6e12aa229c68f04960b0c13943f7886a0fda211c03927f50bce08482f306550c160aa813684a71cdc31887810eba1a9210fc5130de6142a0ffc27f050a074c0ff41d5802e075210dc01718dd07569498782810f1b3ca26965729ea5942042c69d2a71020e1b388d506d1020600b8051257901de29d8057005e108a021c3391a25010639685a12676369201fc10907920c8c193824303aa07f201ec6a10d8e1314372401d802e59541e8401b806a0384ace4017802e00f44dc85a111b5005e00b803d271600fa00bc0171bf2264400e89e50436251403b89f3010a006c10e803f12162314b0e96810d4900fe021801713aa01040848614807b)) (q (ReplayFast.packedGroup 6 0x2aec8284e9d80a608fc04a4e95a1e614549b54e7383424102542d4931ce62a12741c235045e42426f8c23b1be139ee07280e91ebd39ce178832a9cdf0264aae4e4181d239021b1c04f06c539ae8208f69125e43c218ec31d018d39a687e851d203d398e7319185086245ba731c43b085a45ea25cc4bb0972335a727ce4f1cc6039406f8f4c9cc73d7406c8f9a9c9f038407480db1e9d29063b08a409c9305444914e43809e03b404a4e4181b63efa71fd05d1f2e3eaa71ece3d213537fe2228dfe9c7b550c8634e3b8b621eda3d2cfad20be3f843d290409bff03d46ff49418d161a3c4a04e1582ae3852719c0dd1f3510fe02a843f012938c6013814a9c5b05941ab814a95a7011c7c7426b84d62b4a713c027018d38860b28e20827303ec09c49c580922712710c0810716052a70cc43d22e138560ad814f201938360a8815f1f9d37fe18e811a9bf7055c07d94fa8ee701343b9412b82ae04aa6fcc113029537c621e95169bd303d426d473d8fb61cf26f2c6a92591372e07095989b8b1fe42ba851511b915ee221853b02ce15ea3c9c67f0cda1e4c24a85ba9b8719ac33d849486bf0d7cafa47eb893e55643f589729b5f042418c871e9b13186c3524d7984f259ba6b1cd63045a08ec11b90c49ac7432411590e89abb07448ff4d4986aa5e3a6a1d447018d34de0b38a689a6b08ecb734d17854a087611f821c801f0a3c007492b885a12744954ceb9f3e2a0c7d84cc1998233ac7bf84671ee933ae234846b22c533068ae8f7908de4602655cfad093e43ca637ccf9094612747dd4c3b9f16127c7fe49bb846608dc84d47778eee4c6c4dd47a98ade1ea2612c4e526865efa561c0f315852e6e6e5825319be35925bdc1550a3e158253dc04f14f50c16081843924a606041824acb847600dc0ac944e92fb03d4222958a92d3057ca3247e190e21f82448c0fb28d51f2e0478f068f5315c44f98a6c8e2b10444758891242d1a1e2e088ca8b631d4c3a78751186516165658b1486c703bc04a42d180a2014c1b1426785ce1f2a129c5b1238a326c13382530e6e1e9c33487a9238e16dc5bd8dcc84cf094c39b87a70cd2099c5bd8c8884cf1c5461281e504a62e6c39b87a70cd2327c2de933114ea32ca129c7151736113c3c88c2505a21cdc3d386870f5216748e394d50b0a25a42f9873303ca30ec35a8c6f09c24fe450b897d116a15543e68bed04a6099c8534c6f8b6e31f261dc5b7195925a639b91c714ea32a238ac7151736161445f8ae70ea625a42e18b0092d31614a6a8b0f0d6a25a499e8b028e2b1c542c2873714ea2cda612c2d10e6e29d45d74bed84060e8c3c44b9b8e6e29d439b92f718ad2dee1df847e96e31ae435b86b316e12db60d183d096bb1cc439a8bec85a30e7439b87a90b6e53542c28b5d064e04bc1ea92af0f121d7c2ba82d1159d2d7638892ae95af09bc569c60516152b464ee8b9c959f023404982e2908f32b44238c56959b1b648274969875a1cdc3d48a5312d216dc63e87370f5216dc5d787370b621ea42db91c725ee161462b8b091936330465449698e6e1ea43d386690b6e16c456683ad12d22db41d2847f07a227cc55f875f0ad61e024b4c6710cd225a2566c3ad27ca1cdc3d38669075a11fc3d485b715892b2e56d83af15cd2b1e01d8039006a3d82562ccb316b20ebc6034a99844627343ae8a990c4d2b062f284d2957f36bc6c44abba0e618148364ab98856567255bc1b32cfe0352556c093011e15d2551c3f5117a223c10f4a9f97fa0b9c5d24a97975a0b9c6024a9398260b9c5dc4a6585e207f252cc4cf099a21bc3c44a53873a0f3a520c109071a1e0a3d5c45b0f5528ee31893f094730dd43a68778943708741208782942f0fd499393f8941b40c42348f5894073d5c2348ffe93fb3d7c83d846920fd278eb698ac087c30f8420341118b32044409849dd97720ebc5a149d381fa427a4dec20b064a0bc410e49b781f63c424d8c487080526b60aa842f0a3e38720e2c339038a1fbc4d3462382be188a32fc68d116259d445c430582aa158495c83048cb7197c32d977a933b040c0ba49958bf61ce438f495d8d5254e2105c2ef0649033601b815701ce1f12007c22b28ae1f9c066800d001e082a4abc16b2b112546081851d026d248e06c96bf189924863ae89078e721e0a463c4412b9922fe1c983b7079d1cfe35d873e91675d5c91e85b7272a1ab42f5964d00391f962278a390b46534236ec50d0ef2047c1b783268ca308f4b64463faaf602643f240a7814e031a30ec2132e7d179e16196588b731e44bac4593818a59dc9bf45638676551a297c44f26b914b686190b50c364252287c0f509a911ee7ac8f7b0a3e3dda23bc44509a9112e26785f080032a8c00089e8868303cc17142d187760f3a033c9f32c2100064f1800109fa27c2032d1f52c99000600089b080c316d42f6400185a2274c35289e30e72112c20885c524824b2c000899d0e721d3c965891f122a1f1c48b889311161cb426f96b5242e57c4996859d0aaa241c4ca40018d4a278c22584110d761d3c9208919118a187448b889310fe17146a493210e720b4401a803708ea000403084e300c627f449086a70802500c8dd8f771ffa121c4ab916f0db243cc4f9895080c7224c26f834125e10186030806300ce0194328895d10da22cc408889f08ee) (q (ReplayFast.packedGroup 6 0x162e228858b1bc5408633786770dd5406e03783eb1d523b0c71c8de12a85405e11c82310456424a705c06f08de119c70550158ce619ac372501380de0fac0628f4ca01b40b481c861b2039402e7c9828f20390ee622383b8a00f01bc21b842b1e3d40161db838f07a53fee66f8d6a97ab1ca43938bd4924f16444934ff58b5e29e27f9c4e124cd3fbe8bb947d21c13f9e3c7874f269649f266bccd707ea34e27eac39f01293c8662a8b07193a193c5d646918d222c2a27ac69909e9384603783eb1e1e3a347948e112b3e396a552cf211549125e34494b488ab115424b4f5d809e3d7222cc45901a9115622a9694852756b4149957a9f9f1d943de467f8cda19fc24a4fcd87b210ac20b47ef8fde22423f5cf9d20fe40ec83d87eb20f93ef67b4910920813ece32083f89f63203440787f913ae50d409b4fab820655fa7d2c10328d53e5e1618b149db33b647c7cf4314f2338a7c4c723247524ce07489328de7581c3794f1782ae3ada5bdc7912e1525462178b7a8f3f057c4a845e78d1e179a307c0530c1d043e087879e8273053c09c4e0d82ae38324d8c44513613c26349941e8437112410d4a29878228a23a1c22f0e85348e3c88d228d7b1e4435e47bf8e5e1efa2d4c6b30b5128de0848a369a07350425a8d029bb318c46d34d6d9bb2340c2d28d6c97032e045bc4ebba70656342a94e97836214dc0db455d8e46157270bc5071a8936d64cd8cae9b3712a48794d8f91221fbc4d0412982523a5a6a7c7f9101a2a2a6a2d1691c2e43c24cec09f13392e065c085a1171534ce11b8ece9a5f460c94f90fc8c9b10ec3264609a91a18224dcc9b9199d34169ba95f923d25242637cd0518dd34a66a78d2f0b8617046944d2f9a6617146c74d259a5e349464e4d2f9a8a36d2686c15d02a2408217bc2f10649076eab382f703b60a02684c243040525760fa895c99f3489c36f4a658d121a3c585420394ca080a675c1dd08a531be6868d08880b11242024493892645aa569c02f080d241e21493a28f1731bc6978cf883c7038405b41c38386078c99583c51e460efcb9b81671b351d9e119822d21291cde483965c8973055c0a88fd0892712a47de41c383c6070a1dcc4490925078e7c783b9034e078c1dc810d02d6294c098449b81b655c223fc5b50ae5078e2e985730ba6078a205c06f27463a942158f1683c7078c36a91c11ae90d9e06d80e11ea1078e3ad83b90daa069c8e487bb03c63e9424d844719c2470443783ce83c70ee47c4818d04a60ee47c480a5034206940d392371de22b4c3ad87bb0cd247242ec8ce1155a4704205873719c60d9c3388ceb1af2088c1e78f9704ba3f6c1ce842903c63aec23f917e83c712e47848bbf0ece1e2c0a893a30c82078c85e4f898bb2094c2dd819a8e6f3e2439b87a68773174c1dc4eb18a564e8c6ed8eb09f4f4184808833b20b53e9606283d115860f3a70bc6d922b90ee636a91c11aea15cc3ad83b90f2a1b548e48e172a0e0efc3dd86731f4a05b43bf839328e606c27d2c3bf0ae61d6c8e491c1155a03149684f879f0e43fa70bc5730eb60ee41df87bb0936255c0c846558e5a19526f7cdef1c2d3e8635782849f3f05440ae90229f2340e480f86d920613e1e863861b21e538fe06181969c6738fc7194e83a9e209fa1dcc3b91f1d33ae13c96c28c735dac8ce8e2702610ee62e983b888ff3a0c23f81512746036c7c38ceb1f4d11fe813901b1f9a3e4480a829502ae036c31c43b984a61e542ec83bf0b7611fc1e781950ce605b41ce97c886cf0e4c1dc83669f371e0c8fa94388817111c20585750e724a927c4c5bb1f113e5e1e883cf01e6281a007cfbd21ea037400741d581e60752472cf691f061b647bc436791ca0d9a7c6cf8d1fc13e3e2e985729f1b401c36c8ffe9f13338c7bfd18121f61b648c84f73a1f63f8428390f09187230c87f44db8892136a7b1d27502e93d8612985ba9ebb03bc0ea4f55a3ae417a007d02f221e43647de8153001d19c605280c6866f19c419b4f538b2216ea7a7c491031e370a248c66b0cf612427a6c66b0cf61262532c32714ca0c8a08ec71b0e32047279bc10b267d30ce3a5874d0e9230ca007c33b001d2b4e0248ad29bb714ac6ed93a29e3b024c78e4f23811a02242bc4f1d811e15e275cc1671bf13a5e74b8eb9212e08d48734f1582da0e9a143c66b0cfa0a1a196c32d06d13c4e1219443065a508a342c27704f61a12784cd39096a33f2783c3bf03693c16337939e9e0719a49124d058c7a18dc6824ef188861092770c0371dbf055c9d14ddb886e10c48aa4cc387522c02247ccc3091e376a76ec72f0ab93b3e0ae95009d93013402580471f493aceac794431d653ac68b6842b22b52b4e0268ad2977f1b545df4e979d723ac2701c06f04fe380c7648ecf15ae3a5a3b3d029206a181480b43398672551a1b3c76706cd3b6e04f96c0823b04744e7425b8bfe096a769c0e900920544ad292c49d470124751452b81d206fc40888130fa6221c2954ea5807603a47524e3f81ce38fa719ce331c7d3afe0a893e3037938ce0758e329d77402c7ea906520a62a0c82c4eb9847208c411b812921413ade8fb8f152af5107eac78031083d3ac60948eb09d67180438f4129844e04a46b14eb1846608ec84c4ea588664e8a751c04b008e3e32750c46719f93a7e35995b69577) (ReplayFast.packedGroup 6 0x1d246244c41a332378a380ce0d1881153638087070a99037e06f8fb98946504a623c74f188d124e249849d09463ee270ac0f123b134ae0a483b70371310670a8c4102aa3f2a5cbc439086641da112c225044600a404580d488b3116424a44bd887212f494d906c972315b42b5809496f31cbcbc64b4d82be34aa56fccaf03022de24c8cb97169a2e4456f82e7132141b621c856083ff1abc0ff451b82da15d228bc5170a3509663ac82589b2f17746cb4a1b8bba286a6c6d09f2e91187e3aa861e9a630fac6f24a398e5228e2475c69d0dc9182634486088d771aec2e185c11a4d1aee69885c51b190d3631b906c838308241d786bb0bea0b9c3a881c111d6558442185250699429e3aa8759189130863a88c208fcb05c43f24a058eb22812850c6b70c6e521237dc24b08a21e4485086f70df6468cb4850a188a21e44946971711521bd490f50678e4642020e0c6c3075e0b9c9d781c0986f10444859067121130863a98c36863f4904610429d98f231945a98c01053a0c7a1e1c755082216fcbdf8c251152155c4628b610786303a84fc7c9123632fa84cc451089e313a13ac68f0586092c13a4fe78bea3f9a257c557095d377e9a796b2891f123c6ef4df9837237e40db509193ce0b4a83ac60d177141c60b29472986f1d1c61b42d189e60e4c96c83b70ae215bc16889d49e4b1d1cba0429d84120a72510cf25270918a610c862885fb22b439486890c7a0bf45105067918a224c833506dadc2441c2f35067ade6156a2d4c5a90d494176228921d2f7d41160428bdd0f1126461ba89908ccf245c48a97470ccd408631e93f09ff744cc812851d22713f5e36582d52af13dbe26f94449e4b4dac6f24f179e2e3db250dcabf227107660ec8a1a9ca306dc83881b89b8719bc33b86e49b2f2afc89a4d6d82120c9c6b4c7110f05354636c917a9a031c1c38787829837306cb104c419c1a38547eb4beb806e4e644ba4be386ce03647ce4bdf80de0fac6e14bdd848a07ea5e9c091213108de071823704d92f0e222938285972fac5ee8bd3124a2f0a136c26d0596235a5ecd1452156447c7b78ad722792f263b09052966b0bbc1934a198d164f123dac15b02491a166bc8279005257da22ec6e120e9029e0798685014d003e13e800e87032f245ec847517bd003e3da8b35157e0e040ca812d001e165c50c845c967706dc0d983b71e6d1ed600787b5227111760cb8195001e58049f5845d1e6d2cd60078381032a28de84f81968f6b28dc00790ad05f236d43b7839d0f6a003c1c08a37215a36d41ce90af28fe165251bc381032e065400780bd01822adc79b83b7036e225c06a4a19a14e28da494c88516750e060bf8abf07020be40bf800f1b6a1dbc1ce90af0f6b42148c391170306057c408884d070e08ec8c64787873a1e221c0c17f157e0e04856800f22710e060bf8abf0f6a05fc00790af05f242148c3815f03061e1c408876f073a2134494911707020e1c197822d0466437ca4990ba8f6b05ec12e817f001e1ed422f80c5033604c40a68abf215e41b24a2c519085e15823dac17f001e2afc671918e8f0f32bc6b48cdf1ff625143668d50858f08dc163400f84fa003a392c7250c7a1ad471a8b7312320dbc4589495079509f61298db4801f177413e857f0f0e05fc0ca8197166a286479b8be31b6a0e7481a87b5284206c41dd9493217a1344423800e97c742b48229067030620344028176966b05fc8a0878704fa13444239180912f0b341da83d08f0f1e1c0bf8897143342c422b845c912f06546da8f37204111760cb9421032a0edc85881b108ba4824b3794668f0f05fc8488db489970edc80983ca84fb1774850819520ba3cdc0cb85bd1b6a408413e8787073a132c3dad47f2369132e6b6942103620eb41dd88970f6a32b448c88b109962cd469f8d010cae2e2a3c3c27d032a3cdc6da9021032e286422b91b502221c1c38781690f0d28666b6942117c606c213ec1951e6e36d48108197228235b4620839d206a09e413e8a1898833cdc5f181b12502541a5f1c3ad07765ccc3da84cb123221fc48a878f09a2365c6b58d3f1baa34046208be30ea2137cbe784e3096a3c9428f8e50a043065c9ff95070362424485e82d3204142f61e4947f0b3246d422e966ea043065c0ca83d5074a0444aa79020a1230b74817963b0b3141762ee83b72142065c0ca905d2162115c22e94212cde42440d850b1832a16644d5938f022141761db8197032a0f4416682792a0e259482e50af993632c42d08c7ca15b2ebc65883a91611429e1ce8db4a14305fc2ee50018a0e400284fd20927d5426604484d8a12f036c07d909386125ada6afc23b289d25164a28d5ea1230f2c1c49208a10f036c18496b8a0eb1b8c16e9026a0e7040caa8507182ca0e4c6fc506da10a3df4832d1f927ad417690481b0a0b32c3c1d48bb2a0a70424a4b505181b65b027b8cf71227e452c56b90ac9be305846f8467181ea19c25e8c72d0e561cbc5e8504b87522ea2348c6990d2140d619294910e3a1eac2cc4a19832e02f49c48963143200cc276859894334e2450c501387220e3c04a4fd5a026338a6ebc13113d5340e6818dd6899731f42d28c5687430e847ea44c58996131404a41d383a6090c9e4502f8e1e1c1c3c0502984aa00ca196d6dd0ec24f6c1964edb81b63b6a813c0f5014d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fa165c3c90361050e38d85fb0c02501419580f3002e19cc05e963905ae273c08e81431c724ed45f382ca8287005c040814318791e9e037803b14dd1bae2f783d1138a508438d80170bfa17ec339866b0dd61e9c51f832b1b7e331c1e88f270c0258441db9647132249446f749c5817a06b408e49bf80de0fac7488e451bee04aa493cc6f1a0d22de00b85fb0bfa35ba058c67b0cfa29fc0d580b08f4f005c339866b0dd636fc6c0440b9496280215bc4ff1e790a1e27f89c485070a0c11d822f1d5d0a0e772822d1d8109ae0378ef31c0e24bc73341879502064200bc70d0e0a1e0c13592e90e1a1c140b68247030e5424141844901ee005c10d8a6900de0fac2fd85fd1bc22a92141c39d0e0a19ac3d3818705060a1c03783eb092224047c74287a5d201bc1f581872a1200ec2fe86010bfe159c6408e05050e0e34a7c8f3725c23a440f58ee31d610a1e974856f0506061c135870d0e0a5934480810d03aa065a141c1872a12063c136c2870505061e1ce866b25d209ac123816d00de00ec1f5867b284a061c13694e9092229a422480171c0a401c04092e1137e3a42136c18704d628ac135942525d2091c0b6828701e629a4702900704da112400b808125c239d4748426da5d209ac1239425050e03cc33586730dca22dc1c982cd25c23a44136806902da29a4702806f007615bc20580811a29061e1359425048e4ba40b6806f00760fac33d866b030e53a45348e05200e0adc49384490912005c0408e7925c226fe0f58e2a924f4ba4135824700de0fac33d866b29d21c343398bdf0dca063417191c9079231144938ff517222afc2ee8f46856f09ac0c39425018a0a1a141c06f0bf63bf47a48e1315ae3aa20c3c2b70cd61c1497487a704d6091c0b68187089203dc2f2851b063a0a0a0c3c2b704d619ac38292e90f4e19cc37288b707920afc4df828319c2061a4dfc26b07924ba438687050ace15bc2ef8f5d1ca10afe339867d28420afc56142b784d64ba43398653056e11242f2945c856f19cc13582cd0ca60e4c45b9425050e03cc0c6892704db3d24797826d177e0ada493d2e904d6091c38687050ade177c7ae8081036509b677e8e45061a3aa2135c3d5073a4ba4136806f07d609ac24884491e9a03d4493890110dd249e974826b0cd619cc373826d00de0fac2488f4d08925164974816d04da01bc1f5826b0922112400b95050bfa17fc2b38c811c0a401c35dce9114ae3912135c3d50cfa19ac136826b09123c6215bc06f07d617ec2fe8be917de2e8c59f8b4684d709b403783eb0e3609ac15b8f4f064d0ade135826d17be0adc0628a3e856f01bc1f5871b1e9e0caa135c3d504da01bc1f58f4f14b64ba46df8eb504da2f7c2fd85b50b5e02fc061818d07a209ac1d18b911c3e2aaa135cce1023a0efc0d682b716fe3d1a118c71b0bf60c941188e03241209ac4df86d91c210a0e2dd8187124e0642136d2e90e1a19cc33587051df21b9c3c1950904da1aec2248de905051aee889826d0cfa19ac77c870d0e0a1e0ca8482810ce61b9c3d38dbf00de3a6c67f8ef508ce3bca136cef90e1a1c143c192e902d601bc01d85fd0bfe159c2b78c81200e381413680172a0a3a4403493a302a24b2c79b8e5c84db4ba477c856704da1c3438287830bfa17fc6408e050cd619cc37387a700de00ec07585ed1b7e283c53c92cb116e3954a828e910816054472b8e5308ce33a2136c66b0ce61b9c386867b0e32062c2ef85e5143a166c0758dbf056e1aec0c78ef71d9a39c47078e2304d93be688992e90cd619cc3738ef90892143c0cd5113a5d21c3438287831df2112433586730dce19f42f28de91e31061e30085ff0b76061c0c84fe99502065278cc285147e0a0a77cc70d0e0a1e0c77c839d14b53be66df86730cd61bac2fd8e1f196d3b8e0a88e5c9ceb07ac037803b1c574e8c68ac15702a238aa67bd509050533a66748cf71a29295e037803b00d23b7a507c06f0bf6295c50783f5155538de0ab815d1c6d1cf60378e911e5e3aa47228e751dd208cc39e954c850719f4335828300de0fac2fd8fe89c3f01bc9718ea89bd7387c6f592649d8f094c74dc39d215939e6143806f0bf639e2135c06f0bf6381c74d826b1df129be03493a2947f01bc1f5866b0c0209149e440eb80d23a140758e7c940301bc2fd8a01147e0fd45374e999e3201ba744c06f00761f3c9d189d71d0a3984aca8dfc9cab174479b4de78b6a5082118cec71bce08c474c4e479caa391a0b0c1611dc63a2270fc04d008e387a887c4ff256538bea8e8e2e9bdf01bc01d8e331bde386ca8e93a29cf339e47408dfd15ae3a32883d2a3182105860b0815f1cfd3b1e6f38ec69c8f3a240aa8e469c97012c0248e4a9acf32bc0c08d6694e7186c53950f5887a578254dccaf153618cc54e4fe99bc23fa458550e78ce619ac37350df82a6057480850d982121c441779472a18b151479b485d885a105442e84be987b024404983a6811b023461e50c38912134285ec489155d3c6621584351e3142ee01884028843478c21050b1845e1dca624c74d189142be119823b218542ae07495a4a13f3d2471c8be697c70d9c5f18f5e932326445a34f979f2e2d926f7cdef1cf9293e16f8a4e85371b0c14d4a4f80a2293c5245077ac76490a7e5c5eb1b6938362549412988f1d1c3a98c469893) (ReplayFast.packedGroup 6 0x19f600b8bc888bb005c22e467b802e409a339c01720a519ae00b8f9a8cbb005ca39465b802e350a032c01700c9120e00b848286a3005c1a843f3802e0fca31fc017263118e600b95528233005c08c4633802e50e2311c0172b35181e00b94e680bb005c02e4601802e511a2ffc01723e917f600b871e8bf731cc62f8b112ebe2d842e186970df5172e34c8697163916b61cc839b1421160e2e18d8c89af170c26b92aa899330143d88b5689231c8c3968d86891f0f243c4444ba9665efa210ccd317762d9c60a8cd519b2137c0e0440b8e7e38ec3618b8287f7332c4888c70857f332c15f8b5e856f0adc43243659222313a165cddf0e921acc93542c7a89a1a9215fcc0d09f2317215bc5ad0d490a663b496ef14664842143cc77096a318a141c389166901a62198068838b05440e240d981b218fa140c747189109b63a890a6846f1c8c5ea410f869e043a118c5a3246649b4378844f0dee5d442c142018e623c220fec5b70c7107ae1208a9883c3174445940638eb2018a0c3c15f11fd058632e865a8287039c699412982ba0b1a08ec5bf184902c63988a16810713fc311406f8466274a034c46901ca561c4ed84c0802f17f4041806900a6015400b8dc11539005e0348017010617ec2fe8a9b00d20154803805103d601e4029804500fe020c058806f00760fac33d8f3f1cb604740a8953d05324e8a034c0830162005c03783eb00d204a4248844917ea08c2034c083002e17ec2fe8d670162020c037803b0bf619ac2fe8f3f1d1a3ce4034843509fe057c6b28a4714f2355c8b28d6b19c63f542d18b2502860fec49d851511e23c7a0a1c5fb0c02089c0f081fd1d4d04a60588ed90107005c3868719010604a40a185e30401050e02a8051016201bc2fd87051fee08dc0a184c7030e28045f881610b4a0fd45868ab482c3008400f80170bf6132452e86331499050e11b80b1002e0154029805100de0fac386867302c2050c7a6829904da0b2c91084ff281e278a136d00703d601bc01d8f391cb60a1c78f42379fee01540298051016217f479f8ebd1e363cd453941298ce619ac372812884032df43b1418780aa014400b8ff714022fc402985fd1426282c1368557281d04a604180b100de0fac248805103d6015402980450076061c08e82371c16119c14c8e851ca605446ed411d809e0154058806f07d612447948e2508ce49244fd4083a2ca080408e8187050219ac33986e701d611244ea870d0e3617f4300816b02ce2ce404185cb02510a06058867b0cd617f42ff828108420a042f1870d0162005c03783eb0e321bac2838e4502d657b42a9860714fd0a06224806f050211bc2878e1285033d2411bc0170bfa17ec6378d0706ca342a100c6730cd61b940c380b100de0fac2488201046e3d22136c0170bf617f4672426b88ce130211bc0170bf617f424782cb127216942d08cf2840302c453c411d846202c42f88201099a112c36a87411d3219cc2fd866b0c022a040cb86e71bd63c34a02811c846302c47f4420180de061c15b86ea830f02c47a1416180a2015400b8ff714022fc42fd8161028502c60588187002e01ec03f857d0162061c00b805500a217ec2fe8ff714d62a6c5f841878162015402880170e1a1c642da818716fa1d8c20541878b6a005c058805500a217ec2ef85e1202a3fdc0a18a0117e2058691089391561050e7fb801700aa01442fd85fd14ee2aac55e836517e104a6037803b1d223d24761901b00d238dc21b881b173104769da816100de00ec1f58e911dd23d246f08069215e502a058c0b1002e36d2075c0f70892281a05cc15917d502c605880b901d617942fe8601031e04a40b083cf11aa0a0c74887411d3237ac3d340b9816203ac2f285fb0c0202e43a08e991bd60b7c16e8ac903fa38bc4c840eb81d6063c67b83d481d702c487380b98bca1cf2058c0b117be19cc00b806f0bf619ac2fe86e51e923cbc709893908d2249a058c18f0cd619cc00b871b0bf6180405c940506561b9484f80b10ce619ac05c85fb0c02501438d832b0dca3bf4079806f07d63c3c12383c902da29a46f585b5031a03ac94094210362484c15f40eb9d5219cc33586e5002e4944722830d14ae2f9c74640b9816219ac33985df00de0fac2fe860128c23c3c1e883d50b6a063405c9421076e53e414c8e1b0d7502e61ea806f07d63c3c335867d017a0a0408e951b17f20a647028d4714ae3a42058c5b51e4e005c03785fb0bfa050c0c3818b01d604a40588e851bfa39e47308e8d08d22b5404d8c6f04ba02e2058c069016104a6a84826c8163058479385ef016245f42e582831c963a22075c1870316050c2da89bf01d637f47408e611b4239f411b8e7e81d7058433e866b050a03ac79381c7101e275c13581292e3e358c744804b1c023ab446b8e648253058433586730dd219f414280eb1e4e01bc1f585fb0c021c149048201025222dc7448231125926fe2fd95091c06388c33586730dd203ac2f783d11b7e22dc1aa8e54916f3c9c00b85fb1c8e384474489391551061e0a181868e7b01bc1f58df70dd73d24165c0170bf617f467388b6828716d42d585b70b3a063c0c685fb0bfa18042f785bd0dd650140a1942105960f3c46a8e1b0e790b2ea1085fb0c0250141658e2f1e4e484c70d899180de00ec74892e114dd0b2e0f582cb1c72)) (q (ReplayFast.packedGroup 6 0x2a4c5dc837506921a94b358219075a092cbb08b1486931b1c3298bb90d2e2c548d0864f130e5eec65e85bd19321a7433182f5149e153219fc267051a333a15fc5ab194e0a3614c82670b5616d415f835927fe5d841d6859d051a1384baf83490e8e2984b8b833f17fe0b9cb624349869231ca15fc5ab0b6a0afc1accc7b18a246c46324349ace6303a15fc29904ce16d42ce828d27fe1cb415f89b90b062d443058c4e857f13841a485ef099a17ec15f87470d9a16b4b8b8c6707aa05bc4ea43498b7a17448d38c212e2e31ca15fc4e10bf61d1cb8b8731067d0a3639685ab0b6a167414693ff16ad0a3662a84f91809099e14c828d04cd0a76351844f119622a43728679114a32f2146c2dd14b21bb2133c2990b5616d49ff826718f60a342f784cf099a1e1c1d08f20851b16742da85ab05324ffc13382bf18f617841b68f21152e17442de8c7b0e5a16cc3b7931d010a4adc3769609208a56340ee860f0e8a1e241fd82df05c20004014802d06de0e9404a80c701aa04c41ac84291c9e3b24380828d0cc2102c48b884518d227647c281832746203c3ed8c0506920d1c498820707522cba146ca970f422424481884123320c3c20589dd173d099e14c85cb0b3a16dc2da85ab0532099c14e872d236e17842e8836d051a108462797490f92243448d86910e7a1e84330968488431cb427092b72c121d1421097170b0a198427a428d8b7a13843b786d5152a25e446587c9123619843328bed051a092484e86ed07f6563460d82e10052031c7b88bd90e0a5c5cb42875318051c1663689a51575199647596090d6238ea330c58507522b4214ec2990b960a642da859d0b7a17842e8829d06da18846288bd1277231e2310d04b16050a76b04829c84cf322413385cb94b217ba133c5cb0b7a099c1b68b948bab5d4c0da43a1a63a0214201878900620e845ee428d8b621a5c4bc933d0d860a322d9c6990d2e2c621fdd7cd13fd0db61ce89fe851b232c3e4891b06da38ec39f866112b20a345c7436d919622a443b8b9315c20fd42ea8c9e8533021c6bf808d8b6a023210cc5f52f6102362e997872f6617bcbc5870c810f16ac2db8087194a16dc0468087199107b60f68324811b021c2d585b70b6a16741fd86b50b660234279829904320db46778d9319b50db638988cb0f92246c71a88ab1b4502362d983b70c42174469588e902921db4b4d80ab0e3a13ac2a5836d011a0352310c3fb010e16d42db859d18c2113c35a935d192d16ce1fd8087099216d42db8c6118221ad43a993cc8a5f1d4cba744c98b6e321a1fdc0870b6e334210ccced0a5e3552043c219010e16ac65042998ba20fec4744219810e086414c43fb8e3a1db40a483c101a60fea10cc5ab0b3a0edc15f8c7b0e5a420448588c5043216742d58c7b0e5a420448191990b650a6604385ab0b6a31542ce85ab057e31ec31085d10e5a13241dd939501a631a425a923f193a0a6499087a68993420448191990991188615f859d0e5a420448191990b5616ce64585a9a48231a215fc5ab194d021e2da859d010e0afc6658c5d0d2e0edc2d49667122247cc0b8969b1a4d16a61db85b309e616a22d9cd530d9a4f9466342bf810e0afc2d9868b0b3a16d4332872d0f36242c4629667076e314c10cc5d11a5623a40a4876d2d3602ac38e84eb0a960db420682050432188435246659a96334a2d9c2bf0b3a352c35a808714fa16cc8f98171076e5a6c63345b38d6a29f46a584f31a3616a61db83df11d25a6c309871a87f713ac10a836c857f16d46318087057e3222174c5bf18ed0afeaf8890b10ee260c2de83b723e605c40da938f0bde482425896a90b65099e4bc898719b9098679b8326810f16d42ce8087190609841dd928116360fea130c72d057d021e2d585b7236e16d42ce868b0fca138439682670776021c1308d4b18e642043a391a70b7a17bc258871e84c3318c63b84b50e5a1a2c66785a9261a263464c85bd04634e540698298810f0eec940876f14a6021c6a58c4f0e5a420448188a3121622c443b96670d6a0a2c345844f046259a42de81710bde06dc0da84b101a248242d984730dbe1b6c23b97c301360fc40718239169a20e479d82611171021e39684e10d1646843d0890b121221dc5498c771826318c1438665275e32f404386a484cf1cb48db826705d2352c5a88a5f21010ba66318c77096a2a54227872d09c21a2c5b28ccf0e0a27d460986b90e9a47ccaf881711216240c43b88b105d216cc23986df0166026c1f583ed05823e5c00a8059032203e44af83d484cf099c6318d4b189d099e39682671a962d44305c4f917fd099e84c89670e5a138434591b718ee2d94609828711662a4c5dc82670d4a1d743c08739197a0fd4332887510ee21a4445890b0c16144418687a284cf17d43ab93fd04ce52a443a8631049624d465e8d31162922ce39693cf261a32623f2c59d1912352c63247a78b52328a3a0c5bf13190a7614e86a48e7b2c5c9d88bbc8e632e9c1738bfe8e3f1ad448589031162466436f923105822a9a38dc4dd0fc91c661d7933c8e1b0efc6fc86f12ba638c478347059996333c65e8727089e0fd431e89251b7a16f4bc146fb98a2317c2ab8c528de302acae946e98b5a1ba2375c72d0e5635ca374c2dd07a9005e00b90d88dcf005c83840a7802e029a35dc0171b5d) (q (ReplayFast.packedGroup 6 0x3f840b5818914f63da411380e1274610dc87f437382a20dcc09340ab8e0a02ac108c1830fde3f82055c50f1f5a02ac0a8816b031229ec7b48227006a03844d08813042243cc3b990fe84230844ae9450f82a243ec06d9477101a203c75589d7068e3da404c95ad2af6559422f84a921e25634879434782a251dc40687f901b606247f0957111ba3dcc29295d121e50ace82f815121f63b5476890f70bda03a45f9880d101e204c3fc89d70fb60acc82081a51f5a56bc7b481891fc243b401b80fb2f8255c449888dd1a263c447b983030a2a1d64be7884307a20eb437483468567417c87b82b3020605445f9880d100a027c0b942b39f5a17b4156c1af07a100ae820810320be43ec2f190fd0b0200ac7b489a101363d8a015c5e302663b5c01581b50366541c15682b30c0100ae82f904121f6178c87e871901ea054428780c70056025caba921b21e5143e82f90410892143c38c85e32082417c09981b50bc643f435192f91de243cc413868d11991c6628a88fb1f4919ce22290fb0ce63da4243818920824dac879842f0a3e494c62985a50b3e4e0cb29971b0b324d546c84673a1f6057c76a8ed101c215140df9041101a203c40881a51d561fe44eb889d1f5a43b404c89232b5a55ec5ba80b50d8a092c232936b21e643fc217851f12a255443b889690e4e041408394a88a8b43ec0af80e1037e203c38690f10fb620343fc8035281a026c7f08545203e040cac095511d29151676b8e550216058c38c853f0a8a19ca38cc10b02be06fc4068eab102206b487781ab00163eb4aad90c71c5a43a4aef90fe8e1b10d427f956c8ce719cc09840afa1f643e405781891fc21c647d680db0e191c660d2819d21fa407c28e81548e1b43e487d80af03123f84280957109a3407c17ac19f07a102be87d90f902be3da407081bf101a203c75589d70e1a1cf487e85eb0e323eb404c957b2b5a5594254845f21e2134487980af05ea480239ec1a707a11cc628a851f0e3f4dac879471b86361dda38cc811113a067480f89ad0a3a43cc7d8845f118d1c3687c815f21f603840df880f13ae43dc2f884392b5e061c7d681a5033a39a2382c5150a4a24dc879470195161bfe6e2880c8ddf172c84d46e9a1fe08bc9b5877321e51a46afa86908d7f06347b446bd887210b421990f921e643c429a936a8d33036c34bc1ab1f591a4629985fc8d1b036c7d682b32a0d19e633c8d590b4a36ca33cc5a325291996116822f2239198e84590651f0119862ef816e8c1f159c3af92d30e0e3d2c3c4860f0dda1334267886e8c1f159c3c482470ebe4b4c3838f4b09e60e940b78a110be1182e34b8bd10f4115c626385b50be20f1cb0184c70b6a17c42b8856f13a913e61ea82df05c213e22fdc06d037d165694585948b9747540e8920b2dbd04d608183430269161604c80e120a247dc5a4880f10221b144eb884d2b5a02d41be844d04961a6c116883285230a445a4456986861f7caad454d9f520cec7c9452f82ba3b6a27cc9df0f1113d60b785ea869308fc1a444c9994a2eb41d48b06824f03ec2838126863f05bc2f442738d320c7c4178272892310d40c344218ea6536a205cc7d09c2326a1fdc68d2d190f0e27387ab24850e86b4f85ab09de26ac098936886db17d43aa8f6f11f10d862f9863d11a10d661b090c483db0bc40f64349a92626f219fd237035a4e0218fc699260d0ba635b87cc857f04243af937a853b095c814415582aa03ec46e8501286d0a362b2856913a9066639194cc81a31a9c42b406783460f3a01fc8bf09fa16740cc82990bbe16d42d58067051a159c068829d191216740cc82990ace15bc2b885b50b56177c033828d01a20a743968c631932329c01f83ad14a60afc4f383d0857f4684bdd8c76807f16740cc82990bbe17942da85ab00ce0a342b3856f0ae2034414e8c990eb2329c631844f2f2a1a2c2aa878d007e2a4c37f8cbd057e279c1748d2e857f2ee45b2868b0f1a2c547cb91a104964ec435f890b0d4a4c146759650807f16ac65385b518c6113c2ef80d116ca15c42b785670212294c848839d05a62c547cb896304961afc0a586a50eba24847ae803f031606ca14ec6b5053a314463c8a7d18f50a76396978d075e2d5cb338b54851b0a3460940d18ae2159c1dd80d11bf10a362b386b5051a305c6168a7d18550a363969081120646641468c2f1a96307a146d667063d019e2b8856f0ace332c6068c831942317464985c10432019c5af40d18ade1ea4068886e84cf1cb43958d70823b104408e4199833215c42b785e50ddd0666168816f85325e8c2db816f19a205bc0cc84c884331d4c3618718833305bc2d585b70b6a32946308c751822170c360852e82df0a34644828d18260a649ff833f0b6a099c146829918c61a5c15f844f18ee12442d585b7236e16745b286c504320be414e8b15049606640b78359075a32641e783d10b5a292214ec2dd14c61ba433c85ef291e16f414e416f8b3a16dc2da85ab0532099c14682bf067e2d9410c82f918ee1b146318697089e12448db824b03320d243528359193217440b7841b0bde27542d683d486b316fc2ab905d1fe63a1c8fe8e6c86930f0c35f8c9905820f542d68a6683332d9412581090d8a318c2ce81710316348c35e8a850be61a940cc8cbc843331dc3628c630d2e113c2708491236e) (ReplayFast.packedGroup 6 0x20a4435946f1b5a0a2ca838caa86bb3e1c87b80e9213600e4863804b00563b5c9d1815102be055c80f90f91fc2042c355895f1186598430a862b1b8d0d5687b80e9026a091484d80390116024c04789cd218e012c113802b1dae0d5487d93a302a2057c0ab901f21f23f8408586ab12be43c446186151d410d56113818d20820d540ab818f1fc10d56074803900961f3c3e2881b1d5655647d69421031e09747f0951f21d90cf68748077026a091484d80390116024c04789cd218e012c82f808321ee03a411393a3011601f4049802b02a2057c0ab901f21f23f842bd810b072e015a041d0e900ee04d482f8245213600e40458093011e2734863804b044e00ac10690f111862abca2c90bd08be122c36a97b721f64be436595071f5a036c19e95c111e20f5c28a83f90106217c87c87cf0a76054480f433da1fe43cc7c383d90c9657ac1fc428183124102106c02b12f904d687f802b087610dc87b897d21e101de874905f1ed20384122909b0072022c049808f139a431c02590ff044e0a0487c8077086e10c487890f307ba00ac122808f012615f43bf95aa80ef089c874808b0126023c4e690c70096091484d803920be3da407080772746417c038815102be055c80f90f91fc206b40cf83550352042c87e90411e6e015c7d6851521e63e1c10684a90fc2106203bd05f1ed20384122909b0072022c049808f139a431c0e5804b21fe089c0158ed721de01dc7d68135203e0674820828121f20d7419e81571fc21aac461820d0fba2074925954286bb10dc21890f10fd243ca19ec0e124e6431a140c15f087a4e8a09ac2270116024c04789cd048a426c86381cb0072417c7b490ef00ee3eb407090ff02a20d0c14090f92a921ffc09d813505eb147482081a521f90a060a88f6901c243fc0458093011e27348638245044e00ac1408fe10dfe06f2140d09b0072012c0158ed70d5643c421b87cf10361ddc0f4420d9ed21ddca8a407781c2431c02590ff01320a54aad87e7104a51e4106832f068618647c3901f00ee43e4107c15f2da902ae3af87852336239a015c0ab005643e40af905e805702ac015901f1dae417c0ae815721d23f84085820f0156417c0ae90e90056407c0ab8fe1021605340a58d4927ce4822107c53d02eb14cc31940ab8056407c05582f5208102ae82f80ab09a243e426085e321fa05d476d8fad21f616041ae85150b8e22bc403817682eb02ac87d84d121f213042f190fd0b0211240b8802b203e059c76b8ed51da205d40d480f121de083c1ae853d0ace14cca5d814502923f3c1e9836f139a18cc7c395e5218e3f8461c8db90502356c19e87270ef213eca0b435d8056407c26890f90982083c0d480f10892059c1ae814b004e574c1e989cd1f0e57e4352435d8056407c26890f90982059c8028a7a841f059c53d9005185105d605590fb09a243e426085e321fa16040b8905f0056407c7d681b7013e51dc254880d21e62014411853b1de230a40ba8619065e0d741aa8013218e358c10744c18156417c26890f921f600ac80f90f70bda03a45f98537101e204c42f88850a1e06ac7d68cab2aea4dac1eb90f108ce261421983f90982190487f450f8156417c87b8bf3101a3aac07485ed0056407ca09869689a3417c055802b203e15542f58699037e204442684d11fc2395419781a1035a06ac82090ef1f5a331414a90c706ae43a4af490fe89a3155405590fb0056407c280905f0bd61a648fd80fd1ce502ae055905e88db06fc231c80d06e720140b940ab8056407c055821183520f42055c02b203e01447d680db01564104108816324120be41b990f70bc217940db829902de28441978355044e5d2c8744373831e3da4015901f2412027c1b985df21fa24cc251815d01b21c6c8744373896200ac80f80510dda0a62108cfad0156410406d85b51fc21e940ab81bf101a3aaca09821121ee128c65590fd2b1a177cbe242118056407c02885e10bca43f40b797c50952052438f40ab89a200ae01580ab21ee179487c85e121fa147482f82110316063c7de40ab815600ac0c78f690156417c0748151005606fc406880f0ff2275c2319587016e43c422f958d21e611b487e882706e511b6015818b0bbe410483990f888c700ac04d837383164102055d05f01d200ac2ce81511daa3b447f080fb01563da40df91fb101a203c4098eab0ff2275c3ed885f110a51ac689893109be0cbc3ac82e72f9e1cd43ec882b11c222241598fad009e05bc2aa8509086611a476995872a22205c26080110d1e3eccb4442b3ab5a3134abd809908c611b490f80b481573f8407d905f01d200ac2ce8ed51da20dcc87c85df21fa0accb0696b9101a5604413954723f63aac290852721e60b9c39a84430fb222242848ed3044e0dc4874816d1c8602aa159c2b300550dce82f802b02aa0ace0c6904082ab15547f080fb01d256048fd85150a3e1c7cbe240ab9f723eb2015d0fb20be00ac15985e3015643e487885d126d619cc8798fe10a3e0552055c03b0056417c0a8804921f6178c87c84ff086a02ac7d680db2ae206fc4b493a31fc2203c408851f044e1c3444e90f31ed24acc02a844101ea06248f7904121d20ddcaa340ab8056178c87c905f034a41042a28f692c22541a015d05f02a2012487d90fd0bd617b4015850f1f5a02ac878803b06e6)))) (q (q (ReplayFast.packedGroup 6 0x43e40398f6901c2043c87b80ad2082069405790fd0a3a045c4638485092243c208bc07721f2032480f805d1f5a02b482081a521fa147482f80731ed20384015850f21e502b602e8fad021e43dc82f80731ed2038405689d700ee43e4064901f02a200ac08185a708be231c8798ab32aa1043e03980ad13ae01dc87c80c9203e417c015810f208239ac3988304821f01dc87c843920be01cc7b480e10192407c02e8fad0056069487e851d030d01ce039810f21ed01ce02e8fad00e6145403b90f90192407c28f90f326d643c4056885f0056231c244959108be43ec1eb84ff07ed043e01580730a2a01747d6807721f2032480f851d21fa541c14581af21de0694820905f02a2013c0748155037e063c406800f107a1eb41d94073a0be032480f8151021e1fe4406821100ba3eb4039810f1006228403b90f90192407c01588c7135a43ca039c10f1006228403b90f920be032480f8151005601cc820830521ee083487884351c3901ce087880311421ffc03b90f920be032480f8151009200ac057833d00e63872087c0c9203e045c82f40ad8192407c82f87fb015a043c08bc8dd1f4a0a047f0410f8ff6043c87780c9203e045c1a190c7015a203c03b90f920be054402e8fad00563b5c28f90f32a0e0aac15881c504232fcc87b41c58c02231a08bc07721f2417c064901f02a201747d6835d05ea04ea087c07721f2032480f805d1f5a417c0d181af20821e7c87e40ada0be3da4070880f0192130203bc0c9203e01747d6807700563b5c08790f714f605ac0b68fe121d2045c0218d1321de0cec86382af015a23740d790f30a4a43f2056c0f1118e385435080ac822f032480f8fe101f643a43fd87db1e2243b2087d05f0192407c0a880e9021e3f841aa80c9203e043c7f080fb20be03a402e8fad0422068c87781c521d205b408b90fd02a200ac29290f3037e110c37f4211822e43f4064901f021e3f8401b905f01d20544024802b208258344139581102243cc28a84430a3643a469a90fe822f032480f810f1fc2417c0748151009201747d68077005606940d786bd208243bcb5c960d0672551cac082f9102643a419783430a2a3c548e0816d218e43fc53484230ddd043e02e8fad021e0ab487e410f80ba3eb40878b6d2081043e0b5905f0192407c0a8802b021e3da488492a90a2a11a44ab90f0821f032480f805d1f5a417c03b80ed1c8629a422390f321e21494ab787c11f49036628c8186819301741088fac80bb417c02e904107a2067c80f8151034e43f406480db005603640c5818d1fc23da407d8099126643dc224810f02da1c02087d0ed20be036c84990e881b343b482f805d20820f440cf901f02a2069c87e80c901b600aca3b880d101e1fe43ed80d9068e062487b8fe1125626dc44890f321d21454221851a81b3417c02e904107a2069c87e819f203e054487d9477101e275c4068eab0192036c7b4819b01322c9cabd9565016e036487b84a921e2117c22490f30a723aea06cc02b031606244ab90fb1ed243c404c956481930174820905f01b643e4057815f019243f40d0901f01b214540c583551fc1036602e904120be02bc0c68f690132032487e81a721de068480f859121f2057c06d802b03163f8487680fb0ad22d24b5b90c705160c342ee909b246e1942064d05f21f2057c02e9041015e51dc4068eab019239bc35f40c9a0be43e40af94771022227440789d7101a3aac02e9041015e167406d802b1daa3b4487b818d1ed2026405b80b5124655ec34d824b0d8a12a446c90f3086a110470e85150a3a109480f817f067e2afa02ed05f00ba407c0a88171019206cc08780db005603641df81bd0bba20342bf88051339036602e901f20be054406d85151f550176087811720be3b5c085805d02be057487c90e906be05d46a4405d821e06b487e811702163b5c904810906b2063c7b483d328c60c5c6a4877700ba366c06c43d3822e0d640c78f6924120be408781ad21fa042c0b183ad20be3b5c76a8ed121d2582c76d8585101e12a419789d721e6052ca8a85410a8e1aec3bb4359822e482404f905f021e06b487e893321ee058c028817100ee00ac87d972f28ee203c76d89d7095243cc22080950b2a03d46718dcb1ed1043e08b810f02e2032476b90ef036e06c414a90c707a60d640858526822f3f8407e809f08c63f8482f80db1515043e82f896d021e407c0a88eab101a51da087c4d120be25b4755880d1dae1484246853f21d2043c08b90f902be51da08bc10b12be045c1af85fc8a7f3aac406960b20bd123629084d120be25b4755880d02e2036c06481b7091a0d640858ed70a4f043c716853f11b617f2290d05f12da3aac40680db0a41143e217818689f70cec1ae44d1a0be25b4755880d09f6417c06d896d0a1e1f9c2938eab101a20740158ed709a20be471e88ef21f21aac46145279d562034290905e8a1f417c4b68eab101a036c287852195163f82287d05f12da3aac40680db09a20c6c27dd60b21d1134682f92090983583480f448da1d205740de435d82a250521aacab311210cf6244848d21ee42ac8784077a90e01da09ac85105f20df2045c04d0076020e21593a280ef089c047808b012643a44e68245218e426c87f81cb20be01dc09a808321ee0cf4879835508be0d7424690f111860f641fc886710c2) (ReplayFast.packedGroup 6 0xd0e00f8b90867f007c786400f803e003a19ec01f09890c7600f9012862f007c2654305803e40d217ac01f2c7d075600f81d4857b007c3d442b5803e26a210dc01f04350ac600f8a48855f007c52142ad803e28f2147c01f145d0a2600f8a288503007c2614249803e289a106c01f144907e600f8a1e81bb007c5084095803e07e203fc01f140d01f600f84ea80f7007c4f94079803e279a02ac01f13c9014e00f839680a3007c4ef404f803e2752022c01f23dd00ce00f8032804b007c04a402190de007e00f8025055e1d44010807b050212c4029804f008a0eec15a82c1059a250435a8cf8808b007c1dd820d13c1007e00f802113dd007e4da89d10502011426389af003e274401285cd2362272200fc9d10502011426382af00f600942588055003e092427883ad00a2253c4a5895b0d825a1422684112931014602a824913a20a042638025055e1d4403d86c30f6e246448a887f249e014403c8a0b05a211d44cc4079855e01ec14084b1089a4bbc2558cfb05110146157807b13f633ec9778a22803f007c1d684f0803f27441408045098e0094157807b003e28c45099685122a493c9778cfb151d007e01282af0ea201ec3c7805500a6013c02887230f66007c156908b206e438c8bc8f45122e036cb0685550a4622b4406877911da1fe419d8105134d011603f828100f21354022896108be0abc4e8805500a201f406e85e3051e4d3401582b105c60974062906508f5037603f828100f213540228a2d12c20094361845f055e01ec03c8055009e014403e9241003e0a3c845903722f23d1448a802b02a2129c4cf82e3018a198a022c025055e1d4403d89d1050212c402a804f00a21ad4345926d123222c436f86db0472007c06e828f129e247402285e3211640dc8bc960d02a21dcc4094045855e01540228051269a0ac49d1840f1c310ac60a8815f20650a3e027801f055e01ec4e8828100aa014c028900b051e438c86b85e30a3e4372010c02113a10abe15789c080f70abc012807b0b82270203dc07b13910abe02a8051055e0f1c2a542af8ba22742156c05500a2462c5b491788557045c0c9407b8b7a33ea012c2ab13ee13f4bd1828100f201f403f84d5055a0094bd982e2804b0efc2da807b004a01f403f80c503360f3c6bf83a70c1a0c6c2038314855b0efc1e842ab850201e403f8aa109b2302c6da4289950e1044511402180f601e401085b72ed64bcc8ce8dd6850326d41558281009e007c02a935f1c8205440de880d1d561fe41568289076e0eec4c9833b04220f24015828f128d0ab61a182bd2ab50aae027801f00aa014462d902c8513451c24f91428503013c00f805500a6435c24f90da84573e7c9d14229aa8650c44b84211a222127c886420d80a6013ca6f41c58d121c920bbc4e70f2e1d7c4ca41758926353209cc1972c32066a08bc0f5018d023604691ca821f042450485fc81775154b958445018a51444bb895303fd020e14c85e88047042c0a595f502e9007e7da8f9d00a63ea40288f93004601f40a8801f01763e8c0fd8f9904ba020c7a8836712023e2c0cd810f022e08bc7e4411780aa3eec7db842b04ba01447c9815100f601fc00591970faa11a42818fbf1f8217946f2857c821f01547dd80531f52002c7e4822f0862465c22f810e8107007c05d8fa300fa008c0fd80531f52031413c802b0456039c08b80511f26054402a8fbb001600dc08780831f6d043e012807f080502ee00f80511f26054402a8fbb00a63ea403d807d007208a405d8fb7021e24047c58a83019209743f98dff110e3efa087c0531f52007c0288f931ea209bc54181168177014c7d48229007201447c9815100aa3eec005842b01763d441b3826f232e1f3c541846f13ae3e2c7e2951503163e5205dc0bb1f16007c48040bb80a63ea4114803900a23e4c0a880551f7601ec03c807d00fe2a0c064825d0fe60c74443845f02723efa00fc0551f76014c7d480511f2601ec03c807d00fe02ec7c5810f06ce039c720802b003e3e8c541825d1bfe05dc18e4139891204e200fc0551f7601447c9807b003e01f413c8d791bfe05de22f84891f6e04e642d8fc4821f0be40288f9301763e2c49887f3006e054402a8fbb00a63ea48588fc881770be40288f9302a2043c7d780551f76014c7d4802500fe0c6c7d1813902ee3d441378815077a207421587dd1f6e0a2405d41778272014c7d4810f1f5e0c6c7d18229007201447c9815100aa3eec012800b1b2a3efc4d88ab91f6d0556404817682730d9c07381890056043c7d783c91129043e02980511f26153409c8155038a043c7c541c582aa04e402980510a9a3ea41168f9302a607140c48f9d1f2a0c847d2415586de008c03e82f902aa3e8c0fd81c504f20f520e2cf9d0272014c028854d1f260d9c75f4155860e3ed209cc0511f2601547dd807b00fe145428f85251f823f1c6c1815500a23e4c02a8fbb0a3e3f0428a80530a9a3ea4116815300f601fc09c884f0af21dbc1c2415580a23e4c02a8fbb0a3e3f0428a876300a20dbc029876106d21c243c1413980aa3eec7df805300a2153448f8f931f5208b40a988871f39045e4808f8a821f500409c40c9861a24c2057c04b268102b646d819080ef119c40b4073a8e2504a02ec8030ff2228440685fb1c3900ae015905f00ba3eb4064901f00ee)) (q (ReplayFast.packedGroup 6 0xd0c63b8789299e59e41e485bd02e21752020c041002a32240438ccb19a22d9466785a10d7218f41288f892f7a2c5416081dd018a09fa050d3b1105e0ca2020c0151772332c207868916ca333c58a8f9727e9005604392f3177232240438ccb002a4eb46688689172a01042288c76802b33442d08ccb0d1227d44f8860316ba17cc9d68b15172a07949d88a4506222424481863107de2104352944d15260c4c0908c7702020284126801482031e4422882e881630c2c2864087991202c42078c6319a20504631808709c2167c058840f19a2056cb34817107ea1ccc3018511039a21d443b8869121604049fc41cd8b3e08020adc3f50e66180c45488a70f9222ec445890d27f21444080c30d0c15039608080fd0b1102c66318c8909c2021c227869307ea167c6598b1503ca193c7048c9f016222f42de855510f211cc66884b126b502760f2859f1c1225ec45e817110f2223c10040878c062f145eb8b5d010e202c91a88b5117a228c447966912fe056c04d80fd2d760dcc3f640838daa020a043cbc517ca085c2de8bd709c2180c5ae86930b3e0fd4227898b131e17cc3c8809d111a22a44bf850902b659a408f80fd0aaa10f40b896bb0fda1fcc3fb881f11420394239887510d24fe411a81cd0daa5a5c2b089450a2e0f6c0e787c303ce025c043808304ba0aaa0e6cbc517ca2fdc5eb809d121657c4b918bfa81cb2f5c5e2809d115259a4446897f0c062d740ad96bb0fee22843f988850fb60fd4270859f0a1210f44c5898f01ca1f3c3208645097e5efc83640e5978a12dc5e5409d97ae1a4c2cf83f5089e22ec43b93f908e64fdc11a80e50876078404e8659287607320f0cbd707ea1a4c43b93f7089e167c23980e5096222ec9fc82170c062d744c5898f0be616e436b86b109422fdc25f929903c222045fd89d702b6222444588a3121236943d0826f2a25056e270859f07ea25fc0ad8508842f1a4c5eb859f07ea113c4c5898f0be6232c4929279193e22a445387c9046a10f443b888b121a11cc9fb897f096203940ad87cf103607342dc86d70d622fdc0f0833117f5078634f86e4839b073432c81e6803f139cbb3801e82772d64068cb5303c20bb45b1810902762d541b4855704ca2d7c0688b4f0b4a57c410b8d1112122d6c352888b115a215c4c090d32c9e19a41f5811f06de1854141832729265e62068c2ed16c60784084826516be03442d084a681a31a2c1b4813b16aa155c391874b21020664484863d111603445ad426583c20bb45b1810906d21dbc132965f169d09961b4813b16aa155c13242ed83c204241b4813b16aa1d2cbdc9789266a2d7c5a98b5b095e2d3a132c5a52be2085c48482ed16b507860f085cd04c90ec62d086cc84cb2d5c2e98b5116ca09941d88b630b422d4a1d8d23d169e167c5a942658276364c5aa41e182762d540f0826516ae16fc5a84265855a16ac2f5802d2c9a4da20f0cb4303c22d8c5a982650b6a16ac5a7898316ad099609d8b5506d21dbc2f5963302d60994b2191ad16ae4c7c5a7426595b60ea489c41e182760da43b785b7081e5c8c2f5963d02723c741a083d4827704ec5b181e116ca1d945ac85cf19221ee20f0cb5916a204ec5b1932516ae2d4c1b4874709ae167c91e8b4e82772d645a9836904ca1d1c23d8b5f0d161c8c28a932516ae16843cd8909120622b4451919910ca0eb40f0832f07be0524b4d83b1168605c442c883d06f659a43fe880d169e04ec0c185b5201d09965a98b650b9e2d443b2836908f62d7c39193810d4a0994840859d0b4256ec5ab426586d21d2423d8b5f0c6e1adc34587231216242446288b1115a4284132898d09ce2d5a23dc47d16b25d8c5b2847b169e2d448d8969f16ad11ee1b48b592ec62d94a5c847a88fb0da45ac976316ca139c23dcb5316ae16842c18b5086d32d645b0847b16c200fc2498b5506d211f42488b570b9a5a7ca7296a326d213bcbc58130892312445b2966716a511f61b48b430e5e2d84248849316ca2d543a8803f16a215c45a782d116ae5eec27285a307525c5c23e8ada85a30b442e6969f03f205fcb5185eb09de00a426796e9156d0da65b084ab06d22d7a255cb6109222d945a8849316aa17143a8975f073a0f3c1d687b7123222c41ea82c11bda2d4c5a79667094f53945ab449396c200fc2b3976c892313f45ac448d8b422cb223dc25316c507860f0847b16ad07860f0876f091a2b7a0f0c47b16ae2d945a5874d075a2d64248863d16b607845aa96672f3a2d8a0f0cb5126da135c5b1859d2e5e0782248cb650e4e2d2c3a6899716aa17441ac85550eea2d4462088f4891b2d4c1d684e1246e25ac5b88b510d4a2d5420885bf0c6e5dd223dcb59075a4b6a231c4df0bea1d5438a442b84aa44121a9c3530415107e9ea8587089e314208cc5ff02320642207c6ad04a6101ebab8db487ef0e2c0f9820a87a717fc09843c7af1617c21e1c73925964d9449092d32ca24e141d1958d083d0ece37685f105c20b7c02843a7af0e35fc0e1816e86d30e741b4439782ce0ad21c2d53f274e1b7a087c5ff2e19007e00f810e8177007c05d4083803e020a1b4c01f09f10d7e00f8660863f007c18f4359803e13d21aac01f07850a7600f829c868f007c2d6428d803e0a3214cc01f0531021e00f808682df007c0b7403f803e00fa075c01f01d5) (q (ReplayFast.packedGroup 6 0x41ac0ce8fb501b6033c89b818b031a3c5c7f842918a2a14ec148912c84273c0401b803905523fc20f4d06b04263fc40ab808103d217bc29d912d22621454148c42d011641ac5f98817101a117c43595a92b0644a41eb967a842707a489880810bde14ec896842d009a14cc29e906b01d217b4780810b0c6648240c7814922061aec7b68023215200d483741e9810207a40a4835883d341ac15285e5226e033e29d912d0a2a0524067802382ce41ac780815d02ae440c0118ff0819f022c8358081227206fc406881310aa171c2c09047033a3ed406784312275022e0409139052207a404582e9042614ec2f2912d09523ed40ce8194842741ac17482a50522022c28a81e9010244cc1ac85eb05321db499c84cd294e44a4b96843512d1022e0f4906b05223fc40ab80812272022c0cf819d224a3ed406d84a3095244c4896936b08821094a3b9129101a3aac1a98eb90bca44dcaec800d0336556c07a90d1042634da1a9c3590bd60a6409e861d01b9022e0f4906b05223fc40409139208e03f417482a523f606542f2972d032216d49b5808b225a12a47da42e983d2020489c91310bde1274251912d1f6a045461481a927c907a61488ff120d6020489c81e905d2411c0c8819501fa0d4c89880e9093a128c8fd912d1f6a4dac076972d155a34da1a9cff1054a25f485e91fb08925cb2174c1e9010244e40cf8113033a05fc7da8a1b09460f1492f913117a6052a0f4c149027e41ac1488ff102ae00dc040913918fa060465782e90a7607a48968fb5093a44c4152835194f606fc11388130ee644ea174c75f1fe244ccb968501226e0ba48cd878085d344e48968549093a13a4a9a9130854b3c0407380e101b643b47b68fb50116541c240848b0c71091e07482468523042c040920902120a441508f3706b236d43af87808543020489c8149078a4f6c6da85ef2c8617ac14c8d29099e1334710975a852348240b1808122723c04148912d093a12a48988fb5035229ec1e7838b00450a4629d81152aea30a41f2867c848f057c21c88fe8453186c61c41e9810244e42548c29225907869b5972c8357117caed41a188861df4373835b06a102060f4906b010244b40f081a1035a411c892822903563ed412381571fe23cdc904838d0229091e662829521a20d5c6144229a0d607a40f081a1208e06b489282a12266057c0df880d1d5606ac7da809f198a2a34aad828b21da43441238357298e38b20f0c1ad079d02061149103010207847f8906b02ae0a840df8811159644ea114c0810342411c0f08ff120d6055c01b816703d20a840df880d10263aacaaf91312276556444390b104723ed411390d121da0d8c15283572bc507860d0904702ce07a4780810b035a3cdc0d59125065e3ed40f08e2d24121bcc86882f9063644a414a90a92276181411441e1813e41ac881815d1db62d24148849f052a43b489881e121a102060f4906b054244cc0af8081035a3cdc0d081ab224a0cbc82381bf1f6a2044662884d052a43441ab91032bd244ea040d133085e41ac02682a11fe20ba40d0904701fa06b48fd972d20d60a84899815f0342411c0df880d1d5644940d58fb52ab22a34898808121d90ba67f8803720d644cc0af83a727450b3e36a829883d341ac15081e8855342a435d92088543036c0d58fb483d314dc8998543225a10bc83585150ba2061a051c2a311aa474c328802d06a65932045c0a301da022c06a40d9885e03620e5c2990bd5022ea1081cb005603b40f491292276262411c8ddd080a44b4899906b01ce057c04541e9931211da0e5d42104ba028c0768d792152541c14582cf054a44ec23b8ddd21a244a489681cb03d250c4a37412981ce036c8768fb50c6a036c7da80a301ce43b4074913101ae3c04240848b05d1010e08f910302ba3c0417c93030252449402187f9101a58348fb80d701d2039c06d8f6d226243b47da8279014a0aa4150865a82530a2c0ae812921a20cec11694571022583406d81a31f6904a614594f50546097409441d183a253d4a4991ff04ba0a2c094c12900550e9e881823b22750dce9b5912c86d310bc21a912d07ba44a2198c0e91b290ca61cc97a706490c4e4eb88c886230c4463d85a51b750c462cf85a31af50c2eaf296991e6d0bb6520920885d318e406a42ab821a065a141c75d0ed215e2132c32f1d7d0936aa887c1049909466788574849b147c7e6421781b63832040c247088a03dc0404201889251020f0c23f0569073e1be81cd909a5cc2039c4a900e50406bc381c302010616490839d0785056e074849d2a810506028829900a9048631e81e50c1104062e983a70bd5028665e935519a1021e0438cb3002a01062b8965e802b010412980151996040466840158142010400a8253024205048b98df4828302845dc812107520b040f2860307aa5374854412182422ee4050801502820ea49d8890b260a46f4125813a828301041298cd0824301041298c890b423342050c041010e2cdcae18b41167a2ee400a8799191216845b28b15172a0282080c015010e2d9435c80c5191216843018b5d030a3224198890b116200540438b650d72031434480410c0618c4352875d02021b7c1608f031d0504060438c890662240c4518909018a16843448041177213843018b5d0f221b6401582db05ae22fc6098a051932) (ReplayFast.packedGroup 6 0x1f5c89683d706d2147c4a8955112d23afc20b8727020e04149d7400180a6411c835816b002200242f1913100ee44a4000844701e2001c81295810a2a15e40a881bf10260124780913b0876108c854808b0e6e340401780810261000622380f1000e4094ac085150af21dbc0a8804905061df489d8001074e4e9a040c44702d615e40848f010cd501de83580f1000e409403b85152b02411c029c18900a501de00480110bc644c42ef913708ce10cc83580f1000e40940a881bf1da6203c409885f110a02a4135912d07b20fe4320913a80a7002400885e32262177c89b906b01e23db40cb8007204a05440df880f13ae56bc0d28fb4802305ac003902520d60544008818b031e411c7b680e1221206fc28a880f12ae08044eb9129125e44c2008cc7d19be05ac0048007204a41ac0a880491e0244dc008913101d2014c383870f0a6215d44ab8429088644a4896913b0f0600ec1ec8467011642a411a93572dd9014e63e8cdf1e02014c88186230efa18ca029c011226205ac003902520d6054402480530aea255c2219129225a44ec01d823b0661014e8358011226203a489b8007204a1454ac0904703123db42358080802331f466f818102d60024003902520d6054478084490aea094428a85310022440c029964d021a411c152958080a70be408486bb043600ac4dd80e7189500463118632801341ac89c8011001231f40c08caf00a644dc4fc80770a2a05e4671845f01e20206003902502a206fcac08fb1208e06247b6407780a644dc0b58007204a05442ba89570852110c2249129225a44c424e807680a7001c81281510092062c823818f1eda00d40709109037e209c28a8811102644b402980a90fa5004600480110a2a44e400390250a4a44b4040906b02a203c40df88130092014c9d180a982d6001c81280491e02016c89d823b0846440c854808b8c46518a040c03b006a44a47b68937031e17b2029d13b086e10ec894893722610046003902520d6054407881bf1022213440789d7101a1fe4004816b1e02560475f946b208e03e4001800d0316062489b85ed1eda55942248fb12252117cb3d8131178658a417c80110de615e488183a70ede0e1a008c45f2b1a44b4b8991c72cf600c440880070aa61da41888011289e44ea008c32f044e081c11090d08013001c812906b1ff600241ac80f104c900260038ffb226641ac003902502a201747d2904703123db40708187087a44ea003c011000e3cdc085800905424822003c0231fe241ac004913302be001c04580531f6a51dc3f191fa80a741ac0038ff1004635f40ce9046804703c48354009800e004483580091e6e3ae47f880a9208d00260b38011001215e40048167000e00440408443089244c463e815b2c65002600380090ade31f2004c01120d63c04004835700a61dfc1c690d12276035c0d09209009608bc8968ff108623b82004c7610ede0cbc003906b220605740a190ed0012042439c92091fe203c409591fb260603f4789819f208d002683580812272086c7ae81d522623ed47b680991265001e008808b20d602ac8998167000e36d48e08aad0aea34dc2148447089244b489491312276013401d80e902523ae40a58023208e00b42958edb047208bc7da90ed1a2e4342003c0ab226641ac07880cf1852045422181672276290408992091fe200dc0ab81bf101e20444eb87db027a0f748948507086e44dc9d180af0bca001c004800b21a244c4ac3812506ae3db4981823d1c8504f60089574819f41ac07880ab2266059c008808b010244b4026813d226217b4216815b1e6e052c0118ff1005e06fc40b8037101a204c22f93a310d62214b3d84bf22520f64067841482b744b4216804d20d603c40b380110116056c2fb9129227600ec1ec8113274605740ab91031fe20d5c08588db21a20c2c2da818f28c6186c7b6861510ba11a46374113847608bc089415ba0d603c4094d06b148248247f88157037e04a4408413da0d603c4055913302ce00442f295ed227610c409e815700460bb47f8413d815644cc008906b037e204409e8f371d72065209ec167002257b4094d13b148248247f88037159602bc089d10306ae4342055c011011641ac04091390aaa057c05585ef06b217ac14c82a5099e13341a9813d037e10940128813225a089c21785192a8102ae835815f0aaa00440458081227206046da807f1fe25cb4280913726d644b42178519128a226444f886b110a106420983d72a6a04a4898407f9e6e4f6c90440119e0207a403f8011225a151c2a080ab02260604b969209195e042c08486330f09044e0f48c7c8157004489685410a8e0204835807f226607a428a808b1e02056c22f81e32262121c24281970336044c63e8cdf0c6602aa0f1c15f01d2157c0c084bc82b70044ac6912c802341ac03f913302be07a428a808b085e387444c889b10d6275c4b9841322520f5c008815b22621114201906b08be121c0f18f6c82b71454045807f226610bc835815f03d2020489c8e1d113221ac20c889f110a04a6074815b097e033e31d913a80ff033c03f40f181c204a47b640cf8292008a03fc1e918fa0604657856b011641ac1489131019e411c76d8fb501e206a410980e721da01fc1e74213852244c40b3808b20d6033c29d912d0a7a14cc10990471db60d447da40cf8116))))) (q (q (q (ReplayFast.packedGroup 6 0x155408f812b027a0a342f685bd0b9a042c0638171031233040a1414f829a32942cf8c86829b168c2d28c7a8287314c6288c6109be050c2d08c5482873144396850d1112228c20f8c54821706b490493e71ca9031e09e82df02d60ad42f685d30b9a16f414682e1009e111c0958a692ef20b5416e81b107920edc0cb80c70052009c10e81312bfe04247998db7064a0b9408586a51fde4154296867908ce18148c2410b98a631440858c6304da4e1c26f872d1fce33d209ec0371b6904aeb3097ac825305ac9c783b72cfa3a5a093c2990be104969d583aa822b04548014107820e133c2668020822700dc2ce83d50746044a08ac5012f21044e1d280dd0765042e6298cdb1a3230645b584751a1d041e2f880f102dd04162e881ca81fb179414c40f98eb64ada078c03725b101fe1ce803707a9019e27683e8806f302c01b405d81f60aea02ac7670cca4322029c7091ad100f68838cd0806f00f402a878905c222fc16f805500ba00dc03f8f6105aa014c1a4909d079e0eb46b6811f021216742aa8957263a1e0c03394910b7a077463e80f901e2373207ccc7d2e6638ec48b888b1126087c66b86a50c3e3232078cc6315464fe2067c70903b1007e3cb801e815f053c09340178e2e005a055c755186d02a643482fc81171e3c0e0408189c2199a03fc05300aa0b8416f805d006e00f46b682d50d4216bc0c5812f031e177459d804f00461164223878880ef15347d7406782fe0b843c48d010b36134c6e1403d84a6015416e82e105be017403b403785c20b7c45f805500ba014c16a82dd04a601fc1e7808b027200f484e80a914aa0654350808100ce067c0a68ea326d2069c4788abf006e121c63e90ad1b2e3fb42839126806f42b455f912f1fda41a488090cf225603a401b822d1b2902a617082dd02d659340408e26811701541e782e105be01fc45f805d00a61c2c12981091ada3cdc0b58957009e008c5348081263a340433594912bce065c033817f034e2afc67190851a1a3f0c7be81751d6d020635082df009e008c22396610dc900f610e91d1005200f4063407f80aa0b8416f805d00a6003a02ec0510f11015645f82df05c2017403f805102de015203fc39d05ba094c03bd0ad000101761d283c900a622fc38582df05aa0b7412980dd056a1b8c370833d0c7e19ec02e80771bf10176007818b00fe06c2029c70b05be0b7417082530c1e0afc3af834300a600841d28781205e017437186e1067a110433d91bf0a9e482403bc1911ea6066a02ec75f05c20b7c1a1805305aa22fc010841b23a20f2495b82dd057e2fb4307851504a61dbc5628e9b223e418c89090a52196448c0af80e9007208d402595b080a70b8416f83430f11010e6088b9d07522b9a011c2b50f110046062827f0b260c542228078800f532c9854001804600448998007204a00047f880fb029e00dc77f8efb0086014c28284f700ba44b421780770fe21ff444e95e10f6a20842b082e71366250c1bb823525cd01de0008ff1000e40940a78811037e41aa02ec04300020044029972d22663fc428091372b1a1214898906b0b6a091a029c007204a0004a198ff0808741ac0218007204a0004ab88ff0808700448998007204a147c896851500020782008c007204a00047f880fb029e3bfc77d906b01e200448fd81bf101a203c3fc87db11ba344c49884df0e6a0b9c1b894cb107e0c3c11a913a8023004483580f1000e40940008ff101f6053c02180532262178c2f29139226e06fcaec880d22521fe446e85150a4a24dc8964053887644ea021d06b01e2001c81280011fe2053c01b9562802300448988007204a00047f88043012610a4223844300ba237468985150ae6014c008906b065e44ec003902500023fc40a78037009201dc86885cb215208d47584077806e01241178ede80bb44c40008ff10ff220340298a8b20d5014e074906a808700448988007204a00047f8814f20d603a4029904717e620343fc88dd0a2a010a029d06b00023fc4008913101d2001c81280fb029e014c28a8d4f026d014e8358011226203a400390250a36551c003902520d600047f8913101d2440c19c9125065e0cec86896b905f207449814011800211240088053217a0642029c01100020652008c0530a2a00047f88007204a41aca19805d00223db40c68487226e141c894405d80a61454003902500023fc407d814f026e1fe4406906b08922abc6b08f6c80a741ac07884490087146c8818007204a00047f880fb2d6e58349818043101a1fe4689832f0676524c8684011800e40940008d8f1fe10026013813080030024003902520d60544024800122660044823805301e25604aa381bf0a2a147c197880f1022204c896835f13ae217c44e91370be24dac2209129086a13fc88789492a6e0ddc7b68227220603d40224053a0d60004008904700a644dc0c78f6d013603840039025020605442364053800e4094899815118fa13fc894805300ba3e92029d133000e409428a851f06e50046004906b0022062c89b8c7d19be06244fc8f6d01c2001c8128151037e05fc0d2880f19c606ac7da4011831641ac078800122660024003902502a23bfc77d91370be206947da81bf101a203c408886b1d561fe44eb889d03123db4ad68e49013255ec22f846f08e2119436280b52252092c222958d0806) (ReplayFast.packedGroup 6 0x314a0b9cc630d1631542d0836482471cb435b868b0f1a1d442e292410246536c48b89150d4a1f1c3ae8185210231642ce85f311da0d2c5d28a9f23560bec181830107262bfc7f590a307aa482419682790271048e20885c522a23f9c996839d07262a7a07ac5c3062903969d482ae81c7179c57140cd962a2c3c345809b960e2c0ca5e8b0080eb03d42248020803f285464c8c89003e15541d3401f99321dbc14f809b194e0ecc03a8c63027657c42d2890b1212344445686a50ed21b3c63b850b0b7a4dd4a26841d1826007c51c808c81370a7c39185a109c2420448489031116228c286811f0136318c63b967902e232cc2da8194813731dc14f91f302e21c8c2d090811206228c27089091116143422780e50a120fc408f890b116221dc34586d513ea0fec25a8ded1966192423c80b30136064c0b980fd100a033483f407599320a7c34583b318c657c444185a5121632f443b88b118ee0a1c226865708f22c5483a8c63053e57c448588b107f619246f686571212222c48185a50d161c8c3c689f113ea01d437b86f50a121434bb883f10246093c0714075853e1a2c63195f1121622c41108909115a21fc43b85a51a221ae44f889f50332191c324837b18ee0a1c03a844d0cae37b449a847910e20fb40718417013212b21d9d4b919650e9e36a8104867f0cfc16e89ea873705ac15a4115822a31f21ccc5d90bae003a1c6c5cd0491053e3c693be802b00540a7410b802a042a021c01500850e2e00a84c886f300545b1403d802a00f21b9c015215908de00a823686d300545c0435b802a2e521abc01519c50d4e00a907886a300548db4339802a1c4a198c01518210c5600a8c7486230054666430b802a375217ec015192d0bd600a8bb685db00544f642e9802a27a2168c01519490b1600a8dd0857f005465842a9802a34fa152c01517150a8600a8d9c853f00546684299802a3322148c0150b750a0e00a8c6084ff0054589427d802a32ea136c0151af509ae00a8d5484cb005464340e381c64ac2129c79707a505563e98154811b2ed44cd826b1766094c5dc826503860232135c25317721b248cf8bae84cb094c5dc87651aee2f3a130c5a11a21094e5d48015176a08dc5db82531756599c5d68baf002a2edca728ba51e162e9a129c015176a2edc3a38cdf264a2eb49b68ba6815302a41298afc81530944577826515ee09845759241122e245444987c715da00540548af302262be41288aef15f657c42ab8ae90c3e57cc57a426595e609940808afc84cb00541288aef15f609848a889150f8e2bcc57696672be22bc4a728ae884c3094457785c515d5094600a8afb01522bcc9928af10b422bb2054c01515f6094c57e80a915ee1a2c579825115de4c94578891115d5094600a8afb04a62bf40548af715d6490448a87c704a24202054caeb15e602a4578825315fa098457c860f006e2bbc3a884e5154e5c5a130c25315fa160c57640a995e64c942e6944906b216ac15696a302fe0b4401481170152064a129caf304a65e8c57b425382022bca128c72d15d906e60b381b8848f137c63e423d82ce19720fec24b260a197c13a418783ca4c14229944d027504863c79199273a1f6200ac01504f9031e27084e5179902a60b595ec813b4464888846b1ed5007688d90430b02446200ad723247a16dc207801504a65dac2f885ed0272174479189eb048e07f200ac40f002a4bcc00e979d2e360274b918c5c813b16dc00e809d2ed608f4bce9723030e320c5d9829f196d0276b918b0e803b12c4bb5823d2f3a299404e80c7003a2c2c0548b02818f12c45d480a917610076bce976b096229d439086b5013a1d1c53285b7047a1e440908c7f09c2007460482e7247a061c0008c59089e167c7a090bf04c652a200ec5b7076e48f4063801d032e234ca7581fc81531d1c27087910c7a5d0c47188e110d222b4054924f12265d245d34115822a400c8009160848f05ac1e340c7ae5e0f4406383ce847b0054bb59333175a4cccbce85b7081e2c1c64e809d18f65c8c3998695047a3282068c637058e034211ec7470d6a18f48108cb510d222ec2de88e306f104763aa811c8473177c14c423587120bbc3b583b52d2508be13c8340845705f47f242218d720b1210fc3f704373f8c35780c5050210ac17a421388725782103c963051d07a6b5681e683a709e4121954f0682117430386e3090e074a0f1c0fd218507862458481018a18e417141d98eba18b20e8c6911e6d055e0ab97c6838304b40c841a196a60ebc600401583a21b540e081a104a6471c65e80151b6a4ccc65341d18342332c129869f080d0706bb5827c835705fc18241a1af3e09f20c3d2bb29ba0f5204ec73b238e103c9798253194632145888c5f197232bc2db809d2b79005e00b82608303159c1ac41758ace04120adc16f0be1050e1cd8399004904f631e8496820f041c3c441298daa2f4a085cbc7183a347468f8b791a41031e9798a2b014705a4b3e405585be00dc0b5804f056a111c063818b031e370c0858573248604f42dd97b900aa04a461e405582d6013c22382e105ba031c0c7810b05be0ad46e1818b006e15cc921813d0b764cdcbdc92bb158e482420d85151c9e10a453483cf01463b2402a822b0fd504f635084948217031c0c5828d0bbe2cea063d77902d6013c22382df056a)) (q (ReplayFast.packedGroup 6 0x41df8037003a060c8308f6b01c23bac77383ad101a203c75589d70156097413787cb159e428c121802306c644447d782b32b5a39bc626891908be027488d93e90472340a055d513016a410c04c81a31f5d007601b83c920c20edc1dd8001019e428c01c80ab044e08fc16b80530f12340488e90c90652012c1b985672d3e0e2c0648feb0312063c79b801d1f3e178c9d391108193060c40787db061a47f40649043033e408a055c3bb006e03cc1a080ab00a300dc1db83c9028201441ac8023034e5a0cbc540ab891e00dc1dd834104ba0f2406790a301e641841db8183018a203c26d881b222202ac17c8349280e4322067c243045d02ae01b800106e60314423402f869e033a00cc12300320c4c6464019824648dc00c908f0eb64f0c2de95b3058a373c3458d3b1b52263463e4019854a0c4c8478123005e0c2c15481c3082200648bd80f90c622e6a00cc313211e048c18581c30eb61eec33486d1246e55142138425006209d43c49647173618c400c402f86261d6c91b81230f2a02ac2ce802f024602ac08a8c7d0b42099c208917a84cf4f0c09185d91a590456055859d0f1a0c4c3ad87bb0cee4f0c2de908f246e048c3ca8335082200bc08a855503860a54029910d0f0634044ca8c7d2382099c08485a10b4a118c6ba8be11b5633fc17f94530b3206247fe4295838619dc3348c7d0b3a16948e0851b19fe35d4ada41158b3a1d6c3c0902f0f1203e48b8810918fa16842808ffd014616646ec8daa805f109c77894fd241e00bc3c48633022902ae15283130eb61b448479237024602ac8a79191066a10448bb9545084e3bc47e280310f120a54b2390e08157048c055832d18f902ae091908f069a2864189875b278616f419a84110156070c31880f90f0233f4390887b09c502ae091908f06260cd49e18365048e02aa1b2c1230aaa04742ec8daa869b0c4c847812318fa137c1968335069a02ac2aa811d0b5e36aa055c755278616f43ad908f024603e43c08dc90e1204249c5894d01562f841738c3e869b048c847831318fa0cb419a872d09be4f0c2de81c30d1618c407c94cf0b5e369a19acd3d038618c407c8d38865b1cb4152875b2786423c0918795065a34f4840890b118a20b49f28c22865b1cb43c688f9089623043e3938b06da42041728dab1b9216344ca42a586261d6c368923702460cb40e182a5170e2dbc345833511f223043e3834d165a31f21a6c75b02461b449e185d906d10cd631880f917090cb63ad86d1211e048c5c443138bb64f0a14ec29d1f4101a67b5806922150c0e241966e860341848418df121190bee43e8c8c85df1dac31341bf82be06fc4948812852f170c65f416fa67205bc51542878e8e16841d884d7163d0986583826116090a0e148813884eb0ff496442739946333c2e18c7284c31cb4a728b011e162bfa128c19109120652127c13b0d4a093c58a8ccb18260d34667424f8d4a093c09d8c4704a206841d789b9181a09846024251ae82246441a829b052e092c1048250849f04ec13f8299062200f44188330849308b4ba5422583722c42110c2ef0f3907f601b8739263a4adc37684470f06133c01041818ace13cc0c041df84ba1b548308faf1ed6060c7cf8367013209bc40790512146275c12180b705c612d407b911083730ea418841858f1e092c35c82c30d1e46ac397890f12164ddc1399305106a22c437a874f03be09d414d85e70dbe07f4ad683130c9905ce1df8123af6625ac2e987bd24be35fc91b8123039605cc2aa85e51de22d7c35281850372309a0c2c6a5041231c43c58225030906e62ce870f1afe30d408e969f1941061687190d7093a436a0b9c1cb0bda05cc0dc8df882e71bc4ae981b5004e57d2091c96b0386174c0e540598bfa01649b986148203018c5fe810118ba03c4091964318ad048e62a812318c605cc2e18c4e82e7315462884e1050616840808c5d00c62ff40918c63234e03c462f410198a20a0c0918c630202314cb338c5518ae1cb40318bfd189e490448a87c7210216742e682492d3e05fc38781730b2e18a435241738e1e1c1c629812318c6490448b88930b8a187c2aa87810df5040614181730b4204020b9cc4f05061cb40918c632102240c4519749020331549928c5680ff00dcabc406398ae3144627810100fe1a940918c6324fa246446289170ea60a0c9b68c55264a314c20880630ab504060918c630b86171462a932518a501fe0808c5d27fe01fa080c12318c60a0c627875318a24db462a8c57264a314c26f8101030901fe0918c63189e1d4c141807f18ba088462f8c5126da315c62a932502e6314a110cc4f05061dbc0918c630ea631449b68c57030b590c62a407f98ae1b1c19782830f1a088462f818500fe183c3298c5117a231645d28a9f18a62bfc26f85f329960ea4bb742218246318c141813b075e313c3a9822118a64c9462a936d18a108860918c631e4a245c62785c504423154b4f8c510e1e0cd2110c12318c60a0c1d88c508247315c091927f18a9048e09185d318ad048e09197a50506317c3918c5d0d16313c1108c53038613942df94cf18ae16748e54221af0e315a091c12329de3172091cc570506048c62a810109c231420b9c4df0201048e3ad8d84820331440808c6302e6159c09141738202318c36a817303961724091cc4f0246) (q (ReplayFast.packedGroup 6 0xd2c00b820d077e0b040c78fcb0aaa015c02a95e5049d018e27d83831001014e128819508ba03f45678e588037206c4eb830704de477c05a4013876e0eec00d9095003a1d9c0ae800500020f2400990190676010c17c832300de0df40c481a3109a0d9c9564013800a004c567801d02ba00040cf81a9035a40f40508fa31676430404f8edb126612a485b8977216a14ec1ac4013803a000417082df00a6067c0d481ad0025014e00d9095000a007400083bf0792406419d804305f20c8c03781a3034e014a00dc2a307920d24102801b000a00041df83ad05820d6c021875302761b0cba0824b241901460dc8bb48037001400e83bf0792014484a83b7077602a419d901902ba000458a813b0412067c0d481ad0d4a028481e801b167643049048edb0ed2170c1aa8b0680a30edc1e4823f054626f4102801d02ba001400083bf075a02a410e802d00a23f7403182b915c5018e01b87cb02610146184812515b22b9407d80ff0f621d4c164401b80023e8c18383ab10a6207400d9407039258847d440238002415c18383ab10a6207400d94070392588482d401b860e08cc0f3401382ba3e8c81e80a12182027c76d8163126612a401290b7088242d2002c2cd05ae097400e80010792006c002901120ae054c183823300460df4424884b0ff2206c0f38013134d008e1978fa7137a025a002c0050346097400e800102ba008c028832f03120d9c0e3880f1022275c4268063060e08cc1be40639f46367c7b24051804600740ae801b000a068c00582db059a0b5c12e8001077e0f240d3805300720c1c1198051137a02ac03b812f01b6241c0124051803a0004028806880a7057480c8fa32182036cb06880d00a6425419d8ebf2b7e17146094053821a26f4b26878903163f2a011c01b000a068c12e801d00020f24191802300a240647d190971fb9008e0ae8023060e08cc1be884910961fe440d81e700261fd44d38fd0804740647d18fdd01b6055a00dc19f000b0b6c16682d704ba0f2401182f92d4225941929491137a0c8c38e812f004a006c0a581a9035a001481d905720b63e74845940710323aac06f907f072e11042a44005859a008c4b2801b0352002c1e496a1064604bc0a58515035a0c9416b82db004a014c214801d137a1d9c0ae8063274600ec01c8005216640f47d190c100e610fc85a406386ce39040c783971f95006e1668023003a0f2416b89bd0ece0be412e801b2022415c7d381530155006e16b82db00460f24191812f004a10a4166801d137a1d9c17c825d02ba01bc01c80ab0036012c19d83bd2e7a3d6406d950700ed006e00e825d00460be41e482d7059a26f43b3815d00de02ac16d8323025e0094214901d00363d9c13b83232432063c18290e1002a018a055c37d1092212c3fc881b03ce501c00989a7203901be0ae8767203240f484a833b064213ea011c2dd05b60b3416b825d003a00041e483b7004601bc04b815d00a2406481e804902060cec84a81d72c42088c018802d0c3202ac18483711fba04c4b269219012242e420190b3007610d412693a5216a47c485b40ab876e0074046876f215e05740e6838680a300740ae83b705ba0b6c16b825d00020f241838233011a1dbc02883871096213440d881103ce501c8fb81bd0392036c074962121b63d9c03b8ec5091e078426d40978002404482b8fa702a60c1c1199621011a07243b781e880df0edc00e83c903524824037903b20ae3f646c589050392555c82d406f800205740508307046602343b7838710961f6c40d809703ce0724b104023803a000401181a9241201bc03480a1a07a3e8c8438fdc80470edc00082cd003a02840349019207a008c77795071ec901a618380688143404481d905702a6040c18382332afa02763b7808c812f079ca0380131e223f7a037cfd9207601bc82b4069846605740e74023a0ae40647d19727207900761e4906100463dac00e81a3034e067c7d7911b1f3e408c06d81bd101a203c3fc87db00d2443404b889103123faa04bc515031206347f59119015e025a034c0db037a20343fc84a90a4a4144006946a803b0edc1e49061208601a481181a9035a3ebc88d80db003a02747269412813b12a4614910c803b0f248218069204606a47d7809f20c2036c0d6911b003a0edc0118f6b222a0d640af8cdf01b224cc6be910d22223fac175844102c6013a034c3c9208641840a8810300d206bc7d780db013e11b204bd36b221501a61e4813300464fac7b540238792418407080b300020eec0118183222220344078eab13ae02ac13790a30486025c034825d00020f2436a8db103bd01a61e49061004644440c1880d1d56025c40789d70ff20eec03480ef05c23ebc737957b014232b488d82110a6a041204bc1a9035a3ebc737911a80d3418407080b3204601a4006810301f602dc8218feb03160272034d02320c23e7c88880e1016604dc28a80a11f5e068c0d780d52086446c04b92a9104e01a422f958d2219028688880b3013255ec034936b0421008e1e483b70776000483080e10306203c4eb80ab04de428ca4990c90096090c138825d101a3aac40880351dda3b9c1df83ad01ee0b8c88e86650dc61b84107863f222a3ebc1cd8397189a55ecad68feb0406408c22f844d02ae03ecb5b8603068a2b048d283a9014100761e490610776) (ReplayFast.packedGroup 6 0x344d383b70676524c81f401b800a002c13c825d003a437c8088f5901c206f440789d7016a545404c900903463e4a005c01d0036008c80e822d009640440058f5901c200d486f8005048600040de973d101e204421489d70fb60edc0128f9301324144ad684b308be40c481c8d5f086e40b4a16902a804b068c1b181af201225d47e8816b06b204bc1b940238776008c002401b8776001400d8023876e524a00dc01d003608b411d90e48037006c1dd800b003a437c00282430002008c17180d701ee0094b068811109a014a012c04921be0cbc19d94931ece436c01a93a721c9008e00d80490776002c00e90df000a090c00082e100460cbc19d94931ece00d4070960d2e7a203c21487db004a26dc7ef816b21ba10f487240238036002c00e90df00462f8c252804f0001008e00e80010346008c029c37d009f0be401cc3b70085008e424884d0ff220441ae91f71eb5006e1dd800b003a437c00280010792004c01181a32076040c00d83b7134e010c09a88008047007400d8f5f006a2f8c0118049003a000402e8fd9211a41fc7af8f9d01322f8c01a8005003a0f2421d8d35240a1f443ee883b05f256b4ac380552bee117c83d8acf2175008e02480050486007400083c901ee0b8c846823b00ba3f6402a9083107610f4902400b8776008c002801d00020f240679507009e00e4197949300ee002c8ed81d28017036c197803700160cec86d960d101e20443ed89b71fbe01540ad90dd139632bc1bb82128017002c86f901d045a40c4b0486030daa071c7528811205621b481c843b0c9648048064039800a033ca83804f006e008c00e800100a63e4c72f80db03a65824328901d045a5d2c17c83090d0a3f4402a803880a700140678023003a013c02980a50312017c0e9811b0e063cca02fd0df2c121944720804902ae583475f8f8b1fbe3ffc40688130a2a08b4ad295bf1ff2483c61d4053819e017c0e98e412a8e014c0ab80551fa5014e72095472092033c36a805305f24134342845f037d017e71497271ced014e72096092a8e1944124903e809f00dc1e48d091b6e01540148d7900734ce46da4023803a437c00283c92022004c1dd80390046062481d8103003a0f2400d883b2af9008e00e8023000100e6002801d0002033ca83805500473f6407d82bb003708ec8464013865e35747d34005803a00041e4800500263a4c82b83070466013c036807100363d7c0118fd9076e00e4029901101f61fd47d3823f054608740eb822300e60d0401486c720fe0c0c219907a8073004c1e4801d009e01b402f800120ae0c1c01c830080a7007400983c900460014027806d00e2006c7af84291d26059c0cf807b00a641fc21d908c80470edc00983c9003a0014027806d00e2006c7af80f308523a4c01180631f4e08fc151821d03ae088c0398e9d068200a4363907f02d60c0c5cb4063800a000402180130792082c19282f12c42008c7d380628047004c1e4801d009e01b402f800120ae0c1c01c8f37211a0c04218853b20f9006e82b823300020c1c137801b10960df41978022809f0074000801320ae0c1c1e4804f04160c94178962120b601a47d3819f035240ec0378f5f17c609bcb6b881480df013c1e4949100260c8c105832505e258840348fa7035a0d2c8468f3720b601bc16f80970a7641f4a798d88812f20ec0e58cae80df013c1e49491000a004c191820b064a0bc4b1080691f4e0eec0d4834b1e6e0d0402a8a4f107632ba034c04f00c7004c00083c904160014192832320ae02a41378f5f031240ec0c79089060a04bc178962120b6524400e8233060e42341a5806306fa0dfc86f883b035206b400b80550a760eec845834120fa53cc2c0822880c72124425882310361d0c607404f876e007400983c90046013c00e80010026415c18382f4809f004c82b800104c600741838005077e0eb4160804f07760d6c021813b0f62246441a829b01962e9a027c0010026415c1378f5f003a0c1c1198039000a25bc027908900c60e2c9b4817f02f23cdc81d90df02a9018e000801320ae007418385a11751013e0c6818f207602e47ec4013803a00040098307009e018c1db823302ba06f4408884d013a0e1a027c063076e004c00e83c9064a0c8c178962100d2025c214812f009d01a61db83c9064a0bc4b10871729220424031801d002608cc000830702ba00140378069159e06f4406880f10223aac40d801b109a0df41c38097014202bcaa180ab0c86067c0d6865d1f06413c8c98fc9013e24cc10b918522f625dc0f1853b2ed902be7b3834121ca10ec21b90db21aa121caaa40a183520284055c33b2a86190c81c40a1aa0e3d9a04bc15d037a204c119803927460dac025800b03524072037c3c92e3101a6153800b00c600740098233007205741e48323274610a4097807a80c701a415381a301ae0edc0d481af00c608740148ab680c701a40d481a301c200740098001060e01bc7c18f591ece3d6c19d806280df1024034c0db076e00740008013060e00141e48be31c8238a41dd8fc900e63ea40348f9300ee2a241c18f8b100206241ae8f9480d3001471483bb00e6067c037806880e7553c11f81d70c0e0d02037c16300a501a60d68fc7033e3e5400283bb2a9e38a4000806900a6063c0888fc50b020e2a034c00507925a8419294910646)))) (q (q (ReplayFast.packedGroup 6 0x31f428d8053088e019408a402d873a0e4c3bf877d0386000c0168113059a2b148a7835700a601949b4411d8ade008208dc5730a361df41dc80c50696044a08ace1701f9044e1b98000820f459c7c08469230503960a89700812b5154b958445018a16bc3cb817f00524e44383870f07c204a404a80e481970a7c00cc019020d01ee03d80ca82230034169400b801617aa086c1911bce0652085d1990f6204ea016c56f0efe1df40ea813880531734009401daaea51fa009d32500260ab4014801d2d46574cbb4401d802605fcb3f40138f2e004c0fc85ab02fe5a7c383871d0e1e17b42f58167089208f4af683c10512085430b401380261e5c2d5969f0bd21c1c387801d0479004e2d5838d0bd600a401681672ba65a7c00995ed1a923402083c1731b69041639186ea81f3412407c802a820707bc15740ff82fe0a42025c04b0092407207ecf8d00d903e6566806c81ef04bc1404037806e0bdc15740f3800600ac078c3bb027603c41db83ad058602a4a7089150f8e09fc581868b165a57c458485a102020984b888b0681e30efc1dd80031f2e00aa074c379058609fa072c3d30325038637e82e50df21b7206fc625115502ee1498c4c80371b5405d400d801a006a066c6d5019903760fe801a80bb017400d405f80be006a06dc1130035036636a812681af041c00d40d58daa042a067c0f10035032e329801a8083010400d40c99fae006a063c571003502e6307801a80a3014400d40b7868e006a05ad077003501fe03f801a815f0cf400d40ad8daa2b0a055c6d50f95029636a8ace810b021400d40a18ef6006a04fc2d90035027606e801a81334c7400d4097a5f2006a040c70b003501ee365801a80f31a8c00d40778d3a006a039c6d50da501c6267801a80df133400d406d8dda006a035cd5122dd01a62e6839880cf05a412940638b6a087a017c711005d017e00692d680bb003497c40598ba2060202ac45b00cd014e3cb835680a30034376404f8d120d8201cc0591d6500de35381f101c900d63c691ab2996240a012c72f0841006e00d8c8280470f5400183ce803732b400d82990b4a168465094e518b900761db83a125b60e240dd401b995a006c663829910c600743a385f8803b05cc665401b82e60a6401f801d0036332a00ec0172df20e342e6817f07760edc014802d2d46072cae996e90365006e00b8175117e32846498c0d0b821d4427082990e5a4e840b0865520b2572409d83af0432233c3db817101025a0c5e04019877e0062009c5cd0025005e169800314a500360068037008236d2006c037001a36d2009c17f036d003616f800d002e008a006c01302b6006c1af8003079e05b414682dd05aa5ed40068df880370a3400183cf05ba00dc515801d2c79004e00183cf00360b7401b82df11a64f9c06e8025006a0ac400980390b3a28acb1e85f1003b007402a401380060b7c46980dd0562006c01293e7079e0b7417085bd0bde004c534800d00021e2c9f0838a807300e40278051176a031c8d3405180020ea400282870c41013e1c585b32312328a01cc2fd05a209941888039062a155cb04811d0d4900e617e810105a20994188936704f900d616a813a801b50840ce800d07121752011c02301b9006e01b801b1b69007616e94210039006e00d82df051a008c06e82b0803700dc6da800105ba0b541708003079e00d419f8a2b099a17c402a8447003500d600183cf02460b7416a82e1006a508406a817d03220d6c9f38f3706be5ed201ac00302460b7401a816506b64f9c1af8df8806b000c09182dd05aa5ed41af838906b5009600182d525b5008e00183cf05ba234c0b4816e803b06940cb401b82565084b9a8196802f000c07583ce80270b5400197b4801717b43388138800b01445884003876e005c084800b0006067c0028279001a04fc03c8145048606440cb831900260e5c29e84470aca07441f98792802f000c002800b04f2067cba9400d9e6e0642005c003000a0f2400681670036005c005814a8037006c0018005048600341cb81ad03520074000853b0f16008c01c8ba706ea0892011c01d0006067c0d481ad000a090c00683970a761e2c01285330a7a0eec35d8191019e0ac401140259c523a4c2978e76804736d400dc3c90006067c006800504860eec01b8341032202b479b853d0f05003600181ad06b2000400683730027000c0d6835907920c9c79b93b71b69003600181ad06b20f24b6e8db4801700b4afb4003803600140058279059a097400e90df048600041e4801317c6000c7af8f9d006a026405a87dd0fe226dc7ec908d009208ec69a90f520fe0e6c8414003809209e412e80012c1a203440788110ff2275c3ed884d136e008c012800d1eae04340278ebf134e000c029823b1f05014e9d18ecf06fa156417c964d1ef5013e197833b29263d9a006c80f13ae20343fc80b5001a02644d3832f292601da012cf5b1b3e3e52011c5632a8e544c0124013803600140058279059a00740d18023002603847ad83b729263d9c47d84fa802700140058279004639ec03581a30036007486f824300020f24009903b20fe01740818fd92afa0e6c41d40238346006c002800b04f20b3412e801d0792008c0098f5f2076040ca8992a1134d008e0118f5b0ac6551c012c5511ecd008eb06880f13ae20343fc80b52a2a) (ReplayFast.packedGroup 6 0xce007859d06ae37cc09780110636008a007c0290b3a016c0bc817f001e04b409789570aea00040cb844303da02f402a803280b716749b440198032035200fc019003d014e00c827280a30064043404d80323e5a01ec0190079003e00c800e80970064549404980320d6a023c019162900ee00c8c988073006463b40358032304a018c019194d00be00c8bb880570064572402780322c8a00ec0191661006e00c8b2a8027006465e400780323222002c019000e001415f8cb318fa4d8c6354007993636d400e801b000e001415f872b0026301c2f99391012a5c4426e8b09006a3232003c01b0026301c00e82e705f2001415f872b0f1a17cc0508373161207949c8971118fa13740038c8c8037006400d800d020200740098c0719660afc002817f18fa193c584807900f6017409d8c6b0d4a02d423a8c8c8037040400282bf003631f200ec005057e2ebc0888c7d004e2ebc017800502220e7404a84570b5e180c01591e91a12090c6db812f006205fc92193912e3a01a415a801d191a13743878c6b0b7a1554b2e96610c5e3a7c352402f975e044404a80f307a100ae1ce81aa802700143018013175e25946da8221005647a2009cdb5000a0afc0678013161200ae06782bf000a025463e80278202006e91f8c6a80270ea48d5890b1176061c51d86a4800b001445f8db4800b36d415f8017195200143458027002600bc51085b118fa00e448a87c72be21234080801b00562f6a01cc6b505f61eba017c0270d521ce43af802f05b60304142868104aa095c08c807d03b62652017c02712ba0d0c1f1402b8d1631f4603840b19361a94246814f1211009e00c8cb3180e009c002868b0ea61ad41b98baf0e5e3b748ee94db12060eb42de91990056326c6f18c6a80574e540bb8b772ace19bca9c4027803200140158c43015230c45d08751004d00ae6468013161200143a98baf004f1ad4345872f075221f4a6d4013803232ca002c019001a01dc03f80850132032404b920703ba01b49008ac512fa3c0c0028c070026009c5f24013801a025c009802b0e5e0ea4646800d012e00bc5b78d3b048e022a017c2e72d0a245c420830f005b0dbc011402b87022d12013cd99166e2e346e98d4108220ea410490cc80272ccc5908add08ea2ca2002c09900fe0034036897d0cea1ce43af92b70f0601942b683a3032202bc0bf82828007330c5d34001800205b4001800100a2001400080810efe1df40b68449040203ac2ba802b013a036c1ca839f048209148c8916321121b9c032804b1fb610dc25c9700800b1df4000816d088e15d406380dd2e25000eaf68050800305b40e18005040200042b98f1d00b611fc2fb85ab0bbe04041a88003065e004c0c5818d020e0edc4fe81830d062034407886b1d56275c0138fff1ef2451c7968157017640c40ce8fbe804f1a0c5388e63096a009c7bb8f751eae01341ec8ee10c761052013c4691cde3fe47db8157033a40aa009c001000a05b402d857304023c742ef8003271e0edc0da9209036e175408688972a0d000e23f81010bbe05b42fb8f1505f2000c79b8eb90296064401382f31af23d5407c91fd1f19000e00981b500063d547c8802b01f234bc073882700d5004e0c5818d002641fc8188fff0d0637ea009c4bb00262834501846901f65adc7af4013a0f63fe46fd902a80030e4c0b68005040200042d5803f0bbe04740658013000603bc6fc4013867234ba000c39d07461dfc3be816d000a080428d84470002004c2d780c50d5e0cdc33f8119092a53b41f38038802700040b683a3238229a41c9877f0efa00140e182910f2e1b9c00980ff059a000c1ce80670f2e06440da827b0b1a163c05385fd005e076403940138efa1dfc1c9800505221e5c373839d00ce000428d8447085205b41d191c104023d547c68f9107a201240098d2f0b1a00e491183bb035e07ac719802b202e3b82009c3d1000a1df43bf839305221e5c373839d00ce16f407f97690776541c0c840019d8e0002002c005005a046c1ce811d018604e2002c02d038605b41b785550ae657b42bc8447077259840628005279600ec023801305fa09f4289831480271ad4082825f11fa23dc47a87c72332157471a85bd002634944d180cc808f00b40b68579077257b42239661000a00ec2b98c95190a0c44b338029194500ee0e18ccf018a05b42bc8447279629941c4805b0ae6070c1b78555053e041401d96450c561c4438787452bba1de419588f703121f1c9b08ca7091a322201dc29f020a30ccb25877911fa23dc3e3855d162a32f435286b312a900160e1803b053e05b4af6802d0ae6018401d816d00b657b40168579088e598461e82ef06a61ad41dc80c506de15542de87af0002245c00288ad046e097a01dc16d0af200b41dc80c52bda15cc1b785550c2600ec03085bd0002001412f94091c6900ee0b6802d0af20ee406281c306b60002016c16d005a15e422395ed0ae604040e18029002a46048b184b508c2319c63b91b318d100b61ce802d00ea04e2016c02d073a0e8c1c9877f0efa04047bf80530bda04742b7803b1a8a5c4cb3d8031008e19b4798953908d607ec06088e4808f4e0c12d403b9eaa11bc23388e501da3efc01d8f310dce01947c8849b01f900ee2338fbf008e00ec7aa83f10a0e3e3472a810f1f223cac0728eca80a7)) (q (ReplayFast.packedGroup 6 0x1a2c0148059175a322c397875118f600940808c690b8a4904548891507161f1c0078b2c804b00640018059003e00a46458017175a1cbc0a68a5118d1007e00c802905a10066002800300b2007c17e80250afe000c02c801f0672006400b86b50f1e1d444558d932e9e246448b89150202003c17a84e11126114413f868f005a5f3c90f8331002a04ea016c0030be617d413e86a50e724b2c9b74025862a007e00c800300b2599c2d08d4b18cd006635a800304ca00640808a7d2362004468d4019800622fc00f826500061dbc00b81a10032003c3108b03027606145d440199a96006200fc01f04ca1a2c35a8003002e57243108c6518022ea42e18024803f001400ac00307260af43c4401180b20012001c0030622000c01680110d1e09fa008c00304ca000c0088005002a0bd4394802905a2007c3a386b50f1e138417482ed06620dd4173803305fa174418a85c31bc604845b9891711be23d43238649127e0dec1c28e8a802b00b4002800300520044168801f0e8e1ad4079826504fe1a3c00a85bd06be1744ba781c505fa040401993c706de081c13e40158022001400182650e4e00b4079801f0d6a00dc31b86a5007a246448b88b1115a005407486df09620c7c2aa825f06de0f2c4b180ab014a0d24bda857900ae579200ac037007a245492789171126001400182650c6e1a9401482d109c200b4079801f0e8e08c417e855700661704343852906de040420685b5002a341201ec011000a000c31b86a5005a03cc01482d1003e2194455803d04620bf201bc005000600a4168801f0e8e00dc46f91991bc60c5201bc00500060994393802d01e600a4168801f06660b041e6836f006d00b6001802d04c900de07a8b72805b000c002802905a2007c3a386b5062a170c26b974f00b500460168003006e014c008826d046e013a008d44d0021014e0088727058e013e1db80050052007c00186372c820b2c5b98205081a16f441b8338806f00dc00880050052007c001823507be0a8413583390c6e1c9c5b940378006099400280290006145400f964f11ea466419c8e348023004400182648067037c00f4011802200cc270801f0e8e00dc00285b5271e0edc00f8003009e014c0ca8171062a170c2c540538b6a4f1c904967d1c7e23ca027c091011202ac18b40118066001401b8011235a04b40314037803e1d1c35a8003020203d4ba74033800a00a400182d0803f032c001c003000a00a40298031000e00e43458741003d000e0298747006e240c8cc804f1bc6000c0198a3516a100ce01b89032332014c71a85bd10ca0eb402e82310065017601b89032332013c45580530e8e378c633403380a600cc31b86a4800700dc4819199009e22ac02987471bc621941d688a3000a4e3c02e80530e4600dc48488ad000a240c8cc8e350b7a1ad4345890b116200cc068804f0e8e378c58082c30dbe12c4041855504be222c9828003174e319422985a109c202c202ecc672d360044632817121323692027c04f271e013c0298033000a017414580d080bb013c3458053006600140148c7b0c92191c01b8903233238d42de8865075a2424456890b11621d1c35a89c713862eb41bd83850b52322cb4d81491a565ed43788f54809f0194002802900a600cc31e8c9d006e240c8cc8e350b7a21941d680670216034c027806100b9019e00280291809019602980371206466471a85bd10ca0eb448488ad000a00a43918c7b011a301415b83750216593c1188c8a80bb0534080403380a600dc48191991c6a16f448488ad121622c43a386b5000a1c8c34593bd0b3a014c01b8903233238d42de8909115a242c45887470d6a0014391868b033200cc9de404f80a600dc481919910ca0eb471a85bd01a6242c4588723121222b43458577000a1a9401489c3138e31ec03081010462322c647878d00a61d1c01b8909115a222c391855701c2137c476964f21a6056448588b10d6a1a2c3238649070a3a3a01bc05320ce001401b8101008700a40a6403780a6419c2ae87470d6a001401487230d161e3400780370136010c032863d0c1209a41318147009e31ec2288c648087014c833859d278e01840299067001e1574002802900b900de02990670b3a15749e3800f0e8e0014014868b006e0b0436c804301e20f3404d836f04d224f40334043800a00a4029872300060e2c14b85c312322dcc458836f25ae29b4021813b06ea038a01bc4b100a6419c2ce855d278e003c002802900d20dbc02e9067001e16742ae87470d6a1a2c04d803700ca268c0a3891918f6378c632403792c600da034c05320ce16742ae93c7001e1d1c35a800500521c8c09e805d00cf0184032cc6d18fe4db464e40618212081c200828f028605ec06181c080bb0e2c2d0862080b7003c0804053800a1a2c0148ca318e6014c4c68c8480ab00a400240338aaa0b3a00ac9630d4e04241478611017e4ea40fb80f7033500462da80c500a9003e062859d002a023c049800f05ae00440fa80330262066a019c6af018a3c145698498802b03142ce80150556066a00ac0c50b3a00540cd800d00b6003c098809102521abc062803280b70314007859d00ab46b40cb80a3004500ce22a85932752040a00ac6af018a003c2ce8f05053a0ffc0ff400f8b3a00cc0078fe31be6004409681f30435003e00780150201) (q (ReplayFast.packedGroup 4 0xf5405b806c8003000c000800d000e017a004c0030019001e002800300020e441c7809d00d900060018005000e035c05c80010045001e001800d07a2000c002800d00da01c402082f9000e0d642f280231e2a027c4f5800b146d001e0028003001a01b41af806f00e2010417c81a7000e008c0cb804502d2027c0048116800f00140d3835f0329000e00180190195000e00c800700460dbc0098005000600fc00a85a1002e0044007868b00320124025802f009a1efc875811f015a066a009c00f0032011c00a85a10e5a1a2c00b800f003201243d0890b00060e4c02880110276004c12589210d4a2dec01c401580aa00640184011800600440028029003e003c00c801700921a2c00a802b0e5e1e8448188a300360074bdf8026802b007c00280170032015400a804b005e00ec0188039006a1cbc9d884e50b7e096200fc0050052006400f85a10061007e00c8006802f005c001400f800a000c007801900b200ea007c01f001e04040218004803f000c00b85150d16006400195c9000a00fc0118007074a0e8c00084df0bd603642de84b1050204040148025034e007c0cb40258006008c1d283a30a2a000406c85eb0456574c0148281020212c42de84df004a4824b3e81b0804b00640cd801f816621cc0184019800a000c00b8019003e) (ReplayFast.packedGroup 0 0x8c000800700060014004806d00e201bc010831d0119001e00480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35790 : (runProg 6 (evenMask 217) (s35790,get4 s35790 0) p35790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h64 h78 h79 h93 h94 h96 h103 h106 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R (R Z7166 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z915,Z4480,Z915,Z915⟩,⟨Z1750,(R (R (R Z5421 u29 29) u93 93) u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z164 68),Z3690,(R Z7479 u80 80),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z4626,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R (R Z6310 u80 80) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R Z7694 u94 94),(R u1 Z396 1)⟩,⟨Z1293,(R (R (R Z5104 u29 29) u93 93) u103 103),Z1293,Z1293⟩,⟨Z2149,(R Z5691 u48 48),Z2149,Z2149⟩,⟨(R u121 Z2930 121),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4291,(R (R Z7839 u64 64) u128 128),(R u78 Z632 78)⟩,⟨(R Z1417 u32 32),(R Z5285 u48 48),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2299,(R Z5784 u106 106),Z2299,Z2299⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z6882 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,Z7245,(R u65 Z25 65)⟩,⟨Z967,(R Z4522 u103 103),Z967,Z967⟩,⟨(R Z1814 u103 103),(R Z5456 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z6078,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z192 1),Z3732,(R Z7520 u116 116),(R u1 Z192 1)⟩,⟨Z1158,(R Z4672 u48 48),Z1158,Z1158⟩,⟨Z1985,(R (R Z5562 u29 29) u93 93),Z1985,Z1985⟩,⟨(R u117 Z2782 117),Z6378,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z450,(R Z3934 u106 106),(R Z7736 u94 94),Z450⟩,⟨Z1334,(R (R Z5141 u48 48) u103 103),Z1334,Z1334⟩,⟨Z2202,(R (R Z5716 u103 103) u106 106),Z2202,Z2202⟩,⟨Z2946,(R (R Z6650 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z744 79),Z4338,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1436,(R Z5320 u48 48),Z1436,Z1436⟩,⟨Z2354,Z5813,Z2354,Z2354⟩,⟨Z3183,(R Z6957 u116 116),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4557 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R Z5492 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6158,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z268 78),Z3786,(R (R Z7565 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1182,Z4700,Z1182,Z1182⟩,⟨(R Z2056 u48 48),(R (R Z5578 u29 29) u93 93),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2820 53),(R Z6442 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z529,Z4184,Z7772,Z529⟩,⟨Z1355,Z5192,Z1355,Z1355⟩,⟨Z2230,(R (R Z5737 u48 48) u103 103),Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z6697 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4388 u29 29) u93 93),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u79 Z1596 79),Z5359,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2413,Z5834,Z2413,Z2413⟩,⟨Z3263,(R (R Z7030 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3632,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u4 Z148 4)⟩,⟨Z1079,(R Z4583 u106 106),Z1079,Z1079⟩,⟨Z1925,(R (R Z5530 u29 29) u93 93),Z1925,Z1925⟩,⟨(R u53 Z2729 53),(R Z6234 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R (R Z7629 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5072,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),(R Z5664 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,Z6510,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),Z4240,(R (R Z7811 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1387,(R (R Z5232 u29 29) u93 93),Z1387,Z1387⟩,⟨(R Z2267 u48 48),(R Z5766 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3029 121),Z6798,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z877,(R (R Z4408 u29 29) u93 93),Z877,Z877⟩,⟨(R u65 Z1694 65),(R Z5399 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z5859,Z2482,Z2482⟩,⟨Z3380,(R (R Z7117 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R (R Z7187 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z935,Z4494,Z935,Z935⟩,⟨(R Z1763 u106 106),(R (R Z5425 u29 29) u93 93),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6002,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z168 68),Z3707,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z4634,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,(R (R (R Z5550 u29 29) u93 93) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R Z6330 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3876,Z7709,(R u1 Z404 1)⟩,⟨Z1300,(R (R (R Z5108 u29 29) u48 48) u93 93),Z1300,Z1300⟩,⟨Z2157,Z5695,Z2157,Z2157⟩,⟨(R u121 Z2934 121),Z6582,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4303,(R (R Z7845 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R u96 Z1421 96),(R Z5294 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2320,(R Z5789 u48 48),Z2320,Z2320⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7268,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4534 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5463 u103 103),Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R (R Z6100 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3738,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z208 65)⟩,⟨Z1165,Z4679,Z1165,Z1165⟩,⟨Z1995,(R (R (R Z5566 u29 29) u48 48) u93 93),Z1995,Z1995⟩,⟨(R u117 Z2786 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z464,Z4130,(R (R (R Z7747 u64 64) u94 94) u128 128),Z464⟩,⟨Z1338,(R Z5158 u48 48),Z1338,Z1338⟩,⟨Z2210,(R Z5722 u103 103),Z2210,Z2210⟩,⟨(R u57 Z2950 57),(R Z6666 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4362,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1518,(R (R (R Z5330 u29 29) u93 93) u106 106),Z1518,Z1518⟩,⟨Z2377,(R Z5818 u48 48),Z2377,Z2377⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1018 u116 116),(R Z4566 u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1862 68),Z5502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z6178,Z2684,Z2684⟩⟩,⟨⟨Z281,Z3794,(R (R Z7587 u64 64) u128 128),Z281⟩,⟨(R Z1207 u32 32),Z4708,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2071,(R (R Z5582 u29 29) u93 93),Z2071,Z2071⟩,⟨(R u117 Z2834 117),(R Z6454 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z538 79),Z4206,Z7788,(R u79 Z538 79)⟩,⟨Z1364,Z5207,Z1364,Z1364⟩,⟨Z2236,(R Z5746 u103 103),Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,(R (R Z4392 u29 29) u93 93),Z811,Z811⟩,⟨(R u96 Z1637 96),(R (R Z5366 u48 48) u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2428,(R Z5839 u48 48),Z2428,Z2428⟩,⟨Z3337,(R (R (R Z7036 u64 64) u116 116) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R (R Z7450 u80 80) u94 94),(R u4 Z152 4)⟩,⟨Z1087,(R Z4594 u48 48),Z1087,Z1087⟩,⟨Z1937,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6266,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R (R Z7642 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z5090,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R Z5668 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2908 u116 116),(R (R Z6530 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z586 68),Z4252,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u68 Z586 68)⟩,⟨Z1391,(R Z5248 u106 106),Z1391,Z1391⟩,⟨Z2275,(R (R Z5770 u48 48) u106 106),Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R Z6828 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,(R (R Z4413 u29 29) u93 93),Z887,Z887⟩,⟨Z1706,Z5404,Z1706,Z1706⟩,⟨(R Z2502 u80 80),Z5864,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3386,Z7125,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u1 Z14 1)⟩,⟨Z950,Z4502,Z950,Z950⟩,⟨Z1782,(R (R Z5429 u29 29) u93 93),Z1782,Z1782⟩,⟨(R Z2608 u116 116),(R Z6022 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u68 Z172 68),Z3718,Z7495,(R u68 Z172 68)⟩,⟨Z1137,Z4642,Z1137,Z1137⟩,⟨Z1971,(R (R Z5554 u29 29) u93 93),Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R (R Z7722 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1311,(R (R Z5112 u29 29) u93 93),Z1311,Z1311⟩,⟨Z2161,Z5701,Z2161,Z2161⟩,⟨(R u121 Z2938 121),(R Z6622 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z4314 u29 29) u93 93),(R (R (R Z7851 u64 64) u116 116) u128 128),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u96 Z1426 96),Z5299,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2325,Z5794,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6911,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R (R Z7282 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4544 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5474 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6114,Z2667,Z2667⟩⟩,⟨⟨Z225,Z3756,Z7542,Z225⟩,⟨Z1174,Z4684,Z1174,Z1174⟩,⟨Z2030,(R (R (R Z5570 u29 29) u48 48) u93 93),Z2030,Z2030⟩,⟨Z2806,(R Z6410 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),(R Z4146 u103 103),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z490 u106 106)⟩,⟨Z1342,Z5171,Z1342,Z1342⟩,⟨Z2216,(R Z5728 u103 103),Z2216,Z2216⟩,⟨(R u57 Z2954 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R (R Z4377 u29 29) u93 93) u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R Z5334 u29 29) u93 93),(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨(R u78 Z2384 78),Z5823,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),(R Z6995 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R Z7402 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1044 u29 29),(R Z4572 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u53 Z1885 53),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,Z6209,Z2692,Z2692⟩⟩,⟨⟨(R u79 Z315 79),Z3801,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u79 Z315 79)⟩,⟨(R u96 Z1213 96),Z4722,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2077 u103 103),(R (R Z5586 u29 29) u93 93),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2847 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4213 u106 106),(R (R Z7795 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1370,(R (R (R Z5224 u29 29) u93 93) u103 103),Z1370,Z1370⟩,⟨Z2240,(R (R Z5754 u48 48) u106 106),Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4396 u29 29) u48 48) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5376 u106 106),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u79 Z2434 79),(R Z5845 u48 48),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3352,(R (R Z7052 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R Z7455 u80 80),(R u4 Z156 4)⟩,⟨Z1096,Z4602,Z1096,Z1096⟩,⟨Z1944,(R (R (R Z5538 u29 29) u93 93) u103 103),Z1944,Z1944⟩,⟨(R u117 Z2741 117),Z6282,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3840,(R (R Z7666 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5094,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),(R Z5680 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),(R Z6542 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,Z4266,(R (R Z7826 u64 64) u128 128),Z599⟩,⟨Z1396,(R Z5263 u103 103),Z1396,Z1396⟩,⟨Z2287,(R Z5775 u106 106),Z2287,Z2287⟩,⟨Z3060,Z6851,Z3060,Z3060⟩⟩,⟨⟨Z899,(R (R Z4417 u29 29) u93 93),Z899,Z899⟩,⟨Z1723,Z5409,Z1723,Z1723⟩,⟨(R (R Z2506 u80 80) u128 128),Z5868,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3415,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7214 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z958,Z4510,Z958,Z958⟩,⟨Z1790,Z5452,Z1790,Z1790⟩,⟨Z2613,Z6046,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3725,(R Z7510 u116 116),(R u1 Z176 1)⟩,⟨Z1151,(R Z4651 u48 48),Z1151,Z1151⟩,⟨Z1975,(R (R Z5558 u29 29) u93 93),Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6358,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R (R Z7729 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1322,Z5130,Z1322,Z1322⟩,⟨Z2194,Z5707,Z2194,Z2194⟩,⟨(R u121 Z2942 121),Z6634,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4324,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1431 96),Z5309,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,(R Z5801 u48 48),Z2346,Z2346⟩,⟨Z3158,(R Z6937 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,(R (R (R Z7292 u64 64) u116 116) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z4551 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5483,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,(R Z6130 u94 94),Z2672,Z2672⟩⟩,⟨⟨Z251,Z3778,(R (R Z7560 u64 64) u128 128),Z251⟩,⟨Z1178,Z4692,Z1178,Z1178⟩,⟨Z2040,(R (R Z5574 u29 29) u93 93),Z2040,Z2040⟩,⟨(R u53 Z2810 53),Z6426,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z517,Z4170,(R (R (R Z7767 u64 64) u94 94) u128 128),Z517⟩,⟨Z1347,Z5182,Z1347,Z1347⟩,⟨Z2223,(R (R Z5732 u48 48) u103 103),Z2223,Z2223⟩,⟨(R u121 Z2974 121),(R Z6682 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R (R Z4382 u29 29) u93 93) u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1586 96),(R (R Z5339 u29 29) u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u78 Z2394 78),Z5829,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3258 u128 128),Z7018,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3609,(R Z7417 u80 80),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4577 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R (R Z5526 u29 29) u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6222,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3808,Z7619,(R u4 Z335 4)⟩,⟨Z1221,Z5057,Z1221,Z1221⟩,⟨(R Z2081 u103 103),(R Z5658 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2878,(R Z6494 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z560 4),Z4235,(R (R Z7802 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1377,(R (R (R Z5228 u29 29) u48 48) u93 93),Z1377,Z1377⟩,⟨Z2250,(R Z5762 u106 106),Z2250,Z2250⟩,⟨(R u57 Z3015 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4402 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5383 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2443 79),(R Z5852 u48 48),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3359,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,(R Z7464 u80 80),(R u68 Z160 68)⟩,⟨Z1114,Z4610,Z1114,Z1114⟩,⟨Z1948,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1948,Z1948⟩,⟨(R u117 Z2745 117),(R Z6294 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3860,(R (R Z7681 u64 64) u128 128),Z387⟩,⟨Z1288,Z5099,Z1288,Z1288⟩,⟨Z2141,Z5685,Z2141,Z2141⟩,⟨(R u57 Z2922 57),(R (R Z6562 u94 94) u116 116),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),Z4278,(R (R Z7831 u64 64) u128 128),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨Z1404,(R (R Z5270 u48 48) u106 106),Z1404,Z1404⟩,⟨(R Z2292 u106 106),(R Z5780 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z908,(R Z4470 u103 103),Z908,Z908⟩,⟨Z1735,Z5416,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5954,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,(R (R Z7151 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R Z7169 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z916,Z4481,Z916,Z916⟩,⟨(R Z1760 u106 106),(R (R Z5422 u29 29) u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z5982,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z165 68),Z3691,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z165 68)⟩,⟨Z1125,Z4630,Z1125,Z1125⟩,⟨Z1957,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z6322 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z398 1)⟩,⟨Z1294,(R (R (R Z5105 u29 29) u93 93) u106 106),Z1294,Z1294⟩,⟨Z2151,(R Z5692 u48 48),Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z6574,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4294,(R (R Z7841 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1418,Z5287,Z1418,Z1418⟩,⟨Z2316,(R Z5785 u106 106),Z2316,Z2316⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R (R Z6883 u64 64) u116 116) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R (R Z7247 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z968,(R Z4524 u103 103),Z968,Z968⟩,⟨Z1815,(R (R Z5457 u48 48) u103 103),Z1815,Z1815⟩,⟨Z2658,Z6082,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z202 65),Z3733,(R (R Z7521 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1160,Z4674,Z1160,Z1160⟩,⟨Z1986,(R (R Z5563 u29 29) u93 93),Z1986,Z1986⟩,⟨(R u117 Z2783 117),Z6379,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z456,Z3958,(R (R Z7739 u94 94) u116 116),Z456⟩,⟨(R Z1335 u94 94),(R Z5147 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2204,(R (R Z5718 u48 48) u103 103),Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4346,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1438 96),Z5323,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2356,Z5814,Z2356,Z2356⟩,⟨(R Z3184 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4558 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5493 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,(R Z6162 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z269 78),Z3787,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u78 Z269 78)⟩,⟨Z1186,Z4705,Z1186,Z1186⟩,⟨Z2067,(R (R Z5579 u29 29) u93 93),Z2067,Z2067⟩,⟨(R u53 Z2821 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z531 79),Z4186,(R (R Z7781 u64 64) u128 128),(R u79 Z531 79)⟩,⟨Z1358,(R (R Z5194 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2233,(R Z5738 u103 103),Z2233,Z2233⟩,⟨(R Z2998 u106 106),(R (R Z6698 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4389 u29 29) u93 93),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1597,Z5360,Z1597,Z1597⟩,⟨Z2415,Z5836,Z2415,Z2415⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,(R (R Z7444 u80 80) u94 94),(R u4 Z149 4)⟩,⟨Z1081,(R Z4586 u106 106),Z1081,Z1081⟩,⟨Z1928,(R (R Z5531 u29 29) u93 93),Z1928,Z1928⟩,⟨(R u53 Z2731 53),Z6238,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R (R Z7631 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1231,(R (R Z5074 u29 29) u93 93),Z1231,Z1231⟩,⟨(R u57 Z2091 57),(R (R Z5665 u48 48) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2901,Z6514,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z574 68),Z4242,(R (R Z7814 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1388,(R (R Z5233 u29 29) u93 93),Z1388,Z1388⟩,⟨(R Z2268 u48 48),(R Z5767 u106 106),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3036 121),Z6800,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z879,(R (R Z4409 u29 29) u93 93),Z879,Z879⟩,⟨(R u65 Z1698 65),(R Z5401 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z5860,Z2485,Z2485⟩,⟨Z3382,Z7120,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R Z7196 u80 80),(R u1 Z11 1)⟩,⟨Z938,Z4496,Z938,Z938⟩,⟨(R Z1764 u106 106),(R (R Z5426 u29 29) u93 93),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6006,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z169 68),Z3710,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u68 Z169 68)⟩,⟨Z1129,Z4635,Z1129,Z1129⟩,⟨Z1966,(R (R Z5551 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z6337 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R (R Z7711 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5109 u29 29) u93 93),Z1302,Z1302⟩,⟨Z2158,Z5698,Z2158,Z2158⟩,⟨(R u121 Z2935 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4309,(R (R Z7847 u64 64) u128 128),(R u78 Z685 78)⟩,⟨Z1422,(R Z5296 u48 48),Z1422,Z1422⟩,⟨Z2321,Z5791,Z2321,Z2321⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z6900 u64 64) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,(R (R Z7271 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4538 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5464 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2662 u116 116),Z6102,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3739,Z7533,(R u65 Z212 65)⟩,⟨Z1167,Z4680,Z1167,Z1167⟩,⟨Z1998,(R (R (R Z5567 u29 29) u48 48) u93 93),Z1998,Z1998⟩,⟨(R u117 Z2787 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4134 u29 29) u93 93),(R Z7751 u94 94),(R Z466 u14 14)⟩,⟨(R Z1339 u94 94),Z5164,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,(R Z5723 u103 103),Z2212,Z2212⟩,⟨(R u57 Z2951 57),(R Z6668 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4367,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R Z5331 u29 29) u93 93),(R (R (R Z1521 u14 14) u29 29) u32 32),(R (R (R Z1521 u14 14) u29 29) u32 32)⟩,⟨(R u78 Z2378 78),(R Z5819 u48 48),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6976,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3582,Z7388,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4567 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨Z2689,Z6182,Z2689,Z2689⟩⟩,⟨⟨Z291,Z3795,(R Z7588 u94 94),Z291⟩,⟨(R Z1208 u32 32),Z4717,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,(R (R Z5583 u29 29) u93 93),Z2072,Z2072⟩,⟨(R u117 Z2836 117),Z6472,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z543,Z4208,(R Z7789 u116 116),Z543⟩,⟨Z1365,(R (R Z5208 u29 29) u93 93),Z1365,Z1365⟩,⟨Z2237,(R Z5748 u103 103),Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4393 u29 29) u48 48) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5372 u103 103),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2430,(R Z5841 u48 48),Z2430,Z2430⟩,⟨Z3339,(R Z7038 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u4 Z153 4)⟩,⟨Z1088,(R Z4596 u48 48),Z1088,Z1088⟩,⟨Z1939,(R (R (R (R Z5535 u29 29) u48 48) u93 93) u103 103),Z1939,Z1939⟩,⟨(R u117 Z2738 117),Z6270,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R Z7648 u94 94),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R Z5091 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),(R Z5669 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),(R (R Z6531 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4254,Z7819,(R u68 Z587 68)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨Z2276,(R (R Z5772 u48 48) u106 106),Z2276,Z2276⟩,⟨(R u121 Z3040 121),(R (R Z6838 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z888,(R (R Z4414 u29 29) u93 93),Z888,Z888⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨(R (R Z2503 u80 80) u128 128),Z5865,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3390,(R (R Z7127 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7205 u94 94),(R u1 Z15 1)⟩,⟨Z952,Z4504,Z952,Z952⟩,⟨Z1787,(R (R Z5430 u29 29) u93 93),Z1787,Z1787⟩,⟨(R Z2609 u116 116),(R (R Z6026 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3719,(R Z7499 u116 116),(R u68 Z173 68)⟩,⟨Z1143,Z4646,Z1143,Z1143⟩,⟨Z1972,(R (R Z5555 u29 29) u93 93),Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,Z7723,(R u65 Z424 65)⟩,⟨Z1313,(R (R Z5113 u29 29) u93 93),Z1313,Z1313⟩,⟨Z2162,Z5702,Z2162,Z2162⟩,⟨(R u121 Z2939 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4316 u29 29) u93 93),(R (R (R Z7852 u64 64) u116 116) u128 128),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1427 96),Z5302,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,Z5795,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R (R Z7286 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4546 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5476,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6118,Z2668,Z2668⟩⟩,⟨⟨Z228,Z3763,(R (R Z7545 u64 64) u128 128),Z228⟩,⟨Z1175,Z4686,Z1175,Z1175⟩,⟨Z2031,(R (R (R Z5571 u29 29) u48 48) u93 93),Z2031,Z2031⟩,⟨(R u53 Z2807 53),Z6414,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R Z4150 u106 106),(R (R (R Z7762 u64 64) u94 94) u128 128),Z493⟩,⟨Z1343,(R Z5173 u48 48),Z1343,Z1343⟩,⟨Z2219,(R Z5729 u103 103),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6673,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R (R Z4378 u29 29) u93 93) u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R Z5336 u29 29) u93 93),(R (R (R Z1577 u15 15) u29 29) u32 32),(R (R (R Z1577 u15 15) u29 29) u32 32)⟩,⟨Z2388,Z5826,Z2388,Z2388⟩,⟨(R Z3234 u64 64),(R (R Z6999 u94 94) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3601,(R Z7405 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4573 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),(R (R Z5523 u29 29) u93 93),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2721 53),Z6210,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3803,Z7600,(R u79 Z321 79)⟩,⟨(R u96 Z1216 96),Z4726,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2078 u103 103),(R (R Z5653 u103 103) u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2857 u103 103),(R (R Z6490 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z554 4),Z4222,(R (R (R Z7796 u64 64) u116 116) u128 128),(R u4 Z554 4)⟩,⟨Z1372,(R (R (R Z5225 u29 29) u93 93) u106 106),Z1372,Z1372⟩,⟨Z2241,(R Z5757 u106 106),Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z6736,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4397 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5379 u106 106),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u79 Z2437 79),(R Z5846 u48 48),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3353,(R (R Z7067 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,(R (R Z7459 u80 80) u116 116),(R u4 Z157 4)⟩,⟨Z1098,Z4604,Z1098,Z1098⟩,⟨Z1945,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R Z6286 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R (R Z7672 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R Z5095 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2137,Z5681,Z2137,Z2137⟩,⟨(R u57 Z2917 57),(R Z6546 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z4270 u103 103),Z7827,(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1397,(R Z5267 u103 103),Z1397,Z1397⟩,⟨(R Z2289 u106 106),(R Z5776 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R Z6861 u116 116),Z3072,Z3072⟩⟩,⟨⟨Z901,(R (R Z4418 u29 29) u93 93),Z901,Z901⟩,⟨Z1726,Z5411,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5869,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z7138,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7221,(R u65 Z22 65)⟩,⟨Z961,(R (R Z4513 u103 103) u106 106),Z961,Z961⟩,⟨Z1799,Z5453,Z1799,Z1799⟩,⟨Z2623,Z6050,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R (R Z7511 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1153,(R Z4652 u48 48),Z1153,Z1153⟩,⟨Z1976,(R (R (R Z5559 u29 29) u48 48) u93 93),Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R Z6362 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R (R Z7731 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1328,Z5134,Z1328,Z1328⟩,⟨Z2195,(R (R Z5708 u103 103) u106 106),Z2195,Z2195⟩,⟨(R u121 Z2943 121),Z6638,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4326 u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 Z1432 96),Z5312,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,Z5806,Z2347,Z2347⟩,⟨(R Z3179 u64 64),(R Z6940 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4553 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5484,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z6142,Z2673,Z2673⟩⟩,⟨⟨(R Z254 u14 14),Z3780,Z7561,(R Z254 u14 14)⟩,⟨Z1179,Z4694,Z1179,Z1179⟩,⟨Z2046,(R (R Z5575 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4174,(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),(R Z518 u15 15)⟩,⟨Z1349,Z5186,Z1349,Z1349⟩,⟨Z2224,(R (R Z5733 u48 48) u103 103),Z2224,Z2224⟩,⟨(R u121 Z2976 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4384 u29 29) u93 93) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5352 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2395 u106 106),Z5830,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3259 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3613,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z4579 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R (R Z5527 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),(R Z6226 u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3809,(R (R Z7622 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R (R Z5059 u29 29) u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2082,(R Z5661 u103 103),Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z6498,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4236,(R Z7806 u116 116),(R u4 Z561 4)⟩,⟨Z1381,(R (R Z5229 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2256,(R Z5763 u106 106),Z2256,Z2256⟩,⟨(R u121 Z3026 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4404 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1680,(R Z5390 u48 48),Z1680,Z1680⟩,⟨(R u79 Z2446 79),Z5855,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3680,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 Z161 68)⟩,⟨Z1118,Z4614,Z1118,Z1118⟩,⟨Z1949,(R (R (R Z5543 u29 29) u93 93) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2747 117),(R Z6298 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R (R Z7684 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1289,Z5100,Z1289,Z1289⟩,⟨Z2143,Z5686,Z2143,Z2143⟩,⟨(R u57 Z2926 57),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4282,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1410,(R Z5275 u106 106),Z1410,Z1410⟩,⟨Z2293,(R Z5781 u106 106),Z2293,Z2293⟩,⟨Z3076,(R (R Z6877 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z911,(R Z4472 u103 103),Z911,Z911⟩,⟨Z1736,Z5417,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5958,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z7156 u116 116),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R (R Z7171 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z917,(R Z4486 u48 48),Z917,Z917⟩,⟨Z1761,(R (R Z5423 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2576,Z5986,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z166 68),Z3692,(R Z7483 u80 80),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z4631,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,(R (R (R Z5548 u29 29) u93 93) u106 106),Z1961,Z1961⟩,⟨(R u117 Z2752 117),(R Z6326 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3874,Z7707,(R u1 Z401 1)⟩,⟨Z1296,(R (R Z5106 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2152,Z5693,Z2152,Z2152⟩,⟨(R u121 Z2932 121),Z6578,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4298,(R (R (R Z7842 u64 64) u116 116) u128 128),(R u79 Z638 79)⟩,⟨(R Z1419 u32 32),(R Z5292 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2318,(R Z5786 u106 106),Z2318,Z2318⟩,⟨(R Z3101 u128 128),Z6892,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨Z969,(R (R Z4526 u48 48) u103 103),Z969,Z969⟩,⟨(R Z1816 u103 103),(R Z5458 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,(R Z6094 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z206 65),Z3735,(R Z7522 u94 94),(R u65 Z206 65)⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨Z1988,(R (R Z5564 u29 29) u93 93),Z1988,Z1988⟩,⟨(R u117 Z2784 117),Z6382,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4122,(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),(R (R Z5150 u48 48) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2207,(R Z5719 u103 103),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6653,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4354,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1439 96),(R (R Z5328 u29 29) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2365,Z5815,Z2365,Z2365⟩,⟨(R Z3205 u128 128),Z6964,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7358 u94 94),Z88⟩,⟨(R u68 Z1010 68),(R (R Z4562 u48 48) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5498,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,(R (R Z6166 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z274 78),Z3789,(R Z7576 u116 116),(R u78 Z274 78)⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨Z2068,(R (R Z5580 u29 29) u93 93),Z2068,Z2068⟩,⟨(R u53 Z2822 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4198 u29 29) u93 93),(R Z7785 u116 116),(R u79 Z532 79)⟩,⟨Z1361,(R Z5201 u48 48),Z1361,Z1361⟩,⟨Z2234,(R Z5742 u103 103),Z2234,Z2234⟩,⟨Z2999,(R (R Z6705 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4390 u29 29) u93 93),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u79 Z1598 79),Z5362,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3323,(R (R Z7033 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3637,(R (R Z7447 u80 80) u94 94),(R u4 Z150 4)⟩,⟨Z1082,Z4589,Z1082,Z1082⟩,⟨Z1933,(R (R (R (R Z5532 u29 29) u93 93) u103 103) u106 106),Z1933,Z1933⟩,⟨(R u53 Z2735 53),Z6242,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u4 Z347 4)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5666 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z6526 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4246,(R Z7815 u116 116),(R u68 Z580 68)⟩,⟨Z1389,(R (R Z5234 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2273,(R (R Z5768 u48 48) u106 106),Z2273,Z2273⟩,⟨(R u121 Z3037 121),(R (R Z6805 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z882,(R (R Z4410 u29 29) u93 93),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5402 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z5861,Z2491,Z2491⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R Z7197 u80 80),(R u1 Z12 1)⟩,⟨Z940,Z4497,Z940,Z940⟩,⟨Z1765,(R (R Z5427 u29 29) u93 93),Z1765,Z1765⟩,⟨Z2606,Z6010,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z170 68),Z3712,(R (R (R (R Z7488 u64 64) u80 80) u116 116) u128 128),(R u68 Z170 68)⟩,⟨Z1130,Z4638,Z1130,Z1130⟩,⟨Z1968,(R (R (R Z5552 u29 29) u48 48) u93 93),Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R (R Z6342 u80 80) u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R (R Z7717 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1305,(R (R Z5110 u29 29) u93 93),Z1305,Z1305⟩,⟨Z2159,Z5699,Z2159,Z2159⟩,⟨(R u121 Z2936 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4310,(R Z7849 u116 116),(R u78 Z687 78)⟩,⟨Z1424,(R Z5297 u48 48),Z1424,Z1424⟩,⟨Z2322,Z5792,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6904,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R (R Z7277 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4540 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5465 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u116 116),Z6106,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3750,Z7534,(R u65 Z213 65)⟩,⟨Z1169,Z4682,Z1169,Z1169⟩,⟨Z2000,(R (R (R Z5568 u29 29) u48 48) u93 93),Z2000,Z2000⟩,⟨(R u117 Z2788 117),Z6402,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4135 u29 29) u93 93),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u78 Z472 78)⟩,⟨(R Z1340 u94 94),(R Z5165 u48 48),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2214,(R (R Z5725 u48 48) u103 103),Z2214,Z2214⟩,⟨(R u57 Z2952 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4374 u29 29) u93 93),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1553,(R (R Z5332 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2382,(R Z5821 u48 48),Z2382,Z2382⟩,⟨Z3211,(R (R Z6981 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4568 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1874 53),Z5507,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,(R Z6194 u94 94),Z2690,Z2690⟩⟩,⟨⟨(R Z302 u15 15),Z3797,(R Z7590 u94 94),(R Z302 u15 15)⟩,⟨(R u96 Z1210 96),Z4718,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2073,(R (R Z5584 u29 29) u93 93),Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z6482,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,(R Z4210 u103 103),(R (R Z7790 u64 64) u128 128),Z546⟩,⟨Z1367,Z5218,Z1367,Z1367⟩,⟨Z2238,(R Z5749 u103 103),Z2238,Z2238⟩,⟨(R u57 Z3003 57),(R Z6716 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4394 u29 29) u48 48) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5373 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u79 Z2431 79),(R Z5842 u48 48),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3341,Z7047,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R Z7453 u80 80),(R u4 Z154 4)⟩,⟨Z1090,Z4599,Z1090,Z1090⟩,⟨Z1940,(R (R (R Z5536 u29 29) u93 93) u103 103),Z1940,Z1940⟩,⟨(R u117 Z2739 117),Z6273,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨(R Z1256 u29 29),(R Z5092 u106 106),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u121 Z2126 121),(R Z5670 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z6532 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4258 u29 29) u93 93),(R Z7821 u116 116),(R u68 Z592 68)⟩,⟨Z1393,(R Z5260 u103 103),Z1393,Z1393⟩,⟨Z2278,(R (R Z5773 u48 48) u106 106),Z2278,Z2278⟩,⟨(R u121 Z3041 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z895,(R (R Z4415 u29 29) u93 93),Z895,Z895⟩,⟨Z1717,Z5407,Z1717,Z1717⟩,⟨(R (R Z2504 u80 80) u128 128),Z5866,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3412,(R Z7134 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,Z7209,(R u1 Z18 1)⟩,⟨Z954,Z4507,Z954,Z954⟩,⟨Z1788,(R Z5443 u103 103),Z1788,Z1788⟩,⟨(R Z2610 u116 116),Z6030,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u68 Z174 68),Z3721,(R (R Z7500 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1146,Z4648,Z1146,Z1146⟩,⟨Z1973,(R (R Z5556 u29 29) u93 93),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6350,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R (R Z7726 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5114 u29 29) u93 93),Z1316,Z1316⟩,⟨Z2189,Z5703,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4321,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1429,Z5306,Z1429,Z1429⟩,⟨Z2344,(R Z5798 u48 48),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7288 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4547 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5477,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6122,Z2669,Z2669⟩⟩,⟨⟨(R Z249 u14 14),Z3775,(R (R Z7551 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1176,Z4688,Z1176,Z1176⟩,⟨Z2033,(R (R Z5572 u29 29) u93 93),Z2033,Z2033⟩,⟨(R u53 Z2808 53),Z6418,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4158,(R Z7763 u94 94),(R Z514 u15 15)⟩,⟨Z1344,(R Z5176 u48 48),Z1344,Z1344⟩,⟨Z2220,(R Z5730 u103 103),Z2220,Z2220⟩,⟨(R u57 Z2956 57),Z6674,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R (R Z4380 u29 29) u93 93) u103 103),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1584 96),(R (R Z5337 u29 29) u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u78 Z2389 78),Z5827,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3235 u64 64),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3606,(R Z7407 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4574 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R (R Z5524 u29 29) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6214,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3805,(R (R Z7611 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R u96 Z1217 96),Z4728,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2079 u103 103),(R Z5654 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2859,(R (R Z6491 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),Z4230,Z7797,(R u4 Z555 4)⟩,⟨Z1373,(R (R Z5226 u29 29) u93 93),Z1373,Z1373⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6742,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4398 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5380 u106 106),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2439,(R Z5848 u48 48),Z2439,Z2439⟩,⟨Z3355,(R Z7076 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 Z158 4)⟩,⟨Z1100,Z4606,Z1100,Z1100⟩,⟨Z1946,(R (R (R Z5540 u29 29) u93 93) u103 103),Z1946,Z1946⟩,⟨(R u117 Z2743 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3858,Z7674,(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),Z5097,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,Z5682,Z2138,Z2138⟩,⟨(R u57 Z2920 57),(R Z6554 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4274 u106 106),(R Z7828 u116 116),(R (R Z621 u14 14) u15 15)⟩,⟨Z1398,(R Z5268 u106 106),Z1398,Z1398⟩,⟨(R Z2290 u106 106),(R Z5777 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z903,(R (R Z4419 u29 29) u93 93),Z903,Z903⟩,⟨Z1729,Z5412,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5871,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7139,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7226 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z964,(R (R Z4514 u103 103) u106 106),Z964,Z964⟩,⟨Z1805,(R (R Z5454 u103 103) u106 106),Z1805,Z1805⟩,⟨Z2634,(R Z6062 u94 94),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z181 1),Z3727,(R Z7512 u94 94),(R u1 Z181 1)⟩,⟨Z1154,(R Z4656 u48 48),Z1154,Z1154⟩,⟨Z1982,(R (R Z5560 u29 29) u93 93),Z1982,Z1982⟩,⟨(R u117 Z2780 117),Z6374,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z436,Z3906,(R (R (R Z7732 u64 64) u116 116) u128 128),Z436⟩,⟨Z1329,Z5137,Z1329,Z1329⟩,⟨Z2196,(R (R Z5713 u103 103) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z6642,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4329 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1433 96),(R (R Z5313 u29 29) u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2348,Z5809,Z2348,Z2348⟩,⟨(R Z3180 u64 64),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3553,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4554 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5487,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6146,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z262 78),Z3782,(R Z7562 u116 116),(R u78 Z262 78)⟩,⟨Z1180,Z4696,Z1180,Z1180⟩,⟨(R Z2052 u48 48),(R (R Z5576 u29 29) u93 93),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2818 53),Z6434,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z525 79),Z4178,Z7770,(R u79 Z525 79)⟩,⟨Z1352,Z5189,Z1352,Z1352⟩,⟨Z2225,(R (R Z5734 u48 48) u103 103),Z2225,Z2225⟩,⟨(R u121 Z2977 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4385 u29 29) u93 93),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1588 96),Z5354,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2401,Z5831,Z2401,Z2401⟩,⟨(R Z3260 u128 128),Z7023,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,(R Z7428 u80 80),(R u4 Z146 4)⟩,⟨Z1076,(R Z4580 u106 106),Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R (R Z5528 u29 29) u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R (R Z7626 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),(R Z5066 u48 48),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,(R Z5662 u103 103),Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z6501,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4237,(R (R Z7807 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1384,(R (R Z5230 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2258,(R Z5764 u106 106),Z2258,Z2258⟩,⟨(R u121 Z3027 121),(R Z6787 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z864,(R (R Z4405 u29 29) u93 93),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5394,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u103 103),Z5856,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3375,(R (R Z7094 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3682,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 Z162 68)⟩,⟨Z1121,Z4618,Z1121,Z1121⟩,⟨Z1950,(R (R (R (R Z5544 u29 29) u48 48) u93 93) u106 106),Z1950,Z1950⟩,⟨(R u117 Z2748 117),(R Z6302 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R (R Z7686 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1290,Z5101,Z1290,Z1290⟩,⟨Z2145,(R Z5687 u48 48),Z2145,Z2145⟩,⟨(R u57 Z2928 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4286 u48 48),Z7837,(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1415 u32 32),(R Z5276 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2294 u106 106),(R Z5782 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3088,Z6878,Z3088,Z3088⟩⟩,⟨⟨Z913,(R Z4473 u106 106),Z913,Z913⟩,⟨Z1741,(R (R Z5419 u29 29) u93 93),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5970 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R (R Z7157 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R (R (R Z7172 u64 64) u116 116) u128 128),(R u1 Z8 1)⟩,⟨Z926,Z4490,Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R (R Z5424 u29 29) u48 48) u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,(R Z5990 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z167 68),Z3696,(R (R Z7484 u80 80) u116 116),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z4632,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,(R (R (R Z5549 u29 29) u93 93) u106 106),Z1963,Z1963⟩,⟨Z2753,(R Z6329 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z402 1),Z3875,Z7708,(R u1 Z402 1)⟩,⟨Z1299,(R (R Z5107 u29 29) u93 93),Z1299,Z1299⟩,⟨Z2154,Z5694,Z2154,Z2154⟩,⟨(R u121 Z2933 121),Z6581,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4302,Z7843,(R u79 Z640 79)⟩,⟨(R Z1420 u32 32),(R Z5293 u48 48),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2319,(R Z5787 u106 106),Z2319,Z2319⟩,⟨(R Z3102 u116 116),Z6895,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7259,(R u65 Z28 65)⟩,⟨Z970,(R Z4530 u103 103),Z970,Z970⟩,⟨(R Z1817 u103 103),(R Z5460 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2660 u116 116),(R (R Z6098 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3737,(R (R Z7529 u94 94) u116 116),(R u65 Z207 65)⟩,⟨Z1163,Z4678,Z1163,Z1163⟩,⟨Z1990,(R (R Z5565 u29 29) u93 93),Z1990,Z1990⟩,⟨(R u117 Z2785 117),(R Z6394 u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4126,(R Z7745 u94 94),(R Z462 u14 14)⟩,⟨(R Z1337 u94 94),(R Z5156 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2208,(R Z5721 u103 103),Z2208,Z2208⟩,⟨(R u57 Z2949 57),Z6654,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4358,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1444,(R (R (R Z5329 u29 29) u93 93) u103 103),Z1444,Z1444⟩,⟨Z2376,(R Z5817 u48 48),Z2376,Z2376⟩,⟨(R (R Z3206 u94 94) u128 128),Z6965,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3577,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4563 u48 48) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5500,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R Z6174 u80 80),Z2683,Z2683⟩⟩,⟨⟨Z277,Z3793,(R (R Z7577 u64 64) u128 128),Z277⟩,⟨(R Z1203 u32 32),Z4707,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2070,(R (R Z5581 u29 29) u93 93),Z2070,Z2070⟩,⟨(R u117 Z2833 117),Z6450,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z535,(R (R Z4200 u29 29) u93 93),(R (R Z7786 u64 64) u128 128),Z535⟩,⟨Z1363,Z5204,Z1363,Z1363⟩,⟨Z2235,(R Z5743 u103 103),Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R (R Z6706 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4391 u29 29) u93 93),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u79 Z1599 79),(R (R Z5363 u103 103) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5838 u48 48),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3331,(R (R Z7035 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3639,(R (R Z7449 u80 80) u94 94),(R u4 Z151 4)⟩,⟨Z1084,Z4590,Z1084,Z1084⟩,⟨Z1935,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1935,Z1935⟩,⟨(R u53 Z2736 53),(R Z6254 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R Z7641 u116 116),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z5088 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5667 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z6529 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R (R Z7816 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1390,(R Z5247 u103 103),Z1390,Z1390⟩,⟨Z2274,(R (R Z5769 u48 48) u106 106),Z2274,Z2274⟩,⟨(R u121 Z3038 121),(R (R Z6817 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z885,(R (R Z4412 u29 29) u93 93),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5403,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),Z5862,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3385,Z7124,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R Z7198 u80 80),(R u1 Z13 1)⟩,⟨Z941,Z4500,Z941,Z941⟩,⟨Z1770,(R (R Z5428 u29 29) u93 93),Z1770,Z1770⟩,⟨(R Z2607 u116 116),Z6018,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),Z3713,(R Z7491 u94 94),(R u68 Z171 68)⟩,⟨Z1135,Z4640,Z1135,Z1135⟩,⟨Z1969,(R (R Z5553 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u53 Z2757 53),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,Z7719,(R u65 Z421 65)⟩,⟨Z1310,(R (R Z5111 u29 29) u93 93),Z1310,Z1310⟩,⟨Z2160,Z5700,Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z6606,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4311,(R (R Z7850 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R u96 Z1425 96),Z5298,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2323,Z5793,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6910,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7279,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4542 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5473,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z6110 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z214 65),Z3752,(R (R Z7538 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1172,Z4683,Z1172,Z1172⟩,⟨Z2002,(R (R (R Z5569 u29 29) u48 48) u93 93),Z2002,Z2002⟩,⟨(R u117 Z2789 117),Z6406,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4142,(R Z7756 u94 94),(R u78 Z478 78)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2215,(R Z5727 u103 103),Z2215,Z2215⟩,⟨(R u57 Z2953 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4376 u29 29) u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1571,(R (R (R Z5333 u29 29) u48 48) u93 93),Z1571,Z1571⟩,⟨(R u78 Z2383 78),(R Z5822 u48 48),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R (R (R Z7397 u64 64) u116 116) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4570 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5521 u29 29) u93 93) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2691,Z6206,Z2691,Z2691⟩⟩,⟨⟨(R Z303 u15 15),Z3799,(R Z7594 u94 94),(R Z303 u15 15)⟩,⟨Z1212,Z4721,Z1212,Z1212⟩,⟨Z2076,(R (R Z5585 u29 29) u93 93),Z2076,Z2076⟩,⟨(R u117 Z2845 117),(R Z6486 u116 116),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4212 u103 103),(R (R Z7793 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1369,(R (R Z5223 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2239,(R Z5751 u103 103),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6725,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4395 u29 29) u48 48) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z5375 u48 48) u106 106),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2433,(R Z5843 u48 48),Z2433,Z2433⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R Z7454 u80 80),(R u4 Z155 4)⟩,⟨Z1093,Z4600,Z1093,Z1093⟩,⟨Z1942,(R (R (R Z5537 u29 29) u93 93) u103 103),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z6274,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3839,(R (R Z7659 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),Z5093,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z6534 u94 94),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4259 u29 29) u93 93),(R (R Z7822 u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1394,(R (R Z5261 u48 48) u103 103),Z1394,Z1394⟩,⟨Z2285,(R Z5774 u106 106),Z2285,Z2285⟩,⟨Z3052,Z6850,Z3052,Z3052⟩⟩,⟨⟨Z897,(R (R Z4416 u29 29) u93 93),Z897,Z897⟩,⟨Z1720,Z5408,Z1720,Z1720⟩,⟨(R (R Z2505 u80 80) u128 128),Z5867,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3413,(R (R Z7135 u94 94) u116 116),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z7211,(R u65 Z20 65)⟩,⟨Z956,Z4509,Z956,Z956⟩,⟨Z1789,(R Z5444 u106 106),Z1789,Z1789⟩,⟨Z2611,(R Z6042 u80 80),Z2611,Z2611⟩⟩,⟨⟨Z175,Z3722,Z7501,Z175⟩,⟨Z1150,(R Z4650 u48 48),Z1150,Z1150⟩,⟨Z1974,(R (R Z5557 u29 29) u93 93),Z1974,Z1974⟩,⟨(R u53 Z2761 53),Z6354,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,Z7727,(R u65 Z428 65)⟩,⟨Z1317,Z5129,Z1317,Z1317⟩,⟨Z2190,Z5704,Z2190,Z2190⟩,⟨(R u121 Z2941 121),Z6630,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4322,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1430,Z5308,Z1430,Z1430⟩,⟨Z2345,(R Z5800 u48 48),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6934 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3543,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4550 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5478,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6126,Z2671,Z2671⟩⟩,⟨⟨(R Z250 u14 14),Z3776,(R (R Z7556 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1177,Z4690,Z1177,Z1177⟩,⟨Z2034,(R (R Z5573 u29 29) u93 93),Z2034,Z2034⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4166,(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z515 u15 15)⟩,⟨Z1346,(R Z5177 u48 48),Z1346,Z1346⟩,⟨Z2222,(R Z5731 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6678,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R (R Z4381 u29 29) u93 93) u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5338 u29 29) u93 93),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u78 Z2390 78),Z5828,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3237,(R (R Z7015 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3608,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u4 Z143 4)⟩,⟨(R u117 Z1059 117),(R Z4576 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R (R (R Z5525 u29 29) u48 48) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),Z6218,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,Z3806,(R (R Z7617 u64 64) u128 128),Z334⟩,⟨(R u96 Z1219 96),Z4730,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2080 u103 103),(R (R Z5656 u48 48) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2865,(R (R Z6492 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z557 4),Z4234,(R Z7801 u116 116),(R u4 Z557 4)⟩,⟨Z1375,(R (R Z5227 u29 29) u93 93),Z1375,Z1375⟩,⟨Z2245,(R (R Z5761 u48 48) u106 106),Z2245,Z2245⟩,⟨(R u57 Z3014 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4400 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5381 u106 106),Z1659,Z1659⟩,⟨(R u79 Z2440 79),(R Z5849 u48 48),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3357,(R Z7077 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3675,(R Z7463 u80 80),(R u68 Z159 68)⟩,⟨Z1105,Z4608,Z1105,Z1105⟩,⟨Z1947,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1947,Z1947⟩,⟨(R u117 Z2744 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3859,(R (R Z7677 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R Z1282 u93 93),Z5098,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2140,Z5683,Z2140,Z2140⟩,⟨(R u57 Z2921 57),(R Z6558 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R Z4275 u106 106),(R (R Z7829 u64 64) u128 128),(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨Z1403,(R Z5269 u106 106),Z1403,Z1403⟩,⟨(R Z2291 u106 106),(R Z5779 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z6868 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z905,(R (R Z4420 u29 29) u93 93),Z905,Z905⟩,⟨Z1734,Z5414,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5872,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z7149,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7237 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z966,(R Z4518 u103 103),Z966,Z966⟩,⟨(R Z1813 u103 103),(R Z5455 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,Z6074,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z186 1),Z3729,Z7519,(R u1 Z186 1)⟩,⟨Z1156,(R Z4670 u48 48),Z1156,Z1156⟩,⟨Z1984,(R (R Z5561 u29 29) u93 93),Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z6377,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z440,Z3914,(R Z7735 u94 94),Z440⟩,⟨Z1330,(R Z5139 u103 103),Z1330,Z1330⟩,⟨Z2198,(R (R Z5715 u103 103) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2945 121),(R Z6646 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4330 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1435,Z5319,Z1435,Z1435⟩,⟨Z2353,Z5810,Z2353,Z2353⟩,⟨(R Z3181 u64 64),Z6953,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4556 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z5490 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6150,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z263 78),Z3784,(R (R Z7563 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1181,Z4698,Z1181,Z1181⟩,⟨(R Z2055 u48 48),(R (R Z5577 u29 29) u93 93),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2819 53),Z6438,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4182,Z7771,(R u79 Z526 79)⟩,⟨Z1353,Z5191,Z1353,Z1353⟩,⟨Z2228,(R (R Z5736 u48 48) u103 103),Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z6694 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4386 u29 29) u93 93),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5356 u48 48),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2412,Z5833,Z2412,Z2412⟩,⟨(R Z3261 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3625,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z147 4)⟩,⟨Z1077,(R Z4581 u106 106),Z1077,Z1077⟩,⟨Z1924,(R (R Z5529 u29 29) u93 93),Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,Z7627,(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),Z5069,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),(R Z5663 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),Z6506,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4238,(R Z7810 u116 116),(R u4 Z564 4)⟩,⟨Z1386,(R (R Z5231 u29 29) u93 93),Z1386,Z1386⟩,⟨(R Z2264 u48 48),(R Z5765 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3028 121),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z875,(R (R Z4406 u29 29) u93 93),Z875,Z875⟩,⟨(R u65 Z1692 65),(R Z5398 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z5858,Z2481,Z2481⟩,⟨Z3376,(R (R Z7106 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),(R Z4622 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1952,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R Z6306 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3866,(R (R (R Z7687 u64 64) u116 116) u128 128),(R u1 Z395 1)⟩,⟨Z1291,(R (R Z5103 u29 29) u93 93),Z1291,Z1291⟩,⟨Z2147,(R Z5689 u48 48),Z2147,Z2147⟩,⟨(R u57 Z2929 57),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4290,(R Z7838 u116 116),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1416 u32 32),Z5284,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2295,(R Z5783 u106 106),Z2295,Z2295⟩,⟨Z3094,(R (R Z6880 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z914,Z4478,Z914,Z914⟩,⟨Z1744,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R (R Z7162 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35790 ok35790)
