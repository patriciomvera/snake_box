import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31556 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 1026913085091496068) (lf 1144052852273938460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172895966150788) (lf 927853679464792140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705812644037) (lf 6493947546356924235790) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812062219) (lf 3539315) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1135020364117164076) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1026938370301657174) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 8191291198819703324692) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 1144040758250029158) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1035923578652721198) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1044959918455324698) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 1153018272636338212) (lf 16980549861) (lf 16980549861))) (node (node (lf 102265185853586) (lf 7516635164) (lf 102265185853586) (lf 102265185853586)) (node (lf 12685099188) (lf 1035941170838618166) (lf 12685099188) (lf 12685099188)) (node (lf 6107602973) (lf 140754334498910) (lf 6107602973) (lf 6107602973)) (node (lf 3211529) (lf 7674692312553558081592) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 9371873817837565493278) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 112157703012428) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999238) (lf 1153024868229808142) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 138546787385388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1135032458745249888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 6936804516513626652694) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 3624239132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1144013269854765108) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 140752723427366) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443449529) (lf 8560118003799113007142) (lf 16443449529) (lf 16443449529))) (node (node (lf 52228882915351) (lf 963882476215304220) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576148511) (lf 7516930102) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 8191029985643268849676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 1153029269363392572) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 95663551791148) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 113257214640206) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 6936669407425293664276) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 7516553223) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879694480) (lf 95663551856686) (lf 11879694480) (lf 11879694480)) (node (lf 8781650092566125297806) (lf 1144052852273938544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 8560289131788860375062) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7895918115861830975622) (lf 918829986595848220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 963869282746941492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962176198) (lf 855785090914435128) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056379) (lf 8560118009296671146032) (lf 2056379) (lf 2056379))) (node (node (lf 14966841503) (lf 1144027563506122780) (lf 14966841503) (lf 14966841503)) (node (lf 4228358201) (lf 918836584605384762) (lf 4228358201) (lf 4228358201)) (node (lf 69825364353055) (lf 7231916387398939181068) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211559) (lf 8560289153779092930622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 6040240172) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1144030862041153620) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1153018271562596372) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 102262098051079) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 927837186790375470) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 1022424877485293588) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056371) (lf 1153024869035114522) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 98962086723612) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 927843783054671926) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1022425980218163268) (lf 14564384981) (lf 14564384981)) (node (lf 141304358887615) (lf 7674728336952530599984) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1335331) (lf 7516930076) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1035930175722438714) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1153025967607234572) (lf 1859683) (lf 1859683)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 783713203023888414) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 954875277229064268) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 6789194530728616263694) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1135023662652096556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 125351037239386) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 1153043560330412052) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 86864371630108) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371972905825460846638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1022421580024102948) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 8191201135623248773156) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 927843783054671900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 116555749425206) (lf 1564735) (lf 1564735)) (node (lf 6510256205) (lf 6936615359831718608908) (lf 6510256205) (lf 6510256205)) (node (lf 3326217) (lf 7674701319752812838968) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 963857188119035934) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1144026463994773580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1153025967741452302) (lf 1908841) (lf 1908841))) (node (node (lf 112159850864772) (lf 2953019397) (lf 112159850864772) (lf 112159850864772)) (node (lf 1450033) (lf 1144040757645852716) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1144040757645852768) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 7010609507207108591638) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813060) (lf 116553870049308) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655833) (lf 9371783757939645825076) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 855780692867924016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 1153024869840420902) (lf 15638143161) (lf 15638143161))) (node (node (lf 34636696838159) (lf 1035940071326973980) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 7516979254) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 7010456379322219577356) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326229) (lf 1153035866433257532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1144009971319816236) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 9371981930616901648462) (lf 14027399367) (lf 14027399367)) (node (lf 1007725) (lf 1153006176934510612) (lf 1007725) (lf 1007725))) (node (node (lf 113811198697611) (lf 95666571755566) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 1144009971319881774) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 1022431474018287628) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 6789194537325686030362) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 95663551791132) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 98963563429940) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917328870719638) (lf 1022439173552586808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975724) (lf 7305757426680649449520) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122606218076303) (lf 116555749425180) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010416) (lf 927843785336537146) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 122609976598687) (lf 1153018271025725452) (lf 122609976598687) (lf 122609976598687)) (node (lf 3375405) (lf 1153035866970128452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 33538393350181) (lf 138546787041324) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 9371981933915436531796) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8560117993903508357140) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 1026937269984591879) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 954858784554647598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1022413882503069718) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 1153025968546758682) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14564139161) (lf 98963563118620) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 102261024309302) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 1044959921273897028) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 7674737344151785357360) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12013838499) (lf 126450683084828) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1026922976333529146) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1153035863212032012) (lf 1876195) (lf 1876195)) (lf 3277113)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 9371756724247253647390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 963882476886474828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 1144031961552699436) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 139646433230938) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 8560027923010472411158) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 918821190502694940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 9372080992216517935150) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 140752723410980) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 1153043561404153892) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378253) (lf 102261024309276) (lf 1946378253) (lf 1946378253)) (node (lf 8523341883) (lf 117654187327542) (lf 8523341883) (lf 8523341883)) (node (lf 6510190621) (lf 6789068428839538032652) (lf 6510190621) (lf 6510190621)) (node (lf 3260685) (lf 8191327247407931654200) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 86868935573534) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 963883576398102606) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1153035863346249742) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43433863667727) (lf 3624108039) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 7896017207143898185774) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1035953266137808996) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 7674701301061115166742) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 125351036813340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622761) (lf 918833287546896436) (lf 12416622761) (lf 12416622761)) (node (lf 122610110882003) (lf 1022431476434206768) (lf 122610110882003) (lf 122610110882003)) (node (lf 134155989614776) (lf 8191291208715307974694) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671579279) (lf 954876376337989660) (lf 10671579279) (lf 10671579279)) (node (lf 105015911243935) (lf 1135032458745249846) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701855) (lf 1153006176397639692) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 1153049060572987452) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3391845) (lf 598023) (lf 598023)) (node (lf 3154485291) (lf 963869282075574316) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 116554675732564) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 8560027921910960783380) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 1144009971924451374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1022421578547707918) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 8191147086930162090010) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1135002771930857500) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 1135006070466150452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348761) (lf 1022424880169648188) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054703804) (lf 8560136023695180660784) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122608365592719) (lf 117654187327516) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021652528) (lf 954865382027067450) (lf 175926021652528) (lf 175926021652528)) (node (lf 122609909481630) (lf 1153022669072302092) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408175) (lf 1153043563685855302) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646737) (lf 3457393) (lf 1646737) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 102261024309292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 117655261102166) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 8191201126827155750932) (lf 2056363) (lf 2056363))) (node (node (lf 1450129) (lf 125351037239303) (lf 1450129) (lf 1450129)) (node (lf 103915996995749) (lf 963865983809404974) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 1022435872735952918) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1153043560733065242) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 112155286749212) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 112156226453558) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1022439174492110918) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249059068) (lf 8560226095687728234544) (lf 17249059068) (lf 17249059068))) (node (node (lf 1351717) (lf 125351842578460) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1144016568389992506) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 6124985643284297842702) (lf 1876069) (lf 1876069)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 7600896314765679738910) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 1135019264605634636) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 1153022669206519822) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 138546787336236) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784527) (lf 138546787516506) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 7010555464011580047382) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 1134993975837704220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 1026919677798301748) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 1022421580158320678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985321) (lf 8560081975002093977638) (lf 17248985321) (lf 17248985321))) (node (node (lf 4093878285) (lf 1135009369000722460) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 1144031961552699446) (lf 4228243487) (lf 4228243487)) (node (lf 8389304349) (lf 8559955859918876213260) (lf 8389304349) (lf 8389304349)) (node (lf 3244303) (lf 7305766440476973973564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 810743593928343596) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 113257214591054) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 1153043559927758862) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590043142) (lf 9060614172) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703085) (lf 9297969756748374245422) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 9372081021903331885156) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 8191246163922941165590) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 139646432804892) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 9298086853637220974644) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881943) (lf 140749300326448) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007707) (lf 6936804530807277813808) (lf 1007707) (lf 1007707))) (node (node (lf 12819095703) (lf 1026933971449659420) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 138546787516470) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451407) (lf 7010510422517748121612) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 8560226103384309628990) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 3959775267) (lf 98963563118636) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 1026937269984690260) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 6936768486617095995412) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 1144013270459334708) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 918829989012013102) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553901283135817486237712) (lf 140754333843470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 7674674281662374150170) (lf 2007251) (lf 2007251))) (node (node (lf 1253527) (lf 918833285130780700) (lf 1253527) (lf 1253527)) (node (lf 1548349) (lf 1035926877858742324) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 140754334220348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902398014) (lf 7969849220534656024624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1294488) (lf 1144031961552699420) (lf 1294488) (lf 1294488)) (node (lf 97322144410151951708749891) (lf 963872580879171642) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338129) (lf 1153024868095590412) (lf 6510338129) (lf 6510338129)) (lf 3424565))) (node (node (node (lf 7379454317793767374980) (lf 3359091) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 112156226453548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448781) (lf 1035945568885276758) (lf 5436448781) (lf 5436448781)) (node (lf 7584194661) (lf 7969849205141493235732) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 1144039658604183652) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 95665028546606) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1022408385213284378) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 7010555471708161441828) (lf 2072821) (lf 2072821))) (node (node (lf 85232590831888008332066826) (lf 6040240156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 1144026463994478646) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389402715) (lf 140752723771472) (lf 8389402715) (lf 8389402715)) (node (lf 3514795) (lf 8560289146082511536176) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 1135033558256893980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 1135009369001164858) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598382910851810972958756) (lf 6936651389728249266190) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 86867861405726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167501956) (lf 927853679867445324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 134705812644005) (lf 7010456380421731205134) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885902347) (lf 3252619) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994319) (lf 116554273030188) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1035945569556414550) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 1153035863748902932) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 138546787516421) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 95665028595758) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 140754333941786) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 7674674287159932289060) (lf 16980549845) (lf 16980549845))) (node (node (lf 102265185853578) (lf 138546787041308) (lf 102265185853578) (lf 102265185853578)) (node (lf 138551150198964) (lf 1135020364117164086) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389353549) (lf 140753059471464) (lf 8389353549) (lf 8389353549)) (node (lf 3227913) (lf 8191201146618365050936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 954849988461625374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1135019264605683788) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999206) (lf 7674701296663068655630) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 79174300680324) (lf 3539327) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959783715651726) (lf 139646433230892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 1144039658134208608) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 7674674279463350894614) (lf 8523735119) (lf 8523735119))) (node (node (lf 954846693886673028) (lf 102258474057756) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655861) (lf 7600896326860307644468) (lf 3825655861) (lf 3825655861)) (node (lf 52232775720983) (lf 1022418282294476848) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248887001) (lf 7010609516003201613862) (lf 17248887001) (lf 17248887001))) (node (node (lf 34636696870927) (lf 112156226453532) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 138546787336246) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 6493947545257412608012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 8191246184813662093372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 95663954444332) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1135020364117311566) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 7674539170375017906196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198713999) (lf 139646903238700) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318457376912) (lf 95663954509870) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125265038) (lf 127558583541864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 1153043560464629782) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 927837185984806940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 9298122882434240004148) (lf 105016045559987) (lf 105016045559987)) (node (lf 999917878962176150) (lf 1022421581366280248) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072701) (lf 1153022671488221232) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 116554273030172) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358193) (lf 918836585008037946) (lf 4228358193) (lf 4228358193)) (node (lf 105784551419033653416149022) (lf 7674638245168773726220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 1153043563148984382) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3359083) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 6442893356) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 1026937270790029396) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 6936804515414115024916) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 112157702848519) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 927837187193028654) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199888) (lf 1022435872601735188) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 7674701303260138422298) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 98962489376796) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 954865381221548086) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 1022431477776384068) (lf 14564384969) (lf 14564384969)) (node (lf 141304358756543) (lf 7969876242132420296752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2617548835) (lf 138546787336220) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 102262098313274) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8191237151226128269324) (lf 827491) (lf 827491)) (lf 3522871)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 9371729702649489375262) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 954875277631717452) (lf 56630687899719) (lf 56630687899719)) (node (lf 8707908163813707907236) (lf 6936768483318561112078) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1144030862041055276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697804) (lf 126450683084890) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 1153049057888632852) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 810734797835190300) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1035923579323858990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 1022424878559035428) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 1153024869706203172) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025429) (lf 954865381221548060) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 1135023662652096566) (lf 4228341815) (lf 4228341815)) (node (lf 8389402709) (lf 7010402336126691033100) (lf 8389402709) (lf 8389402709)) (node (lf 3178765) (lf 7969849224932702535736) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 86867861782558) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 954876376740692046) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 1153029266276384782) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1171471) (lf 2953019399) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 138546787516460) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858267791) (lf 138546787516512) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7674692293861860409366) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 117653515894812) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 7600977391653600460852) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1022421580829409328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753864818904) (lf 7674701309857208188966) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 52228882882575) (lf 112157702848540) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672815) (lf 138546787385398) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 7674539165976971395084) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 1153040264479834172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 837768490630152236) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1135020364117442638) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 6493992585651732906004) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 963865986829303854) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959857203) (lf 837765194242801710) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 1044959917515800588) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 6936768489915630878746) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 95663954444316) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 1135006070466101300) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 7674692308155511570480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592731) (lf 1135023662652096540) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969646010416) (lf 9298086856935755857978) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140202699579551) (lf 6936804511016068513804) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391789) (lf 8560262135479863541828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 139646432886828) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1135023662652325972) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1153022669609173012) (lf 1859787) (lf 1859787))) (node (node (lf 1187981) (lf 1135023662652096519) (lf 1187981) (lf 1187981)) (node (lf 103916265447603) (lf 954858784957300782) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 1022420479572934678) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8191291202118238208026) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1135006070465789980) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 102262098051126) (lf 68723570860061) (lf 68723570860061)) (node (lf 977398781112287384) (lf 140752723673156) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099197104318) (lf 8560181059691454447664) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476983971) (lf 7516979228) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1035930175722487866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 8191327223218675843084) (lf 1892579) (lf 1892579)) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 927828389891850270) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 963882477960216652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8560081961807954444302) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 6443188268) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139599) (lf 125351842578522) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 86867458637852) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 837768490630168628) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098997070630109380) (lf 1022413883576811558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 6789194543922755797030) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093878299) (lf 1026922976333217820) (lf 4093878299) (lf 4093878299)) (node (lf 4228309039) (lf 1035945568885194806) (lf 4228309039) (lf 4228309039)) (node (lf 8389402653) (lf 6936642381429482881036) (lf 8389402653) (lf 8389402653)) (node (lf 3326221) (lf 8560289150480558047288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1134993975838244894) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 963883577471844430) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 8191327224318187470862) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81604190059559036492267526) (lf 9060483100) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703087) (lf 810743596478529582) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 9371981942711529554020) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7969849206241004863510) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517438318590189256710) (lf 126450682658844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 927840485325258804) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 1022435874480783408) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753059381432) (lf 8191327237512327004198) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12819095707) (lf 963883575726948380) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 1144039658134208566) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 6936714439023520940044) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 7674728344649111994430) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3424613) (lf 204817) (lf 204817)) (node (lf 3020251171) (lf 98962086723628) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 116555749474388) (lf 15638012101) (lf 15638012101)) (node (lf 1007659) (lf 6936723450620822208532) (lf 1007659) (lf 1007659))) (node (node (lf 7600842271574581174406) (lf 954862082686615559) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148170899) (lf 7600977388355065577518) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1022424877082640398) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 1153018271965249562) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1144009971319816220) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 1144013269855109172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332425) (lf 1022431477239513148) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 1153024870511509552) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 1035945568885194780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175925887434800) (lf 954865383100809274) (lf 175925887434800) (lf 175925887434800)) (node (lf 139652943757470) (lf 7010609501709550452748) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440943) (lf 1153043564356943952) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 102262098051116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1135024762163773526) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 8560136008302017871892) (lf 1663147) (lf 1663147))) (node (node (lf 1712273) (lf 138547525812320) (lf 1712273) (lf 1712273)) (node (lf 103915996995733) (lf 963865984212058158) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916739) (lf 1022439171270885398) (lf 14295916739) (lf 14295916739)) (node (lf 7852564565) (lf 1153049058291286042) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738740763) (lf 113254932594716) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 112156629106742) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825607806998102042) (lf 140752723689542) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 1153035865627951152) (lf 3162371) (lf 3162371))) (node (node (lf 55528357404707) (lf 1135032458745249820) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182403) (lf 1026922977138868282) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 6493920524759159963662) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 837756398552432670) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 1144026463994593356) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 7010609502809062080526) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 139646433181740) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 139646433362010) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584210991) (lf 7674638250666331865110) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 1144001175226662940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 1035926877187260468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 1022424878693253158) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985305) (lf 1153018272770555942) (lf 17248985305) (lf 17248985305))) (node (node (lf 1302559) (lf 1144016568389681180) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 6443188278) (lf 8523341871) (lf 8523341871)) (node (lf 8389238813) (lf 1153002877862707212) (lf 8389238813) (lf 8389238813)) (node (lf 3260687) (lf 7674701321951836094524) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 918829986595848236) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1135020364117262414) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 1153049057485979662) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723245044522893318) (lf 86868935032839) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703057) (lf 9371756733043346669614) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1135033558256975974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 8191291199919214952470) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118208171548823) (lf 810743593928343580) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 954862083089530932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 140752723509296) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 7010591507102250238000) (lf 1007675) (lf 1007675))) (node (node (lf 14966579351) (lf 1035941170838618140) (lf 14966579351) (lf 14966579351)) (node (lf 139650796044462) (lf 139646433361974) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909873183) (lf 6789194529629104635916) (lf 52232909873183) (lf 52232909873183)) (node (lf 3277083) (lf 1153035866567475262) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 1135006070465789996) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1035944469373648980) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 7010555462912068419604) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 7516635143) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 1022401787740766228) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 7010609509406131847194) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 927840484519739420) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 9298194940028278063156) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438467608) (lf 1022424880303865918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544365527102) (lf 8191210149419573297200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1294480) (lf 6443188252) (lf 1294480) (lf 1294480)) (node (lf 13356277955) (lf 963872581281824826) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 7674701295563557027852) (lf 53332690018385) (lf 53332690018385)) (lf 3473717))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 112156629106732) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 117655261151318) (lf 5167947789) (lf 5167947789)) (node (lf 8389533805) (lf 8191210134026410508308) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 1144039658738401380) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1135002771931217966) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1022418280818081818) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7674638258362913259556) (lf 2007269) (lf 2007269))) (node (node (lf 102815008776339) (lf 6442893340) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 113255738097718) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305309) (lf 1022439175700070488) (lf 6510305309) (lf 6510305309)) (node (lf 3547567) (lf 1153043562209460272) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 1144040757645852700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 1144016568390123578) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 8191029986742780477454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3359043) (lf 155655) (lf 155655)) (node (lf 1026919682161262724) (lf 1144001175226777630) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 9371873843126332932172) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1153011674090078222) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 116554675683372) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697860) (lf 1135024762163953750) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693613) (lf 8560262109091584475156) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 138546787516423) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1135002771931267118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1022413883442593828) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549813) (lf 7010609514903689986084) (lf 16980549813) (lf 16980549813))) (node (node (lf 102264984453258) (lf 139646432886812) (lf 102264984453258) (lf 102264984453258)) (node (lf 16912982202) (lf 116554273030198) (lf 16912982202) (lf 16912982202)) (node (lf 6107537437) (lf 6124958620587021942796) (lf 6107537437) (lf 6107537437)) (node (lf 3260681) (lf 8560136028093227171896) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 954849988864278558) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1144026463994642508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 7969849201842958352398) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 918813498284261508) (lf 116557158711303) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 1144039658134208556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 126451354222688) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 8191183113528157863958) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 112155286667292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 837768493180338228) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 1022420481317765168) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 7674692302657953431590) (lf 17248886969) (lf 17248886969))) (node (node (lf 52228882915343) (lf 112156629106716) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576082975) (lf 139646433181750) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701915) (lf 6789095450437302304780) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 1153030368875036732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3244383) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 95665028186156) (lf 12416524453) (lf 12416524453)) (node (lf 99135754527527676485877828) (lf 1144027563506270286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 909421) (lf 8191048004439824875540) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 139647037456428) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879645328) (lf 95665028251694) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092016033906830) (lf 1022418279878557708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 6936714446720102334490) (lf 958563) (lf 958563))) (node (node (lf 963857191877664902) (lf 954858784151683100) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559963) (lf 9371909858729212428340) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 1022424879901212728) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 7010609521500759752752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122606218076311) (lf 116554675683356) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228325425) (lf 918836586081779770) (lf 4228325425) (lf 4228325425)) (node (lf 105785658228184424664121374) (lf 8191147079233580695564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 1153049060707205182) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3391851) (lf 1384583) (lf 1384583)) (node (lf 837765199679471754) (lf 126450682740780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893214411) (lf 9371972926716181774420) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 7010591491709087449108) (lf 2056431) (lf 2056431))) (node (node (lf 1187983) (lf 113257214492679) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593337380) (lf 9298086850338686091310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791167120) (lf 1044959918052671508) (lf 114912791167120) (lf 114912791167120)) (node (lf 1859763) (lf 7969849208440028119066) (lf 1859763) (lf 1859763))) (node (node (lf 1515673) (lf 1026919677798285340) (lf 1515673) (lf 1515673)) (node (lf 68723570860085) (lf 963872580610506806) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384921) (lf 1022435875822960708) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118554334) (lf 8560172052492199690288) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 11208532131) (lf 139646433181724) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1135009369000984634) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1153029266142167052) (lf 843875) (lf 843875)) (lf 3178809)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 7600869293167915466782) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 9298113888429124780108) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003056068993060733092) (lf 7010555459613533536270) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 117653784674348) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062962225558880396) (lf 7516979290) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484325) (lf 8191048005539336503318) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 86865042718748) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1135002771931398190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 1022431475628900388) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 7674701308757696561188) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378261) (lf 963872580610506780) (lf 1946378261) (lf 1946378261)) (node (lf 4228341807) (lf 1144030862041055286) (lf 4228341807) (lf 4228341807)) (node (lf 6510256157) (lf 1152999579327774732) (lf 6510256157) (lf 6510256157)) (node (lf 3195149) (lf 1153025970560024632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 86868935524382) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 954876377143345230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 1153030365788028942) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 25840603766799) (lf 98959536390149) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 139646433361964) (lf 3288719405) (lf 3288719405)) (node (lf 131406606508239) (lf 139646433362016) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911023) (lf 8191201127926667378710) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 6040158236) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 918833286070501428) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 1022424879364341808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753864818872) (lf 7969849215037097885734) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 52231030431767) (lf 1135019264605519900) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216672799) (lf 139646433230902) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001951) (lf 8191048000041778364428) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 8560289152679581302844) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 918833285130780716) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1144027563506401358) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 6936714443421567451156) (lf 909387) (lf 909387))) (node (node (lf 6420178585566483398790) (lf 95665028186119) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 837765194645454894) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 140754333827084) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 7010555466210603302938) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 1026916379263352860) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 1144013269855060020) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 1022421581634715708) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 7969840213335401267248) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014031999119) (lf 1144030862041055260) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926021685304) (lf 9371873833230728282170) (lf 175926021685304) (lf 175926021685304)) (node (lf 140202699514015) (lf 7674674273965792755724) (lf 140202699514015) (lf 140202699514015)) (node (lf 3457325) (lf 1153049061109858372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253521) (lf 3408241) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 927843783054671916) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 1144030862041284692) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 7010609506107596963860) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 117656804606038) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 954858786031042606) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 1022424877619511318) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 1153035864151556122) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 1144013269854748700) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 1135009369000722486) (lf 4094074925) (lf 4094074925)) (node (lf 6376087579) (lf 1022431477910601798) (lf 6376087579) (lf 6376087579)) (node (lf 1148555359906676926) (lf 1153030368069730352) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013854883) (lf 138546787385372) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 102262098362426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 1153043559793541132) (lf 1859779) (lf 1859779)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 127004935774371) (lf 86867861487646) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821732469624815622) (lf 112156629221452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1153018271159943182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 125351037190188) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 1144039658134208602) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 8191102048734865047574) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801187861) (lf 86867861291036) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 98962086740020) (lf 31339772698647) (lf 31339772698647)) (node (lf 972894631594852500) (lf 1022418281623388198) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 6936768496512700645414) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329101) (lf 1035930175722176540) (lf 1946329101) (lf 1946329101)) (node (lf 4228309023) (lf 117655261069366) (lf 4228309023) (lf 4228309023)) (node (lf 8389304397) (lf 7674512144379207122956) (lf 8389304397) (lf 8389304397)) (node (lf 3162383) (lf 1153043562746331192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3342681) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 1144001175227203614) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9371909873022863589454) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 1153040261392826382) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370651179753903570950) (lf 7516422149) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288703017) (lf 8486313017503677579310) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 1135032458745348196) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129454063665) (lf 8191210135125922136086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 7516553244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 927840485727911988) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748119) (lf 1022439173015715888) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 8560289140584953397286) (lf 1024123) (lf 1024123))) (node (node (lf 14966579355) (lf 113255738097692) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866527) (lf 1135033558256894006) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 7674584201973245181964) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 8191246185913173721150) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3457381) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 98962489376812) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 1135023662652145748) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 7010510426915794632724) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 1026919677798285319) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 918829987535618094) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 1022439170734014478) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 6936804518712649908250) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 98959670804508) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 1026919678603984948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287332377) (lf 1130517868296405052) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529118) (lf 7305766433879904206896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10604445840) (lf 117655261069340) (lf 10604445840) (lf 10604445840)) (node (lf 1597507) (lf 9298113878533520130106) (lf 1597507) (lf 1597507)) (node (lf 139652943691934) (lf 7674692288364302270476) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457327) (lf 1153043564893814872) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646745) (lf 3506545) (lf 1646745) (lf 1646745)) (node (lf 90673421184014633310388236) (lf 1135009369000722476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448837) (lf 1144031961552732246) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023323630321834) (lf 1153024868632461332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 139647037456480) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 963865985285799982) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 6789194542823244169252) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 116553870131228) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107757) (lf 112157702848566) (lf 8389107757) (lf 8389107757)) (node (lf 6510305365) (lf 1022439175163199568) (lf 6510305365) (lf 6510305365)) (node (lf 3195139) (lf 8191327243009885143088) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 1144039658134208540) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747322053) (lf 9298185936127558189114) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 7010429358823966933006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9371783745845017919518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 1026932871938179148) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 7674692289463813898254) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 125351037239340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 1144052852273938522) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 8191147084731138834454) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 95660598984732) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 98963563135028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070629994644) (lf 1022431475763118118) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443580633) (lf 6936804525309719674918) (lf 16443580633) (lf 16443580633))) (node (node (lf 17044242358287) (lf 927853678659469340) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 125351037190198) (lf 8523341855) (lf 8523341855)) (node (lf 12839366270349736509468) (lf 6493929530858903093260) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326223) (lf 8191210156016643063868) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 927837185984806956) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1144027563506221134) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 6493947549655459119124) (lf 15638257833) (lf 15638257833))) (node (node (lf 96216999387275) (lf 112155286667271) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457376912) (lf 837765192095285294) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 1144040757645934694) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 1153035863883120662) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118208171532435) (lf 95661135872028) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 954862083492184116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 140754334122032) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 7674674293757002055728) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 113257214492700) (lf 12819095695) (lf 12819095695)) (node (lf 139650796044446) (lf 1144052852273938486) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451359) (lf 6936768482219049484300) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 8191327250706466537534) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 1144013269854748716) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 116555749523540) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 7674638249566820237332) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 139646903238710) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 7822347324439237607470) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199944) (lf 1022413882368851988) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056419) (lf 7674692296060883664922) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 954862082686615580) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 9371981916323250487348) (lf 4094124077) (lf 4094124077)) (node (lf 12691792317210304249880) (lf 1022439173955239998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 115457101795695841518534718) (lf 8560145030894435418160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10604445840) (lf 125351037190172) (lf 10604445840) (lf 10604445840)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 6510288977) (lf 7969849200743446724620) (lf 6510288977) (lf 6510288977)) (lf 3408183))) (node (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 112157702848556) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1135024762163822678) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1153025968144105492) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812127763) (lf 126451354222599) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 1144009971320176686) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385285) (lf 1022421579353014298) (lf 5973385285) (lf 5973385285)) (node (lf 2007253) (lf 8191147092427720228900) (lf 2007253) (lf 2007253))) (node (node (lf 102815008776331) (lf 125351036895260) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570810909) (lf 113256140750902) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107603021) (lf 1044959922616074328) (lf 6107603021) (lf 6107603021)) (node (lf 3383707) (lf 1153049059767681072) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 138546787516444) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 1153003977508569102) (lf 130307766132933) (lf 130307766132933)) (lf 3408193))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 1026919682362613892) (lf 7600842271570151194654) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 56629748359235) (lf 7896161338824648720460) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041039229124) (lf 1153012773601722382) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 116555749425196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936861435992506508) (lf 1144031961552912470) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501005) (lf 8560289130689348747284) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 139646433361927) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1144009971320225838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 1022418281489170468) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 7674692301558441803812) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 918836583665713180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16912982196) (lf 116554675683382) (lf 16912982196) (lf 16912982196)) (node (lf 8389353501) (lf 6493893502061884063756) (lf 8389353501) (lf 8389353501)) (node (lf 3293449) (lf 1153024871048380472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 9371900839435329765406) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1135019264605814860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 8191210130727875624974) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112159649513604) (lf 8926396423) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781505959233624260750) (lf 126451354222636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945543) (lf 1135033558256894048) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 1153022669743390742) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087049461892) (lf 113254932512796) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655849) (lf 837768494254080052) (lf 3825655849) (lf 3825655849)) (node (lf 52232641372183) (lf 1130506872374657072) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248755897) (lf 8191201136722760400934) (lf 17248755897) (lf 17248755897))) (node (node (lf 52231030431771) (lf 1026932871938015260) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705583) (lf 125351037239350) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034719) (lf 6936669403027247153164) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293461) (lf 8191291220809935880252) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3277151) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 1135002771930857516) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 9298194954321929224270) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 8559982885914686996500) (lf 893027) (lf 893027))) (node (node (lf 113810124955787) (lf 95666437537838) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 1135002771930923054) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7010510430214329516058) (lf 958547) (lf 958547))) (node (node (lf 963857191810515078) (lf 963865983540641820) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399648939) (lf 98962489688116) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917878962077846) (lf 1022425979412856888) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 141304224653501) (lf 7231970450385677025328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014032031887) (lf 1035944469373550620) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 927843784262795322) (lf 4094107697) (lf 4094107697)) (node (lf 140202699579599) (lf 8560081960708442816524) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 8191291225207982391364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 33538124898341) (lf 7516635180) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980291) (lf 1035944470044786772) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 7674674278363839266836) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 116557293027412) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 9371873826633658515502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912656949392) (lf 1022401787874983958) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 8191210137324945391642) (lf 1728691) (lf 1728691))) (node (node (lf 1777817) (lf 1035926877187244060) (lf 1777817) (lf 1777817)) (node (lf 33539064438813) (lf 102260621656118) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564368585) (lf 1022439174357893188) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118554302) (lf 1153029268558086192) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11476967587) (lf 125351037239324) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1144016568389943354) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 8191291194421656813580) (lf 811075) (lf 811075)) (lf 3211577)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 810734800788160542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 963882476483821644) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 7674638246268285353998) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 117654187327532) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027648652) (lf 138546787385434) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676941) (lf 8191093041535610290198) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 837756396002066460) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 1144009971320356910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 1044959919126413348) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800663) (lf 1153025969217847332) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025421) (lf 102260621656092) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 117653784674358) (lf 4228341791) (lf 4228341791)) (node (lf 8389402701) (lf 6493920523659648335884) (lf 8389402701) (lf 8389402701)) (node (lf 3244301) (lf 8191291218610912624696) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1134993975838195742) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 963883575995449422) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 8191291195521168441358) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43432789811215) (lf 98959536390151) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688749) (lf 7600869301964008489006) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609573945487) (lf 1144052852273938528) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 1153024868766679062) (lf 17114718415) (lf 17114718415))) (node (node (lf 47832447049751) (lf 6442811420) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511025036863824265240) (lf 918833286473154612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038389123694614) (lf 936845486160740400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753864687800) (lf 1153025969352065062) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10671579287) (lf 1144026463994478620) (lf 10671579287) (lf 10671579287)) (node (lf 69823216607263) (lf 125351842578486) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701903) (lf 8559982881516640485388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 1153043563014766652) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 927840484519739436) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 963886874932985940) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7674584206371291693076) (lf 909355) (lf 909355))) (node (node (lf 7600770206283894702214) (lf 1144009971790233646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 9297996778346138517550) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 1022420479036063758) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 7674638252865355120666) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 95665028186140) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 98963563479092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348809) (lf 1130507972691607612) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606910140) (lf 8191201142220318539824) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122606218043535) (lf 117653784674332) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926021685296) (lf 954865381624414266) (lf 175926021685296) (lf 175926021685296)) (node (lf 139652943757518) (lf 8191183108030599725068) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359023) (lf 1153035867104346182) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384593) (lf 3441009) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 102260621656108) (lf 33538124849165) (lf 33538124849165)) (node (lf 927853687049044106) (lf 117654187360342) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056395) (lf 7674692292762348781588) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 117655261069319) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 9298113871936450363438) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 1022425977131155478) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 8191327230915257237530) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 102258474139676) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 1144016568389681206) (lf 4094074909) (lf 4094074909)) (node (lf 6107586587) (lf 1022435875957178438) (lf 6107586587) (lf 6107586587)) (node (lf 17249067261) (lf 8191291214212866113584) (lf 17249067261) (lf 17249067261))) (node (node (lf 8338730055520019054755) (lf 139646433230876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1135009369001033786) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 1153049057351761932) (lf 1859747) (lf 1859747)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 1144001175226859550) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 112157702963276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 7674674275065304383502) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7516930092) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 126451354222682) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 6936768487716607623190) (lf 8523751535) (lf 8523751535))) (node (node (lf 83417800140907063963435012) (lf 86868935032860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 98962489393204) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 1022420480646676518) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986667575) (lf 7010555472807673069606) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093878293) (lf 102262098051100) (lf 4093878293) (lf 4093878293)) (node (lf 8523341879) (lf 1135024762163740726) (lf 8523341879) (lf 8523341879)) (node (lf 5704884253) (lf 8191020978444014092300) (lf 5704884253) (lf 5704884253)) (node (lf 3211535) (lf 7231979464182001549372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 9371972897029367824414) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 113256140849230) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960214593576) (lf 8560289127390813863950) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81605370723237347941498886) (lf 7516422151) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 810743597954924590) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 1144039658134306916) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 8191237156723686408214) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546408279848181766) (lf 138546786959388) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 927840486801653812) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 1044959919931719728) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 1153043561538371622) (lf 1040507) (lf 1040507))) (node (node (lf 10671546511) (lf 113256140750876) (lf 10671546511) (lf 10671546511)) (node (lf 140200551768223) (lf 1144040757645852726) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938719) (lf 8191093036038052151308) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162395) (lf 8191291221909447508030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 1035926877187244076) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1144030862041104468) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 6789194534027151147028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 1144013270325116980) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 918829987938271278) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 140752723230734) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 7010591495007622332442) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 837768490630152220) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9371972909123995729972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 1044959920737026108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 7674701315354766327856) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10604445840) (lf 1135024762163740700) (lf 10604445840) (lf 10604445840)) (node (lf 4765294659) (lf 9371900854828492554298) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 8191201122429109239820) (lf 6510338137) (lf 6510338137)) (node (lf 3522863) (lf 1153049062854688862) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646761) (lf 3539313) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1144016568389681196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 1026938369496318038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7674701299961603538964) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 125351842578439) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 95663954804782) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1022407285701640218) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 6936768495413189017636) (lf 7852433461) (lf 7852433461))) (node (node (lf 85231410240267290920763402) (lf 117653515976732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8389107741) (lf 1135019264605519926) (lf 8389107741) (lf 8389107741)) (node (lf 6510305357) (lf 1044959922079203408) (lf 6510305357) (lf 6510305357)) (node (lf 3416479) (lf 1153040263674527792) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 126451354222620) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 9371972912422530613306) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1153002877996924942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 8486430102297896402974) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1035940071327137868) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 8191201123528620867598) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 7516979244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 125351842578528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 1153018271696814102) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136316053) (lf 98959536521244) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 1135006070465806388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022439172344627238) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 7674674288259443916838) (lf 16443580601) (lf 16443580601))) (node (node (lf 34636696870935) (lf 954875276826345500) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148527) (lf 126450683035702) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 6936651388628737638412) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 1153025970828460092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3490139) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 954858784151683116) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1035941170838765646) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 6789095454835348815892) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938927759) (lf 125351036813319) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879694504) (lf 927837185984872494) (lf 11879694504) (lf 11879694504)) (node (lf 8781587041621250719886) (lf 9372081023002843512934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 8191327228716233981974) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711652314142883974) (lf 837765192095219740) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 963869282344288308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 1022420481854636088) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 8191183127821809025072) (lf 2089211) (lf 2089211))) (node (node (lf 14966579343) (lf 1135020364117164060) (lf 14966579343) (lf 14966579343)) (node (lf 139650795946142) (lf 7600977394952135344186) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418639) (lf 7010555458514021908492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 1153040264614051902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 113254932594732) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1135023662652194900) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 8191147083631627206676) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 139647037456438) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 7896134300734210031662) (lf 33538930286613) (lf 33538930286613)) (node (lf 941365585509941392) (lf 1022421578950361108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 8191201130125690634266) (lf 2056403) (lf 2056403))) (node (node (lf 1253525) (lf 963869282075574300) (lf 1253525) (lf 1253525)) (node (lf 4094124061) (lf 1144013269855240244) (lf 4094124061) (lf 4094124061)) (node (lf 119311441764553) (lf 1044959920871243838) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358887647) (lf 1153025970023153712) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1245328) (lf 126450683035676) (lf 1245328) (lf 1245328)) (node (lf 14161584323) (lf 102261024571450) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 8191210129628363997196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567))) (node (node (node (lf 1812045835) (lf 3473779) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 113256140750892) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 1144031961552781398) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 8560172037099036901396) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 1144040758115811430) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1026916379263762478) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385237) (lf 1022424877887946778) (lf 5973385237) (lf 5973385237)) (node (lf 2007221) (lf 8560081973902582349860) (lf 2007221) (lf 2007221))) (node (node (lf 86871821664394) (lf 126450682740764) (lf 86871821664394) (lf 86871821664394)) (node (lf 139100906021045) (lf 1026933971449659446) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389353557) (lf 1044959923018727518) (lf 8389353557) (lf 8389353557)) (node (lf 3178761) (lf 7010609525898806263864) (lf 3178761) (lf 3178761))) (node (node (lf 810740302977712260) (lf 139646433361948) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412670170696942895236) (lf 7896134317226884448332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 6125012664882062114830) (lf 130307766132901) (lf 130307766132901)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p31556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fbe12b8fee912f1d148338896903f21cc40f514b8b6a1d528a4c8951ff60f2a854c73521521d128a3c5330dd1450e0fb9142a28b01ac03481dea2871a142f186f506da0b2419185f705ca215642a88730fb50f2689e83c8a28309541ae90e4a2770ab489d488185920c8c18d480190021b544018880a27f1f543f95015a02a1b523e7c8990f9d44b6896805e851f0a3c14a8356a27b40343fd513b84a20a1a42dc85b110a207289cc5610a8144de4398854a26b1a7430a478391061e0c02f5107a20e017a899c853110a2242148c291043944c641687ab910e1eaa88ac165222921ee447887b0da91e8644487a0a25f10ec2ae512d8f1a1e02605c5790b0615fc605512b81f204ca893cd810e7e449c61ad12b0b42168c2d28c34a25744ac62285b318fd44ae2da85b91861449e39f9127192244a661b85bf18dd449e39f8c2f224b31d42d48c3c985f16ac2d78c2e981b44946068c230afa317a606c5750aee3032892cc8f1832162462a502b8e7e40aa891c15d027d4486657911f991e16d463e511d863a22743efc8850fbd446e37a887d910a21f436a4795910e1e5288cc85d0fe51e36444878ca22f059c88ac0f100f1444e0798078a2231fbc3ee510f82ca443607981de8f0b017c3c28832a20f441c3c1510b81e244260b281de906320c4883c8831049441602382a6a20723e447d8078a20303a403c50ff9fc60f2a0c1c16900f106060c1801f0301401e352870f200d43f60a681550a55147619f87f70ae5145628a86d90a3943ee07981dd00ea139287cc2d705aa426a851c73f0d62428a3fbc7f71006210287bc73f0d521d9a87ac73b07462132879c0f103b920a64428828a1e3213c41050ef90061fda876c4550a8d43ae3f0885d90e62172836c73b074641b2874c2ad0511225e44b87ed0eaf1cdc3ab86cf0675439e806888aa1cb1cec1c5906ca1c703d42738077058943860da81d8a10319fc840506f8bca41ba86fc70d0d3a1d5286ec40f0c29436e31586b8a1b30dd486bc2ad079d435623284848f6f221c3db50d38f0a017a3f5c8490fd51df63be87c890cf1a5c3aa465790ce195a446c7350e1e1d623bbc7771119434626586bca19f097433a50cd81961302865c3f9090942b68568828a1931b6c3738516a18f1d041d986b10ed920de44c88368eb71cdc3ad50c580e2430e03a81d6a1830ecc15f50bf8d461d6a800c741200142f61e790bb911a223c3fe484d8e221d623bcc779109942e634b87110ea942de3818516a16b063c6ef50b389e613d401542c18e820ed43b642bf858201bc15f50b190d61af2857c6a50e6e1c441d58756a15b221444e50ab88da11ac01550a98fae429e39b870d0d3a1d5a30cc5e50c3142962f586ab0846189a851c3b30ecd4286120823b0c11427e2f585ef0439218e3be88630cad219632b828710ca223c3e84feb8bd21b6c7f5901d0482182241fc779107d42764478838a13711a4233802a89c7138c41c5099804e05fa1f2c09507ca043c015509785721ae284ad0751139424e2f685ef0055424638785bf0ea9423e26384c0a11b05ec0be802aa1172234447886ca1133f8443550878cfe41c435c87cf113221aa842c69721071cdc3ab508185721af283fc5e90e021a34304507d819609741d882a2a0f7097415147d7a0ce225a3bdc77b0fad41e61e3831aa0ef1f4c83ac88510b541ce12b8286a0e3094415782869fdb3fb432b506f881e1862803c73904ae0e9c0b890070eb941b6166833aa0d7095c16683408eab1cdc3aa506984ae0acc14350679132222a3eac8730fa941963ea8873113d418e10d86ad043d4186025821b0d5a40723c2c8690f09417e1ed8426861f00e411d81e504050c1618286db061d417607881dea0b7041408186e8a0b30b3c1a75057806e1bf437f8128a0ab1b9c2a050538a621ba2828c61d089a40ca827c5eb0c3e19d2826c7090611412e0f28200a0931bfc184504786121c2c30083fea08b01341f084650849410e2f485ed07f941062588fdaa07f1aac81ec4650ce940ce0259032a077012c11f8078a0730404090503787721ac41de5035820205840905033843e00a421450318892129c272502f809a113403c502d8c72080a815c741077940a62f590278e7e1ba2812c6ff0619408e08082fb0241408607581d4814700d405147bd91121ef280ec23b2039407e0b281dca03b012c0f2821e80030034001800100be10443bf8811910e204280dc73d0d1a1c043a5501988ae01e280bc88b0efa1fb443c833b0ca21b52323c6470c961b5419d901590fa22143f8501381fe049a808c06d0ad540268048c96a01f1acc262500d91321fb2271c7771135137626e807109c5402e20e802a9f2f3e5c6e984771f3540262bd89f69fbb0ab47ee50079fe20cfa2fdc5e30dea1a142fd500586460f32801c2cf0619181e2f48606a0030d441a986db0cc21d427ffc7af11061e627fec8a3079e3fee3bd88009ff311443954ff787e200aa7fac5e907f2183a7f9c6f10d120dec3a24ff191361fbe44787ee9fdf0b2c19d45fb83ee17ea411c795110e208a7f6c88f10c93fae16a821e9fd30f6c22386fb0dfa0ffa7f3c73902e60cfa7f2c2ad0d4a0e6c1e587571fc71fec7f0c899112d3f7e38187509fbb0dcc1e741db8ef222820ecc1d900da076a7edc3e108593f6603680730589) (ReplayFast.packedGroup 6 0x477a8fac159027d47ce34783fea3e30dfc3a851ef86ba47b612a833ea3d71acc33a51e9859e1ba2883c25d077d136688384d8a3cf2e845d4857b1301479613091e384c642ca8f0c089014544ae31c912aa3bf0e7485f51dd87be0fea8edc6a90ec9476634483750e89475e37b887ca3ab1cac310854b080a14a28e9c629080a18828e5c6390c42189432c86ad2142472c10d51d18fae1d128e7c6ad0c4147360f481fea397079430451c987b610928e3c74521ce0cf28e2c4f10a2502f612f80bd0545470e1fe8512a383090410d51bf83da086a8ded05b23770bbc09051b987d6203c02f51b78896113439543f78d1e0fdc30351b590f6226a8d9c25d054d46563469194a363023406651af82b604fa8d6c24d0c8546ae3348352a3533f648d3c249066946963c087c7041d468e15182a504b6087a8d0c1610241467e12e834ea2571a3c895519da0b60482009c0130f2d466e09a91998f561dd28cbc7070c0d46563808606a1971a3c8655193811a033a8c8c54b0e6546163588764a26b1a3c383912b87f2181a88ac6910e91437607981d6a10f1be43468748a0e31be4396506b8496190a823c0e500f140b637c8748a0472e247f7c58b17513fb63578764903b20747f5c8290a5112f633384bc9fcb0f6c21448999fda2162447c7730ee9147639d851c911300ec8234887848a40b2442c0472309192615790868c8f192432348838e6e3f9243fc71321b90a3e3a0828e90f31cec7f74873808244aa438c5e522690a46025829090d3092488a486180963faa42bc15b0669214e34d907090a30e7c835484d8e6e2132094c0350251213e0b09022909703b4162433f8e760cfa2fac5e30be9045e01781168c2b179430a41fb806207ea0fcc03103f10fae01983ea87db00cc1f640a1805a028204ec02d0139027e016809e826b010409a4133808204ca09bc041026d04c60208130823700bc08d40b3807e02ca05bc03f016d02d601f80b4817700fc05d40b9807e02e2108c0430421083e021820e8427010c1094119805e0462209c045082510560228414882301142084417808a105a3acc7370eb1185e2f286168f97223c3e54849911e21423c3c8990f0d0f6644c83d8902f226442b480d90d220323e2c8690f891e4643487908f3721a43cd481590d2205a405c88310151f0e44187c28f5f220c3d747a391061e8a401c88310291f8e40187e29057213c415465790e6195a421c87310e11f6644287d8906b221442947f98ff2212a413c7f91085203e3fc880e90371fe441a48198ff2209a404c7f91031201642488608f8f21243e340139112004a3dfc88910111dce44387728f13221c3df46d590fe1b523c3c8790da9111640d844487b320141ec405f8f12017a3c0c78700bd1dfe3c0805e8eeb1dfc02f40138eea004a8c7c5bd075205cc19e86d30e6e0cfc32a86cf0c9e1d7441cc89b111e20e42b950bf8e6e42fa19dc73b06750d0639d8340867b1cec19e475d8e6e1d722b9c7390ae517de2f185f68bf3178c2fc5175809a45d2252c04d0949448e0249122a0c308ec83050638096418a8c6c0ed01453f7e39e8fdea14317a4850505f809a417a83ec6b320f942463519090a0b31d0482c5041809a4102825c23b209540d601b9034a0a309048285039806e40e28c5c0870145086e025821a843b012c10e421f8096087a111c04b044510a60268428885b01342164427809a109a212c04d084910ae026842a9fb701347ed47698e7e1da23b3c73f0ecd1dae39f876a8ecb1cfc3b2476d8e7e1db2110c04b0441080601c820086af1d041ab474d8e7a1d32053c035014d07be2f781ee87cf17b41f34127806e049a091c0370245048601b812081a3011c06846278bd6189a809c037202505060248140828701240a141478092051a0a2c0490289034e02380d2819b011c06640cf808e033a052c035014902a601a80a8824b00dc092413f809204fa8c4c037025118262f486088c1b17a430646258bd61892311c5eb0c4518862f5862083ff00e40ff42078072081a101c0390405081601c820487fb00ec1fe43fb80760fea200c03b08010ffe01d83fe880700ec201434f8e820d3a1a8c74106a10d4e3a0835286ab1d041aa4ff38e6a3fca305c5e90c15183e2f4860e8ea31cf43a8474f8e7a1d3a3a5c73d0e951d2639e8748a2df1cd48b7516b8e6a45aa84fc04b213d410e01d90429fd300ec7f45187975215e45d047738ee6004a8c2c0cd011e460e0488674a303460415982b9148d460658682ad155545fe21485ed07c61ba28bec6e9022245da8bdc66d04c60984374917989ee13e401551778cda19ac04b909290433c5479c83151d2d076e39b86a309421d740ed8820894b12948bac3e1084d45ce36b872aa2e3011c02582a0a2df1ce439d8be4a2db1a140fb8272a2d71ce439b8c9ca2c7458c8b4c04d0a8d459e37e85690e5d3cbe71482811e5d459637e85610e5d458e2a3854307c6109a8b0c46d018e025a8afc16703bd4576395872d02d20cd27dac5650a8d389e7138fb7092e3ed28adc019003605fa8acc6fd0ace1caa44bc5e50d421c5410686168fdb1cd444b477d8efa1fb28abd077050d455637686810e8b1cd43a24e7d9cfa06546f050a9873a42a28a9c2e504e645463ed87cd90e61f328a7cf0b1cea0b847c3514d9fc60f32833c25721c9)) (q (ReplayFast.packedGroup 6 0x1d441ac837f127e0e4419d53478fde4cbc4a886eb0d221d441ac86c9268e24fc1c8833b2693095448e53478b4a1b0c375894f0d2e1d5444f88430aee2504348875106fe247449d867f05721bd435c894d268b18a489a5343872e24f29a0c755267f16944a451e38dce4c2c8f18354a67b0c0428a533b873a3ff484153398b0e2bda99bc2cf20060c1c0b081229093212443653359fc2420a320c68f090a123430380ef0c8218fc03c53338e2224f21b2c6f106ca1d12998d0890ea94cbe2c9932d8af22522995c3f90a3548ae3a0922aa65315e45745009a0123292993d32726522a0c2bc8a88a65315d42c58a98a64f2a14549857f15414c9626e84e701d21312991c10902164c8638e86e8a63f06440ce92aa8273009400f813925054c7682d9308a4bf10a4212904524bd4c6e0ad87212633050c98bc10b02121ba298ac08501c6028a989c8090f394c4612d82190d5a0a7a987c501261b03e408d448f8cb2199c2444487891e197c243530b85aa09841aa52f588620f5c08c92f507d54c260af81228423184c108503d87fe0fec347903ca60f00b406f8774a60b17f423f83fca5f71984339848aa5ef00940108184a56f115c27352b585f604920fac1f507d9492e384860e898714041eb83ea897b12f42614eb9808a010475c50fb8d521db25b7c39b071a0e4c5b7479387d6203c3c950ed81de13927eac07324952b76098800f041d281e87691db25ee3fb48c2876915ba01c406a80f101d603942158a07099e13442ec8e391ef637b415982b900fa4ada56fc081256a4a22503cfd31c623dcc7e782b3093a2b7c2d68527140e06e475e4adda2be46147f692f721da4c1497d90fb05663f4c7ea84cf15be153456e86fd22121cba982c2c30492092c39950fba5ee46147f690ed25f60acc87d5303889a10aa980c1bd09814bfe03881dea5fb1964333848aa5f73dec7bb92f98bb63dca97bcfed25b91e2e2b6878aa5eb203c3d452dd81e6139403a81dea1f743ec2d085a915c143ee57885a315bd43b67f6876925ba43ec07981b909ca112487652dda5ba0ae415991851fda4bd47e98a3d0b46290297ad2dd05720acc8c28fed099e28f2979d00d25e31fec1e652e98d6a3f5a96fc07700de139296ec769230a3fb497492dd25be3ddc977c45525db03cc27252e9a30a0afc97452eb80e6077a974cf7b25cf17647b952e581d6457a971d26b02461bfc82d52e1886e1e0a96fc54b21f603cc0dc84e50892151a96ec0f509ca01dc1615005a00a42ec96dc67b0de20dc43a252d987a61ae4241c8430ffd11f623e84830ce94b5e11880310082053486952d582a603e42928134a5a715ac37e86e88a17141428586e8a5a303bc24080a8a59f1e8c3cc52cd8c0a0ffa965c10d0dd14b2607c8118a58f07a410142f585ea0482181c247004a416c181860304054b1611d821aa587143409152c18df6182295fc06f0c854af628f856aa577040409152b981f6062408c52b7816e4ad695480a0a5671e6c42352b1960e16e457b52af894e14fc21252ad895613920bfc09302fd4aae03e80b5013e4aa63c68796a54f01b427252a5822e498409952a380da137a05bc07d016d1ee607e817902661ebc3dc46018c02142c1ff478b80fe02740bc87b70f154a8604280e3019d1d5e7f0900d0ead4a7e3fe87fb0fde3f843ab529d8e764a7432b87f3113e1d5a94ec6cb0da24a6e84192999fe20cea805d1792506150409e900aa52f42ac92f5295848a0802949c5830b0e2692948c0f1203d4a3e3028402a51b29c41ba8beea5171c2c8598518a4ab49541e55133a26617d2367c6cf06754a2604080b49ec710fc21c8f62a50f13fc08c46378f02201431b52858d121bbc3a25283a2f2150a940c70d214e4254438527f8dce150a93ec111005549ee12b82889fcb111c7f2527999ca0b8c687527786b60db41b78922a4eb0a54939c0e7057949c61ba836106e2292a883c2cf06aa441c1a8526f8e820b3c37f83550cda1ba2936c36f06e62962935c1632311411e82382a2a4d303ac054526782b20512932c0e501a5498e08b92618f421eb292fc6ab0ce94976043817ea4b702340bf525981c602a292bc70506fe0b3c3a5866106a949563e587fc822b1bdc19182c9022a0b9a922c3952489304e2648c12a4a708cc869525186a619a43b3524f8f221e92926c2cb06b60cf2539c35f06e629ca925c06d0585492612e8356a487434c92152478d4a2c0a64fcb4f193e07dc54f5245825e1c5c5e4524390661562920c10702812f2619182c9063902c612880b0978b2f242648bc4a47f0d7c4fe523d8e161ba291dc6ab0846188291cc1f70dea17da91bc3ad109948d632a8340875f0ebc918523386ca21e2918c6a50eb548be382874aa45b1be439742e583ee0b9259bcb3109922cda915c2cf22f64162802c371200948a61a486e8a44f45ec1aa52258e12181a911c6fb23952c2e3528b0a99071c5438b8c82a443055c09f521f841a0a1a875d0eb063548762f2871510f9486e1678350a433098c1a952178c52188a058c0b10d4e0a2290ac7871115484e166833ca42305740a2520f81d61222906c68f0401482e11f8220a41301bc03981d6a40f18a430452058cb21d9a901c07103b9480632a8572a3ff0ab41e551fd89e2145a8fdc3ef0a2547e603684e6a3ef0b3c18451df8b82) (ReplayFast.packedGroup 6 0xc8c87f90828b2b303460593d90b3216544d153d99816270c2cd8c08896712cc25c8674a7af10bc0388807098611c405253d58a4a04ca13cc0fb05c2045a138c2710c9609e29e9c44d0c3a45d29e8c603061d4f3e0148202a4a700c40a780410886494a9e6c4b7084940460389010a79712dc8c953c989e2158437e8518a78f498408c53c5888e12dc8e4501981ea40629e1c293043a008406853c1810202ca9dfc9d113d226dc20793baa77b023484953bb93de279c4f4901325014ee616f8151022d4ede0a593b581f204c29d9d3a11ad210e46bb53b1a1a61e9408c53af81c6021406653ad80ea4bfa9d5c15701fe048a9d4c15f03bd4e9e0df82a6a74b057c07581dea74700cc0188d0aa743110421e8d6299ef0bec67b539f810a03429c3c44b270d4e763d88132a73705649ccc1b903a94e5e0af9188a72b04cc8988556a7271b5c3964e3581ae434a028c15700a133de2f485ef1c69336e67d8cf705c2336a9c8c80d0f614e3e0ad938d8dc617ac2f685450a86129c213538b818213029c4c5eb0bde087a821c5e90bda0ffc9bd9042a70f17ac2f685370851381601b8e04a6f305848c4531b939215d44f051b78bd217ac6328c6d0c5631a28c8c89b0fde0cf2894cdfd0e6138661c88e18a067341c2f98d44a02727a431589ea9c771b5c8db4e35848a080a715c753186a44a26bdcd711af614946794e19872e2da20b7c16f17bd38160808087212537f62f485eb1bef01d4039864299b301bc0ef4cd782e249325ecc7010ea123c61c5914111d744f41e748e98b6a16945ed48d397b216ac5ef404f8082013c6fe47858f0a155a452c6590cc20a8a399c559102a20ca027ccd919ae01140218e2d1c0e1ccc30e804f0e561cb429d931a85b307b416c47338086381c0228e2d19b2335c399821f004a07b402793852066050a027c6fd009d1cce0228e2d00ee01cc3998e350a7610a401381428e67010c703823f04824642028c0ff0241013e9c380451c5a013c7f48e2a809f404c6fb88f1008a38b4399853b1c6a14fc71c851f270e010c7038501114a013c469805111d217c41878e050be60b8471d871f1c31014602485db1c6205640798079207608ec70c82e11c09013e280851f000e0014027805105b61c1408d88eb0f4a1ea4406881b07d6163c2ab5013a70e1bfc80948f1808a38b4399853b1c6a14fc71c851f270e010c703841b089a1124223901d1c7638c47158e050bb617cc47485011bee404c38488f091d3001c02780510aae0fb446ac80d10651cce9c380431c0e011471690511c76235471a873300ea01dc0a1802501fe23a410f473391aa38d40228e2d0086381c8288e3b26f21ccc0a15379a70e01147168027004a03fc21488e99bee011471680431c0e187c37f8fe90df64de47158e050a0217cc47448d5808a38b40218e0720a238ec9c3815d028603fc37f8fe90e421bec6fb8e2b1c320c3c70282e10be623529c3c0451c5a336466b938702ba14ec98c53878086381c0228e2d26fe010c70380451c5a336466b9387004e0094084821f270a01dc214538782b2010c70380451c5a336466b8143027e4e140dc81ed1c52087c11e823f1c2a0f1470c53858a7a1ba2819c07500e640ca399c15b0e654e0e11f821ea70303fc0ab8142a6ff1874395537d83ca07fa9bdc7032229189611e824b0c494de6101830f048e188a9bbc2d504c20d3a9bac15f02414dce31391c10c413b1630782470c0d2b4e26884cf15a539367628db3031239329b8c16320713c266eb8f0904d63d3a907c0f3241d4db607291b0a6d3012402381d2a6cf03c48af536589de15ca999c71121051eee3cd87ba9a7313c491e4943a3a21d523c3c787129d21fe2f2887e8f0f25244a587870db24ccc4a98d391286133c2bc89510ede247415f82b91ee6445426e4d39929634e49b353538d5e17341604d39a666254c357876f26a61d924a6d1d92116425a3c3c94926d225249b6894709de1ce499989530dee1d044a593710df24d9448e82bf057234ec69c86e9058e0b3c43d8787127621b43e4836d1ea60d0c4a686930ecd4dc6999876f12a54db6999895326da172c0ec536da666254c4a4936d26df0ed40ec536d8ed24dae3b7936992964d9e2bc8950a6cb1c5c49e536382b605128a5c70f22954cce999894aa67f131c31486b6a6674ccc34b933f0eaa227c42193631282134433e86bd057224729b1c697267e1d5444f87cd10864cbc4a886f9129a1a443a8494d86b20dfc48e893b057219fc84b86bd0c52131c26784d1128625043488465129a09e404c848aa07f17ac81f5361a1de228c8414ff58e0e3fd29afc39721054d763158695212d4d6e169905b06194d6615c8272a12f19fc84b43398ca20ce443d494d83e207dc304894c8dab195c36a4ff98806114c7fc5357848e081a37bc6f712954d5634b839125394d3e31c8730a65b103c84885bf113e207c24f46f78dee4cb44a846f78dee254c9a786590d22250448e894f09a21dbc3b282bf05723dcc26e93538b9a07629a8ca07129d4d3e37586f712a64d2e3b78748a6930ae41e546f78dee15dc4a453478d2e19f426886b6a683095419d46f78dee226c361894f0d2e4d0237bc9410dee25149a389488def1fbc4a086ef0dee254449d86910dd61d449a5837f269224fa9a6c62905521ae29a5c6c90dd6))) (q (q (ReplayFast.packedGroup 6 0x4f82057ce59015e3a5c0838ecb101e0634181480f804e349469384fb259a48f47a343039cb202bc74b92d525160564407805901ee007c00d801706064ec47a380d500f240bc22b8f491e964bd406f847101494b566928d2702a64132945c02525150c0e6928d2706054a2e02280431e9250bc78a523d8a0241369918f4c901f02bc74b810902163494693842f101e3d241818f4708763d340ae86038a764b4a057cd251a4e02bc7a4844d06063d1c301843b08723d34444cf4b100f059c07980188c070094301872903fe0804169904c8c0700947a681ff100e180c72c8d271a4a02bc7a483031e8e052c020802f00b2005c16d82d3261e0c243d290d301aa059481748079a4e34940578f4906063d1c72c814b008200bc02c802504060b6c169930f0f4a434c824801701aa40bc012833304051efe00f801b002e00949454303803e006c00b8025004e4b3430290b304060b4c91e40af9cb2007c00d8017004a009c40783031e9a02bc7a392cd0c0a42cc101870b0a2d02be292814b008200bc02c80f7003e00941eb850111124c3c16d82030be20fb440387bf10221eac057877e91131494020805901ee007c3cf87a510221eac86980af88224f5406a8491015e066ca0c4303901e0c0c012888904060b4c96a48898256009431c821f0e522082407c43508623d344448f46860739640a58041005e01641818f4d08b222247a383d727de4fc402f880f272217c41f684fb284f059c2b55391804a4e4410153f18036005c06a816700f14fbe22c804100b203dc00d80170a3e04d43d890d301aa159403c539185a639641818f4d25ab1ca4824488988b20094013860504060b4c39488888607052c07b8025004e4b543d687a106063d1c966860509f6080c443c2db02350c0e96a87ad0f42052c9c8930f0be20b6c101405980b23ce411c8f5104623bdc6928d270606016479c822b1e2a08940128887043d4fb67ff8130a72314041eb92d527220fb2443c0591e7208c477b82391ea2009411288870c72080a9e8c16727c1221e02c82d3209101664438f5104663bdc012822503fe00944438f5104663bdc00d8017003e01648598d251a4e0bf2443cd251a4e4f444438e58a7a305849f848878e52044c00d8017004a007c02c90b30abb1bf428b41f58a4a156202cd3d11d2e009c2ae8f4903ea0b6c169888727da39649f7830d259a3d1c02c87291e995086308821ea7db07d41698d251a4e04149f640598a4a017402c930f0a02472e3d4881b0ab1221e2ae8025110d07d62ae8225004a4fbc0fa8f51046608b477b8f150406472c10f41f5a7de15747a493d11d2e01741128025004e349469387291e9a14940fa85f12396087c78a82271dee4b347a383d720b6396428083ed100e20443d5841504164b520fad3d11d2e089401280271a4a349c1018ef7044e3c5410f861120b63964a1383d700ba149420a88130f421efc0fa53ef8aba009438f8887844a3d441168f15043e418c310455d844a00944438f5104663bdc2ae86fb0dfe080a2aec225004a221c7a882331dee3494693905b03fe39641128025110e3d441168f15043608cc77b942d1a4a349c16d82fd09f2043c765855d28423d322aec27b27a23a5c02e805900aa4fbc038844708923d1c7a58501261e1e7c3d48795103615742ed8f4f03aa06fc0cd93c11c154fbe9e88e9700b2015411280f7004e006421284910186382c9f287990f4613fc08d4887a7a23a5c02e8059044a005c01280271a4a349c226871f0e5250bc82d8f4d1e2a39641138ef7259a3d1c28094290c72221c9f782db261e1e7c3d48795103650ac2ac54299e9a4f4474b805d00b2015400f801b002e00940138d251a4e109c21484910a3e45e42a185590dd212dc416810d1c161e54a14542da85a50c63928f52a85f187410f542d866608940128f51046607fc77b542ba7a23a5c02a80271a4a349c28f8523084a3d3c24893cd0dd2382c0879429a7ca3b2a0fac05d00b24c3c28081f4a81f0624a0754279e8e114c1ff5425889a10a2a10c7271ea5506ea108dbca7a308949e88f3902b6506c19a54238036005c2279112a84311c405353d184623bdc11c8f511a4a349c1158f15262e1bfc9e8541f8e424c5aa0ec0eb0145506e6928d270dfe4c5aa0cc0cf1c1502960528dbca82f087c78a541589f614041fd8f46a8270f6c22383fa89bf120426f52b388a215aa2e2c0db093217642b680b525661712a08c0df08ee027aa07c07f013d50362e393daa81710cc2085409849a01e2a03c167278f03940ee53b582964f1c9da5405847e0cd2a01c65f098949060d79240a80301f406b80b4a7ff112c21253fd8a4e10423b5c6af0ed54b8602292e08033005c00d8078802b005400c8078a7f74fc409153f9a0b6048a17ec2fd05da1ba29fbc06d00de0bac19a43dd87ba0ff29fac87b10b218629f9c12127e3415c82d51b9808a0f5c8dc53ef85da080a092c12505de4fb617f86e8a06b1aac311408b85f240d2044c089011619d29f5c60507f94b3622992cca6fb0a14059423b84764df29f4c49701694f9e0ce828101654f960ce9288a76300bc9d852c382024b0a9f1c07d08ee02829f0c03501d601e29efc45509cd4f7621883d708220fac3df8812a7b71abc3b6487986b60e3443c4757872209543ab53d98b8e3fb2606c711072e) (ReplayFast.packedGroup 6 0x1d9a970c2d105a642aa845d08b0d794b5636c872ea5a7057c0ea42a5a7ca03f49f6429d854a19a414e52cd8d360a22964c6f90e992f663468bd8a3e7416438291cb8cc21d42897d1f309153fa68498fe907b61ba416a802aa09b17b42f483fea08b03ac8c54ff59bbe065473d4825904a15d42bd857913953d264ed8c510b32323a7a3c1f71ded349e0bc87b70f3d336607c93b4904b20944f6857f138920962c3858118bd204621c83d7092a4ff2407c14b2591203629f81408c0312f47f29413208a1aac26045c3884a40d4214413980fa04e20fac68f1fe9000600081cf80e6336209cc0d7013d043e3478608821717642b685c2814b078c1074059806610e4869401b889601e2001c08127d1000600081050206006c0138d251a4e057c0018f4b014a00649f08dbd00b2110421c843f1ea23d1c7a686010dd101660808ecb01fe3a5c0728e0b01aa01647a48497015d01660808ecb01fe3a5c0ce802d0082016407b802702163d340a787750f2a1eac94481330922147c212410b81fe3a5c0808ecb020a040c6928d270c063d3c24c80af88f24c7a052c0712752000200bc72120b5000e000815f01fe3a5c07b801b002e00940fa80f328463d3403c8f47029e10bc22b84491ea23d2429283d703ae066c9ea87b1102a4132000c05901ee007c00d80171cb200bc0578f51039e00047a68443101e041c765810b02b2000c7a580f3284601e47a384490a023d2402291b9276211c40c480a4800739640008f4d09fe000a003c1a327d1000e40781071d9639640c6880f02b2042c0578f5100023d3422181cf1cb2016407b801f0036005c9d88119008a00fc00180070f4a3d247058791101a039403c84471e8e5044a0d83ea821700047a68e5909fe0354407801b002e2094087807502163d2440781071d9602bc7a880011e9a110c0e78e59003e00942278f4707ae04e46de93d7102244bc826d04d082944be0008f4d101e042c7a480d50a423d3c181c1bb03ad04e606a80d72572382c3cf81b7019e204424884af082214847a7410f82723d2a085c0011e9a396427f880f020e3b2c0e78e5901ee043c08c92b9060636f498a84490215043e06a880f0036005c0878f47088e20960ac8078821f1ea440d8027101e043c7a780d500023d340e78159003211247a585db225d043e29f810e901f02bc7a880011e9a110c0e78e5900b203dc0138e970082203c4128f470a024ec48e5851f0a4614947a78f49021f043c2248f4b01be036c6de8e0b259712dc0df92a0a397110c8e54825901e3a5c0578f5100023d3422181cf1cb220949654833a1a620cc2ad4825808200bc02c80f7004e147c29185251e9e3d242238425021e1244253878327623d2c412854d282a11c426b52cb901e02bc7a880011e9a073c72c844301ee13fc8e5d1cb02314a2e3d687a1250d480e404805ea25b3d141898f38a09b184430994169113059419a48078336075a09cc0df02711e9e0cd81d8821f109425393cd02173d2c06d8e0a8003073c0578f511cb200bc02c801b002e059c0fa8f4b0882042c74b8041021e3d240008f4f0f4e201c9f080791b7a035407293071c161e5424b93e521c23b2a403c16724051e9e0cd81b5037e3b2c70580db0102125c9708799016900060878f4902163a5c02080af1ea207d47a5844102ce073c72c802f00b2149c24a800108a23d1c1eb841110221dd4983813981b636f498a8e0a80031254293804100b2006c00b93e100f236f406a80e5260e0004705879503564fa2087c10b1d2e01040578f5103ea3d2c2208167039e3964017805901ee006c00b8d251a4e112c9f080791b7a0354072930721a61dfc70587950f6e1e943c6807d02723b2c087810d0c063d3c0d584990169180e22581670a6e4b4a09cc07d0312067495c809f0afa05e2085c1671a4a349c085810902723d2422586028273041c76580af1ea207d47a5844102ce073c72c802f00b203dc00d8017004e011409c8f4708a20c0c9f080791b7a035403f92e10e334ec43c784fb013e11c41fd4139808a041c7658441005e016409c8dbd031201fc06f912d282104e60838ecb02ce00bc02c801f01d604e40eb93150336382c06d92e10f324a220e7ce590296054c0a88e971e9a073c79c41f588aa201a0e7cd251a4e507a09cc491092a125c7a78e0b039e033a057c1391cb202bc966801b247902be09c801b015e48f47a640af815e203c0fa854b2862396477b801f0036005c0128f39060a0b8496a895c827304e40fac7191ea504e672c8d251a4e04e40a58153209a3a5a09ccdbd0f4e203c72c80f70036005c08c888901aa015c06f80d71e96382c22b880700f23d340ac81f502723d220face970f52206c0fa4139803e006c00b80270956109406781bf027122266de87a7101e03dc72c928b00b2007c00d8017004a009c9d8842f259611c4444854b08763d1c1fd92d5a166145a444ce59101e36f43d392cb251603dc02c93b1085e3d3423c8888a59703dc08c87a50f223494693809f00fe3b2c410c10f25951e9e72c92cd101e02bc77b8e591a4a349c3d393231d2d1e9e22c805901ee0094095814b0e523ce417081170f4a1e9c3f5832f27e22084a1792d7100e3d242198f4aa59b13fc7a6523d88b24f42407ce59101e06546de480f803e5072181c01b020e3b2c0c48dbd02b2)) (q (ReplayFast.packedGroup 6 0xf32a7fc0e5110953f635894fb876e1db2a7cc061005552762f2869f08c2195a8ffc39323fd04460269179270a044280bc251055a5272323c3610e6a0e2c16687170c8e405c3a254f7a01a1942368c16d2981194632886d106753f0635a8fc0a9eb18a4a44534d84324d32a79c35706a60b3c1c354f1872624faa77cba507262bf2a76c6fb28d153ae36c8730a9d329ac1918a5ca9cf11043c154e58d661302a71c25d07620d4aa70c2cf28c9537e552862b1551537636d8730a9b7439c8ec54d98d4e195aa6bc04b009a189a3e2c20f0f8a1ec2a6ac0770439534e55b82ad14b1534654b82ad15f1533e38491e8a99b0b3c9244853841a214a9a4d1d921764d22a65c0fb022d498e9318130a6930dd49a454b58bca52d2093d05b024d405639d82cd22821c5c80a54c982e2531e1c68257067d530e34291370f9a530c13b83e90132121aa62d2ab04ed530e34285f4a9830e2c90954bf8412185aa5ec69f10c50fc601483f128d152ee32a833ea973007c0915341904206121e4c35d07924d02475c35d23de0ae447554b7847e0a72a27c35b289d485e34d87d51086214c90b9096a96b1c4c43e5077850e41dc30b54b382561522a58c7f3295f1f5442182870d72485e1049216a95b095c15983c9067552ae3548622a9530ae447854a785720f3a979d2f32425529612d821903dd5286260845b0cad11ce23986bca497492ca508608a9470d7c1ae8936a943114c1fd549f88ca122aa4ec09b0d1609daa4dc393079d526624c8f5aa92f396c76681891b7d52560b092ba8b7713b42dd949388c215ca868c69921a152461d9825d06a53fde3848ff6a91f0264a36524987664922a46c4c710861af2a45c24b058552261908730a90f03b4054548588a20ffa8e5d1cb06a951eea3d837306de2972732ced7031a3992a41c69b0d71520631c8622a8ff07f4015509980464262a3ec3b128b551ee4b6836d127151be304860d088e0f6c34783fa9b773b240c8818d1b7604a472b4b0f961e51bc5565479809a1084015547785723d1e1b68f469ed703bc8c54cbf8c5632fa424c6790c564d744249238902f205c4354e139c2612747b5547584960b12587c2b9055a2c3aa39c6ad043207bc9ab8622a8e303d4162546f85662922a36c67f04ed51ae243848b0076426a7fbc68f0c0e4b040fe8ff6a8d3183c76281fea19b1acc8665467872e4ccaa32c25d07620d5aa31c087014d518684b945f90c621aaa2ec35d06be24a2801c2cf28ba04048019295061151761679337040201cc122812306112f5e12b82cd041a1f8618d82870faa1f825b1cb6307220e2c5c64b6397ae0e5c5b1534d8d5a0a7c9a68622a8b7097482c51578d420acc8ab5459818212f20a0c0ff02814d8e9b1814502ae0c22a2bc7111fc24034841864f21c9455e10691572871515634b836d05723032a29c36d055a5146128916ca89f0c8c1c58f7ea89b0d8412b915521ce4392a25c3610e8a222c80683910e22439432791d0a89316f40b9875b0eb2193c32686cd0a39511e2268424a1b70acc86d54458d4a0acc7fe875aa87b026c1bc8db2a3a34744841523386ca439c91954398c56225a9a0c2cb06c64d029fac5e527e9190637d8640a52f17ac94b500b8b92402a913c741244d50d633d94388c074e1c30151b9886246e2092c161024945ee3a0917aa2ff01348bf506d8e2241b2a0ac35b28690fb621a83eca7cf110ca0a42a5833a0a923abc35d0ead001e06d80068b8b02042e240af81b602ba996c08127cd23a60e081d891a723a44694adf81ae2b7a98fc0d7263d488607f92208ca71a8c99643398ca60ce2324c69b0c9150a6166943ca6671a5c99953e9829e50a2889c049222509e60a882788007036c00153e381b64fa29eac14f27a94f0e06d93e2a61f039c9e152ab81ae4aaa261c43509854a4e0a7930e842308b410852378b6248da2f3c57925250f662f383d8a60b115c98253b5889a4ed28f9c37f23e51efe08e87bea587058c96153eb88a64faaa17c241285d4f2e0e493caa56b058495a487f8d3e21fa957c449255d02de06b80b6a887090c100512b8df644aa439c14b10e521c63868870852308f414848518e762142094c15f0251213e01b884e90970924425493f8f0e24faa20c15f2575013e01f804ea73f038c9cf543f8d223f7a8e4c4472391129622484a4a0c30794830505f888e417a825c03920954d8635980cb054d41b61d1936120d950f612a83a3067550ee1ad82b3286945261b882b322924b6a9c8c2d3272150e68e89332a86f317433f8a84a86b0e341e48878a867209462854318c8a192c94d542d8b9643ea46acbb917f20e7c58641838492060a1f6c14f07ae14941f6855991aa156217fc16123120bfc9fc410f87f6043c1ff542b81de02a2288c449094e10aa284c5090a221ba2a14c52501fa04d2a11c041029e1e0a912c1ff244a0802a0fc5c90a8d460e12f829b2305464e07484af0392464aa0dc65f098150662ac91310265505e35984bea51f114c947528781f6054c0c69286a82b08e49fec1550f054fc6076918aa7df208c26b53ed8f1a04e200ec01d07f94c1e4129306a7af03cc8af50198496406204ac095012619d29e6c0f309cd4ed630d84a9084d4e46168802aa60f278c4e1858b13b54b160f292c4a227056488951e98e8247a297ac6b1076e) (q (ReplayFast.packedGroup 6 0x1c5418d46d58de61b528ebc4ed23ad0b662f584230d5656143748627262e0b62a9dd53b0989031e23680c7098952ee1c885b50e1e13bc1af81710ae6562ca5d55558bc65552ad9c38d1ebd569e33f9460a9ef19fcad39358a5331cec3a28893111653dcaf7433f84ae0cfa43cc8792b66520a3f6c3910fda584c3649298ac27420c36187ecac230e8c999560f8cf61d12420c83f1142210487783910d9d0a1e1cf9067041a44fc1435335848e0802130c2d504c20d5a86cd18d1bc142ee35290d921761fec361933490cb094415688648c9b3f8441b84ef0b6a19348a5506f8d3e41ba903c747240e1ae2b06c4e90ae5582e1ca9004ac13021c015485b8d4a0e6c3ae44a3aab2216c25156078dfe00e401b830aa717136c9c55125986a4492a37c6a928de542ab02c483079d51bea378622a1cf439cad056038b4216a45bd560182da2712a80c35d228244f4a8055ff8da615ca85dd1d921764362afec44d084d09960f38264abf70e4c7ee55f98ce61212a96c0e7052654b2afbcffb2a0157d62c99306abe7038406f8276abe30e5c4265231873648c21d7c5b1075d0cfe1d2833e8d9f1d6c3ac864f0d9d57be12b94d8a17f16e485f54b3863e1014a5955ed8d2e1d6aaf5c2b306c20e3485e9154a8631c44a184fd59faa43caaf4c6a30b721d522ddc16b0b75579e34c869b15cd57968449082a8bf178ca2f55e38d5e12eaaf0c4bb2bbf112c21450d185664342162c0f105895776927880e830f02340c3533b8d2e0ae41b9933aa813115ca0455db8b9a57663b78fecabaf17347f6534b8d221be49a555d58b56219e387886697d70e6ca224995932a2faaae9c7030e9157460b380790896115425e556181961acc07980f12ac1573e159825128d94d7e7f08be18e224d7a4cac9950af62f82ae6c359287d572e27885610a8545261919148ab931dbc50355c7897612fc06585d295bb1ebc3e18adcab8b01f405955c39eee39842808f66ab830e5450855bf82be40e2adec7a5023554de12e95369133226444b55bb814e518c1318354a3d709748f5533d83ea0fe499e55b98c5241faadbc3e90226146aadac1bd054156ce42187f2ab630d7c1ae8938ab5f03e49d854dba9b64502ad6c45f0cad55462778646a31f41fc11d862287530ea48c754bd8dca5542a51c7392979405e1b9901687e31a3c1f845c586c2528a003c081000d06960d285c4a65b036499654cf8bd2533aaacc70d2ab148e63429238a05f40bc03c804709793fa60268fe886370b3418d9066ab57131c24547058e0a445281bc765206e1da2a37d2c528dd56a60f58222ab4f1df419d55a58196403a35bc699099e1adaad1d317027d4a9607c92a4ab43095c19d50d18cfa4342a24c673289156261af9588ab3f0f6c1fe52358fde427491a53a783824e9aacec4cf0d79566e268867d0d79566634b86b6ab2b05c44f65395829e4e52ac6c04300820c7a385c70b0a26145c1fa958ca46b48d42b946838bc61a0caca55978cce1232acac73b0d4a095c32b55938e0a1d32ac8c73b04aa19fc32b4b2b89a22caaac7c4510a35563608f8078ab0f0fa428d54498d66561a8c7d18f1fe25122ac5d0ef11461fd441f84ef0b6a1d74326c64d0ae53a360978e8cab1305c4909558781960a82ac2c4230a91560612a9580ab071a8c2dc875ca8630b341d19430ab031a5c83647098d5a188a058c2af0161183e384860eaaff0834324557d82e228aaabdc59913d555e60848146a86b1a5ca1a556f859a55baabbc65925fa123422784e4aaeb0b3c1868101266d55ce20e83e6a8171a5c3518c40a407480ca05557184aa41b218dc20d0fe21f7c18d51d388ba1adc8e9849ea69b4c5c0a3511984b64d32428c8512232225aab7c25506d2555c873833aaadb138c8a5556b8e0a0dfc91555698d2e452aab3c095030955960fb923910aa0ba294dc3a70d4a095c94d556381961accab0d0cd2abf19cc151555d90fe329aa6cc46129b13fae7f5889caab707c413a55598d3a1862aabc36925094856165921506c9555633c8656a61f08f4987555381ca033aaa8c6d70bd2412c183553d965e2d3c2658b34aa671d5c3e4524baa6654f45f8460f8c1e492aaa7c2f10dd1487e12882ad243d55363cd80b282af00e401b830c8283055c0a0537388461aac9b9554b873654faaa0d5412a9521962f286a1041a2192aa5caa106ee24baaa4c0cb0539551ea8e8a9f055a2c0aa9ad535164a0dc45f7554586ee0d7c5f7528daa564a32aa1c0eb221155061ba837313d9512e7f894c0a86350c4a25553f8d4a420aa9ed533073a286a441c36d110549561b69453055a4952a9dc0ab051554e61cd8accaa6f031404b553586c20d6c5a85525aa4a2d441b68aa0aa670e441c78a34aa633eac7d085011ce954be1c68b06aa5b08f415e54bd8bca1184a5e552b86c254a61ae8aa0aa4f172c3b4552586ee0dc44b155239f5e38840d58eaeaa4313ac323897aaa3f0e3c19d551d85720acc521526381f2052c931551b876e54662e693daaa070dfca8155179fb241729a0c09526815456a3c9372aa270d7c1ae892eaa23059c0ee550f8766467aa86c4cf1ead542e3548620a9070acca41550988a2100aa83c6b12a0d54161599504aa0f172ca7d55058d361af2307c03b0072183aa3fc39507a1492ea3f924aaa070ecca2d5501872a) (ReplayFast.packedGroup 6 0x33e46fe962d054206f40ee43c98bd22a942f58aa904ce17bc1028d072c4218ac68c8d4a852317a413385ef040a236468388d116ae2d7466885e904ce17bc1028d072c420ae46918d1904ce350c2f585ef0572348c14885e9196617b436b8d4b1a2a1cc422593870792328c2148d4917ee158464a85a7076215d45134b5d961207dc5244b5791b217a41338b5714ba17ac5ae8b5f0c560ae46a58d231a3358b4a3a48d98bd219b437285eb1a3a0c8c5ae88d911ae346469d83569a3b23442f58d1d06462d7268ec5e906462aec68c8d118762076267cc5eb0bde090410f4cbd997a33e46a68d111a3a1b5c13386630cda1b942f483bd0776346418394bd2c4656d268ccb2914ba2d5c8a087f316be210c9ae4d1199f2099c69f8d110cda1b941aa8d190646235c69dcd3303b13466372866d06aa34fc68885eb0dae581c18383091a66407468c4d1d84ce0c8c69f4d118092012c6884cf99a3a51ea673ccf919ce0c5467d4d1d8dae099c37283070bd217bc68e8d3780ca080268ec6e50cda234468e83550bd61b5c1338307203a198cad88ad12c463486150829f037a0ef268ed5b104ce1b94b03866d1a3a2b441a78d33077d347613386e52c0e1b5c1848101212602342f58307203a198c3369623054134669108d10997b17ac55486d704ce1b9468c8d3f06462d741838cbd2c460ae46924d198bd60dcc4fd48d18bd617bc13d822311a20eec68c820d15520ab4689c2bf1a55334619181f71a0d234646888ff84f60afa468c27b0bd6344c468820d11fe347469983bf1a564db41408cd09a3b09ec133866d0dca0d5c1df8d1d1a460c540dc8ce89a3b17ac10682ad1551344e2f585ef04f6088c689827b161d344667583151a2d3396b118d3697af1c54350839f17ad330603a807706691786651862b1959099e2f082670dc617a42f686d72c72410c82683fd287e3304671c165066a3376037910899830be43938516997f32fc6b645e1ac6e337466087710bc2360a66ec26719ba1144b148c652c6e1b9436e85eb0dae1dc46c1856122fe24046548cbd0b2658c266ed6370ee245ca661c66b0cb6122a65fcd770c26347265cc1cb054d24064808d8298db140c6714c69887a110c6b24c658bd617bc9c14a8b884e3582480cd210c2635ca47dcd3328c9234646f8901041a2342133c5ef0bd24a5413345e18bd217ac65c430d849251c2133c8fb0bc223ec63682670e4e58c48db94df06e60ae4186910b1a490c3665b910b19b9099e63688fb2c6e35a41868267197e2a2c2f58c690d2a17a46328679064258ac96c4a8b86e62a2a65fc8fb0bc31b8c36b87270a25099e47d96371ad20c3468786e30bd21b5c4e682672c66146c17c896c84cf23ecb1b8d69061a27346878cc318da355c3b885e913ea19e42f589fb0d2a1784a1f8939135e2794133845f28c10c36b1b8d0f0cda1b942f485ef0dae13ec65f8d57061a58ccad8896d1336400c1aa4cbf89f632dc67285010e4e35f265bc2f926f10c362c684fb2c6e355c37286d7196e0c3493c8b52996f355ca4a8d01031e4e946654c6d91f658dc2f48727155a32dc65f8c6d1a1e35a46be96210a020cc41998ce52c3253e44ff4cbf91f632b43938cb7236e16344ff4cb78dc61b5c28948fb996e17ac2f78249043e58dc33585e90bda360c6b58d111a4217cc8b98cb3176605a41068613197e2c246b98a371c7623ec2139387219932deb1b85e91b0635ac6888d3b0be632dc15c8aa49a6705ec0be909299bb33746995621996e58845af51af82b600648d7508d837a407a505cac9072a282a467c66d0dca17bc2f688cf159223441c58ad1211a0d5ab1bd6372c7301c488456378bd217ac8d64015802a028aa7cc3731aad351e66384791ac501a62f785ed00d253e210ec2410439342621993b0998b348c683826b1989337e6848d4305c2337a68acd150c26351ab1ac5eb0bda14ec214538f8a1a58a2881c15903a932fe0cd90f291f717a447d88f901ea092437286dd0bd61b5c224910303064e3c8bf4cb9997e32e2b19c93903ee27d2b18c5e90bd627ec31589f498931a5434c8c4899bb33742808d2cac5f1b8c37286dd0dae06e40d9917cac5b17a42f592bf80e24afaafec5eb0bda57f2b15c2b91515537e2f485eb29bd58a6228904cac4f1ad469d56258ee21cb2b11c5e90bde510ab10c1f715594ef6397845920d5034e24880d2a13f041c9de50478cc619b4823909eabeb1164321522b88aa13920abc6ff02ae48aa880c45522013c467888f7b04d637b2983d5f5104a4c1c2c68c548fa31f2c3e8561f870e0d42a0dc6592835587627890b6ac371584395561985f20cd2a01c65928053f3e718849d1f9d585e7e98fd1092e38e2a59c6af08ca1312a37c6a929ad445637c9114a88b0dbca22437d86fa583a874d0e90b5616d464650e998f6169463850bb84a243a283cc711072e2202839c39b2175217e024804d0a912166386820d215e0eac44f889d10ba1f7ca5995588fc71bec31c946e8f7311e424c92aa8ef7053c3dc401b809a006a353c6a7059a0e2c38b820d20de216442f87ef0ef61f8c833907920e5585623283ef2ae547b61b391ec9a3f17bc1118d1e850f1a84143558b8412217483743418b6a13bcac592350682226c327875cac2713bca4954e588ca5392af7c6c3210541be389906e8637))))) (q (q (q (ReplayFast.packedGroup 6 0x834685830b05c2259a467c1b9036e356c0e38cd287330e641908a26873303c4029827b2915016e06f8d6280a7014c0aa93671ac9014e029839900b608ac2f485ef2886010c68593a303c646921ccc399062a33b407f88ce80b708ac2f485eb085e2374676831520d62374676805b00ae10bc6b493b3086e03d46b084e5206212442558d6719a606ac05c8add0f3123762f485eb085e23148358d68918b10bc63484370fcb58d46b04399ac460e641888d5b062a33b43c4c0f127350e6667081510456342c0f182e1041e1e243f2832e80a708ac06a88c51a16078c46c8d2d00a61e241cc820f19da0c440ac93991ab5236606c83c519a6231e5528d5a80a71f944628d0b00a608ac4638cd301ae331c8c6801f119e0cbc16d82e126ea3382467c315062233b46ad8159037204fa463c0470fca23146858053045619b437288c71ab60c441e0832f1aa20b6c1708ce115760d5c1c048c7837a0a547ea48c5ac4634b406c80dd19a64c5466345f5810a4632133c09904ce06cc2fa48c3a2fe35822fac0f719fe03ec07e8ce119da00dc0249176873308ac18a820e84cf198c336826706030a9c46b82a284cf334c6ad81c700fa035c0cd82670f321f0c00785eb0bde088c68d830119da03f407c831919fe3384107822b044e35144278d0a8603334c6ad81c701ee0264024830119fe45dc07d803719c10c060248d5b0cc607143b6818706020e5c46343019a660a461c8828f872e2af20e3c5eb0bde09ec14281c684cf17ac2f780b326fa09ec0e3c2231a35061e0c3829106020a3c0e3826707162ca45fe837106460e0c69f4301830e0e2414781c70cda1b941c3834e851f0a440c38393051e061c1c488cf14150a3e0e381870712198c33685eb051e407414f877111f50a3e13386e50dae0c2c18381c7030e0e24331866d051e012c46b82a315760d5c1c2428f84ce1b9436b830b060e071c0c383890cc619b414f82a7008e0a3a0e3c291030e0e2413386e50bd217ac1cc85f50602581c1bf899517ee29dc1ca8393143a2b4446188c52c46071a462c66d0bd6231446b8d1926c2352c68a905f20652316331866d16120a8a461c3990bea0c041bf818705220e4c5688395143a0e24331866d078a0c4c55482a3036e33a2180c3010522061c1c988d886030e64148818704ce1b94461830116522344ae048c38bde17a4102839911ba19b4372818707120d5c1488267072a237c66888c5140a230c69948df8bd223e44688a3691bb0a4413385e917ee334453b45f58522061c1c482670cda1b942f485ef069e2fdc53b839315a217d41028cd1165117d6331866d0dca1b5ca5e83072c460a7a1ccc18707160a42147cabb051e0e12148c3991a3217d41cc962314d6061c1c486630cda235c1488ac9054e237c2f48bb304ce1b9436b8d0f03ee2c841858985262a2aec66581911a0117d62f58bb70bd22d5c5d94399830e17ac33183890cda0a445648b11053d0a4646e88df030e0e2433686e516de0e641ab8d33142d061e13386d7030e0a4439783c9ac5a457a148c3c9030f061c4c285e917662d745de8a490c520a441ac9155112644dc37686810bea0fa437186d70b321c8c2898b8c96bb0a445248cf9030e17a45d986630cda17bc53593351a322d746958d0503ee2c841bf83bd2b6a0eea5aec18714d60ae45dd4291830e26140c3865b0dae1d441488bbc949317ac0c38bb70bd22ecc5248b578c562eea524c18711ba17a45d98d5f14922ef45358b5716ba343c0fb8b2106fe0ef40d981c1174a34042b68d7e96bb17a42f79623040a0dfc0e383ba96af099c6a586e50dae355ca3d83c719ca0c1a524c7430ee10a462c98bac830f0a440c388fb84ce17a42f586d7277a1cb246bc5eb0bde08f410f48d191ae012c331866d0762441446b429185221dc20c3c6630cda234447d8a49030e0ef4ada85eb162317bc0e7821e96134c546624187830e2344336866322e21b94133830111ae076247dc2910c521dc41e448d78dca23ea180d60711ad071e336866322e21b8c37285eb0bde17b480e830105420a7c1de80c5039a071c93e418785b60a4465e88d1030e2c240ec4187830e05ac16d8291197a19b437283570705061e16d866d0cc623448b88291197a099c2f5818716120a7c1518cfd203a2aec66f4b0987620e0a0c3c2db0cda198c468917104ce17ac2f7818700a22c24150821f00e640e41918cfa96132aec67e829919cd2aee01b85ef0bda0234080802a830f0b6c4688291197a17a42f78abb030e01cc1018b0895770b6c13386630cda17ac15182a1203a2aea0c3c66d0cc623448b88291197a099c0c38b1116ad061e2f5813f030e00e480e9093011a339a0c3ccdf19b60d140c34b5785b6198c33685e90bd617bc00f80cf00de087c1018abb053d2c4646880c303a92c2616d8291197a099c66f8abb99b60d141c14a498cc619b414f8cf91abd2346468895305222c442c98b0691b329242f48b0904ce17bc1028cd115750a4665e829106fe23641dd8b0f1a25236665e829106fe099c2f585ef0dae2aa446c821f19f201bc8af8730955334641338a278dae4d9c39848d98cc619b469043c984ce4e4a148c8d104ce17a42f7820511b2350c6838b5716ba0a441e48a26954b06f40ec4a278bd22a942f58aa904ce17bc1028d070cc619b4b10862b1a96) (ReplayFast.packedGroup 6 0x10bc9d984331ac210a428f8135062a33e468d4005811a358c0088d4502a2044c0178049015a02dc3f487a5010a0014669803f0efe1ef401c8d0b05c209e408b8cff01ee003c0fc8035198e09ac6968053065d00d62f785ed006a582201cc08d1ac6001466986630cda17a42f796231a5a4cd48258d691a360a8435a8281129d001605b87a5009200446a281510bd217bc0028d0b0072427c67f80fb022e0b6c1024005816e1e940358d2d011a358c04280ad009200446a28151005e0b8413c811719fe0014007909f0efe00d43de8cc704d607e2035c049002235140a896231a160b8413c811719fe03dc035909e810b00446a280d501c2036c06f8d2d19a6331c1cc8085036e346c14980cc816f023402d802f011a358c05680111a8a054486980431a3600446a285e9016e0c3c68582e1115d02de08986e50bd61b5c80e830a815b10bc21f84330fca3592046c0111a8a0544089802f0dca1b5c056808d19fe03ec05b82db0616045cb1187a51a5a05a4669803f01b2434c07981df02ce05640a241698022044c37286d7016e0c2cb118d2d1a8a0f1446340b78022351405b80f58732235c68d40b781ea342c0468cff01f600446a28151016e045c3d287911a5a05a4663826b01a505a669680f51a1603cc0468cff01f600446a28151016e045c3d287a10f3e02b42638113005e1b8c2f485eb0dae247c457896712ca4c54051816903e6334c03d87730a3603644b0846312ba434c2b784ff080e0f642224169802235140a8802f0c5a23643bf40f58bd217bc10240d380fe037404e40b7802235142f485ef01430b841028d0a811b00446a285e90bde03cc04682db05c2342c9758202811b004408986e50dae02341858f6b1a8a028402989548143342c6638d2d04d6247a046c5e90bde08147b58cc7016e00446a28151011a334c05081b31ab6071c13340a1811a334c00886e502261b5c18496231a8a03b467680d324c60c4c0508d5a81db03cc88140d3835643846b3408d80221b9408986d70612588c01c8d4502a2011c8c9808d0362427c8498d6719da03dc5058117254a1e7c0d687ab1ab6028409a40b78022351406e80d71a5a334c1cc81b11a360a4c9b640ad8bd217ac11282391ad2115c32140a1868a00e4331866d0bd6407468d831519da012484f82a107710046887801080d701ac0e1813e802344248858d2d0022016c3c680eb01ca331c66980ad00fa351c05040ad8bd217bc13592951a15004663287ad005e346c02180b719da052c50e80ed0efe004402dcd6301be05a466340118022346c05b8ced0296287401780430f5a03b43bf80d501f203d413d80d50f5a204c22a844908ae35946b08d6927aa1494309819b015a105c0698cd28023346c05b8ced0296287401780430f5a03b43bf80d500b6331c0b480111ac505a607080db1a5a17d466940118f5a02dc0768ced1a361f0440980f508aa112422b8d651ac235a429282110c26004420a40f5816e33b43d680f90dca1b742f586d702d235949c6917f1ac203d49ea4169816e33b43d681130dc61b5c0b481cd0a3e146c2b541cd82d2201c43940ed99da17ac2f6842f01da05143948d69086e35842138429094e12ac28f8d6719a606ac4394145885e1b9436e85eb0dae07346b2405b9a3602dc676814b143a010c017814502ca016a0e6c435271a230a0a2c0d50efe03cc076c8cf1ac5016e68d80b719da052c50e80f900861eb401786630cda016c69680ed19a605146ad829f06324edc0cd819f236233fa0a2c0ed19a603743bf842f0f5a1b9436e85eb0dae03d4099851f141645fc6b38d6103a210cc20584091ac612bc50f40f58336407a076c0dd0f2e201cae2405b8f2e016c66980d7140a571202dc05b01da356a02dcd1b016e33b40a58a1d00861f043d6802f0632083c9db81e3033e06b46858cff1ace00e446f919300b61dfa076c24924e902de3cb815b144e356c16188c51a5a02dc07a8cc701da334c0e68295019a007c09f40f5918a212c69640ed8f2e289c6ad82c3118a34b4076842f02b6346c021802f01ae57140cd81450ac635940a98a3681db02dc12481b9235d02de2f585ed00e2039c07a80ed19a6358c66380b70922125c54548c58cc619b415488c5054203940ad8a271ab619b433182a9118a0a840e681dc918b289c6ad88c501aa037406c8cc719a602140dc80cc918b346c5138d5b02b600bc33188f91ad2231447d81531aca06e43938145077e14e43b242c3944e356c0ad8d1b04f60b0c696828119a6073409f801f01ca0332467c43f27661ca46b242c384f6289c6ad88cf05861d8c6b542c38492346c01786630eca1c9446e8727058635a46b280d502a623ea467c27b119e0efa513cd1b144e071c13f8cd31a5a039c124827b0585289e1c486630cda289c696829f221e358c6b58a4914ee1db40c38aa5872e2b1253bc1bb03b1292635a87251ad1289e5138d6a946f28743bf4a2782b6346c021802f0e4a23746b48727045a35940a9877f144e0c346b14a2781be036c6638cd3036e408250ec22d11f235a2505c51f0bd617b429185271aca577c6b04a0583364a4247dc043045a1dfa47cc7251ad5237e2f482450bd610bc46f91ad1ad1237e63493a1086e03d400d8d6084cf334c0cd82672b8a4b3c08b405399c2235c68d86e50bd61b5c19080532c46)) (q (ReplayFast.packedGroup 6 0x127a45bc6fd2c3522be33f8251055e09ca453d1450dc243e4867488584aa0d74a8f485f8046009c0c243eb88760faa42bc8570dfe568a425c14f0265032612f80c9012d20c626884cb178d20960a985230356156c898887284f3062413c480786264eda3f2c3932a191f1633984888f830abca28431b87160c6a143c257050d1eee34d94b085cb1bd41724407880e3e141718e68817f1a1405f4773a53e0f3a385c1891da518b623c8f608bfb0b8c1708dca8beb0ab41cd8ffd2a95101e16e84068bcf0c84270c397057243fca3344b9808220ca259c6970d7112ae34b909688ff0aa483e41f9808207e220dc2a320c60a721d6c0412335038e071848c8537178c88d429983ee50f214bc26d1df90a4e373851a81cf1dbc1ec40e388ca1392067c35d2951030e03e80d7016e571205fc5e310c61f248b640918cce0a9a021c3d700be46e440484fb257a104201ec043007e3ae474a8dfb007a02440618da1017e1a3c82580e31d1e3b042f38e9d04d6230445f80cf0be63aec23f8eb6817f00fc6fd8eb9017e3aec07484e0817f02fc76080cf01cd02fe05f80c31b42024401e803f1bf6010c74a82410bfa17fc75b8e8f08ee22f413592731d39039e0618da11182238c04d88b6817f030c6d080431d2a3ae482580e31d1e3b0406788f711c617cc05f959f1d6d038e120844d0c3a190a061c03f262a37ea05fc449088e3aec23b8eb6812300fc6fd80e500863a5414c8eb505263a741e291091d49023e223959e807b00fc6fd80431d2a3ae467a8cf3007a01c40748ebb011e0a5c14c829b017e030c75a867527a645d476090fb019e479c48383ad1175023e01f8dfb007a03a475d80e31b42039c74e806f00863a5475c8221258a18747478ec104d6033c460403d807e37ec0218e951d7233d4679803d011e12cc0f580910435033e2fa86b51d39024675c80431d2a024430e8ec119ea00fc6fd803d011e108c67984b3049e12e444284ab1d7608f474e86b5119a23bc46d8717019e241c145c1bd27b5033e01f804307561a9414590650eb9024675c80431d2a00f467a803f1bf6023c67995a90965023e06880230042023c048904f29aa109a01ec03f1bf6010c74a8eb919ea33cc14b829305320a6c8c184b31d3a3ad433a80cf27a63b043168eb907c2116c01e88a711ca1c2c20d8fdb043243ec46d802b120e0e8c47084a382f60b5ca32441b807e010c022841b2a0e23f4483869f09451c2e45383e1007a45d42128217043201e40b392828c5b00fc6fd8eb90d6a3aec22492ac8beb010c74a803f2a5a37ea2f3c23d24e5138622484ab09c115be016803f1c69118e39e874107051116283850f0dd1105e2d2898e881315e44c7440785c239ca1dcc0d522be03541dc81df00ea01cc14a820287b34c1c4128f488773035488443998b0e32221a0c711059a0d02187c3d708210c263e2813085873ffc9db42958bd217ac32142918dea5592133c43f09ae20c42ab401988f204e2002c0190009092607e939484231b8c36b8516841f052c95242038dae1cc208bc15901e6045a0fcc14b2b5d07ce21a93fc839b03aca884019839a00620f1cd832c4e35e201dc06303bd006600c92ff0cd617a432d85ed07fa122c079915f0dc6413436b85170cb619ac2f485ed07fa00d4245401980761b8c2f485ed00ea01cc031806d02ce413400c83fc80b715ec02d41cd800a03ac8af81cc838f071c61b8587188507467ff8872839b03ac93481df00761b8c03a807300c6413400cc70b0031071e2c9857b1875006637186d707ea145c0af80190241070e8848730835b161c5704187985e38aa066c0cd1aea125c6b841799af605e4290852319dd05e66b7852719e105a60ac9240828b057c0da90dc822f06bc0eb40f59806161461b40cd893212746b640b7a5520272050c7bb02f1014e09987b51036156a008c319119100160028ce1006a0044029876f1ad5014e029866b0cb6121401bc5e7014200da056d4b9014502862bd8585184500de2f389ed0aee26b2008c1870022001467080370cda1b940af90e103b2077c0df81c100e201bc03080f119a6356c8238357053a34b41418290811b278c2c789a2810b16442c98c1880a7196c008800519c219ac0af90e103be33fc07580f3241e331c6a3819113450046335865b1ace004467f856d00a6331c246819113b6268c2eb8d4727ae359202dcc6f139e164c6394053800a4e9467040118cd61b8c6b3800519c2198c080801100a6331c7028087009201348ad885f030a33b426282c1141630d44764053800a3384008809900a619ac32d848d19a6359c3318d630982351c2ec84991805014e079800519c2014c0b181de80a7001467086e30dae144ca20403582be4432008c0471575003e0db93c6800b00d469680111a8a014c0028cc701d600d469680111a8a05442f585ef03b2066c0d981b9037a070467f8ced19a6359c07d8a0b02661ec40ef879b00e6087c9968d1a800b003c002818919fe016c035c1b303b1016e00880351a5a3514029c3c51ab500e6331866d0bd617bc9c49209036606c41518222806b004407a8d44801f00446a28235046234b4b118d0a800b02340088d4502a2001467680f9006a045c02d800e806b00446a285e90bde0b6c050400f81f201046b180111a8a054401785eb0bda1e7c3d287ab21a6) (ReplayFast.packedGroup 6 0x12fa003c497000e4c4c20944df81de113c26f504d8c0a412a823c7352429410e37f91f0a07b2104a5d503ba58a09046b450338d5a5202817d0fd0799408635995c69ce71acc73950198df218e461a92230c0e1aac8e4500b83da087a784c75315223c22801c5cf030e3eda7ffc075024235aa784cf0915253fde4e885b513b53d2657985b515ed29165228a6f14823d245304a91952216942d58a8c95232a6c2d08a9097271c44386870f17253a562688e949fd32f742d08be69a2751646894e45829a0c4c152416f82da2454abe8a1a82db05b40b7899082db05b40b989da9b5b18149ab4d979c8a365c0c68dac9c8b06440ca8e449fb715142e495fc9fab4da40e980e500f13d2612b906c983f18ac60f4e738196468a522c6970d4a29120f4c1e9040909b61368e729e1316d45474db79b6e16942d58b3e9b6f2d1c2da8b40852f2d4c5a685a1168909a6784829704d209bc6e24297852e36da77ec4e32b053bce58184cb15c53bb62e781bf11c93ae626884c913793ade4f589a5099626da75ac6f30bed3a96168933520e13a562658a7e90ab0b9442a85fa978b09bc2f98930977f20c45e28bec906320c45e184cf177d3a3e7698eed0d6a3bca739cf0704d63752734c0cb1149394e7f090b89c7738eca978bf09c7754e41d383a3158538d61578c1f050e2dca61ac639231d061e61a8187224a3242148c629052138ae37f82cf06fe472a702c36f181937ee2d895ec952b0b44100493192622a526dad44b28cd2a76165835b067524c654e89309b431ba428983e900092a762bd8a9c9b07330496f84e51afb01b419a4d7b85ae05ec1a84d799cda398c1888e529ae7086c11f82410e5935c6850821a88e71a5c12a82b907220d743ab8d47253a21ac23947ed86ea09543f64d6f80ea47e26b6c247049a0c2a6b5d58f0a2d2c2e34e869716150bde17b81fe8f1706443c54d69860e0b4410d4d6780824fa421a91989a3f03949e548cf806e305423888cf0b36347a029c14f00a52b761cb914d2be11e4ea0884770f252b6615c82ad15b10c262f486fb0dd102ce089851680173f8c7ee400984522b743cc80b30012002c1844183830652da6b2c1630a1a4aca0a0c1bb0281358e0e090f29ac3126405c4d5f86be419a46ccd5b105643c420788d89ab7169445087590b4a2284af6871123cd355e31c907e9aa305c48f64d4b8c764562369c6d30679351e12a8697057254cca364d43871a350a6a2c25706c21a6c159867b295e1fcc44995a10d92583a6a1c3612531146638185189a770e541e74d338e7256b2696c02d00620ae41384d23871a52b2690c7570f9228da43fc87f212a424242bd01d25810c5e18b852e82ef03f40cf817682b7056c0dc8856903b088411180770052109a34fc713081e1a7c2d9846109de207424f4d1f806e02146474d1da28a4402468d14511a1346e8a28d329a334514b17401ba28a006a68ad1452ba1344e8a2902e9a1f4514a8a4d0ba28a55aa088d1450221341e8a294789a0b45147fb4d01a28a444a67fd14525c133f68a29390830745140c14cfba28a3fa267ad145203133c68a291e499df45148f14641a28a1902676d145252d33a68a2900a99cf45149134ce5a28a4a0a670d14522f1337e8a2917a99b745148be4cd3a28a45da1f2d14507c933468a2911690d345144344ccba28a43e2663d145215533168a2909a997b45148594cb3a28a40ea015d145005501e68a2807898d31d040c0462d98d211ec3164c699b8611d46e0426d84da09a46da4c658dc6561c002487b8bc61bd4164887a8dbf1b8c36f86d92699208e0a68130835712642ec81ab09ae208ca004c3b87365112412c43f104930be39c91d68d0b058c97141f3808a07ca0abc2cf02ad0a463428290957719e455d4017a71e005a063c5c9018d22fe36f88be9177132c45d4c198e8247aa14ac457052902162bd808497fb0394846430382b20c0a1bec6f106f92fde2f58d1e977b11949c54bb782fa54da46fc0fb11bd0c3e218830e819311b406440a5844e02925d8c4f72ae52e3627b961496bf1a5caf34b5d81ae57125abc6ff23ed2ca637f91e8860f1bfc183403d808200f2588c1b126d90d9e1b394a69613199cabb4abd84b651ca55dc69521b52aa637f93629517413481e4a778dfe55d2524c73929b128de33f9358944f0e4c8ab4a1f872e515a478c35d11e1287637f935a94171bfc99b4a05871656224d6d14508b2092c88b4907835e488247ec1ab029603e4293800d273920962ed8824919b0ddc46648fb86d61b4247cc66d06ad23de348903e91df1be43a848e389e2238a476c4f10ac21572472c6590cbe12fa471c04d009215842a248e1a10e1c8c8ca41dd80c601840ee48df83164ee2185c6ff061514e629c921091bb056cad14875a1e221d246dc48d0916113c074c0e909c9236635185af09de118429485dd093d034e136818f01a5235e8a29408919f00dc4ed444582c6111497148cd86e20dd448f400d8f36205405a800d0821232633c867b1761231e0b091ba918b00b406f8780824b06ec09f40178a1a058c228856b0e421ca400b8125256a13dc0874555808a15542a69202918713c489c48c181961acc1d891b2818f451435984230c4e56940638219215645e409e8548917f058c28392e2917b1a64421881f0996474a45dc45d0d32))) (q (q (ReplayFast.packedGroup 6 0x3dbc72e8e0f1b863da445c8e9a97eb587c1c14b81a0564fca5bfc4250052086a17ac16320b60bd4222499d9d6e3ae4267899c8857112c2154b238a16121a58dc15d2261295e0b1919c94a31ad46d74a4f94a2295c529869f149d2ad634b8c48956349c41ad8bf51e8e29d2557cef71e720b8472c4a5f85720acc51c44d3956a2acc557869f1561101e57b858315ad0dc65d584cf170507e60fc8407057649c41b884cf289e2f2a15dd12d1d2d07e6a8e82bb0d6a134c0fc48c99646133c592478b9d423dfc18c8f1c86c723241b18b1f16262c6458d83610f150d8e1b184cf1702297c4248b7e86c72e9c5b48a6306c62eaa0d2c1a50d7f547452085792301069635f8e09034a49c416f8b39099e2d420d2cf4f1d96069470546c18d82445a68ac32307263cea3c5c62b226509be74d8f4b1d9e3dbc6e18efb1b3a09bc3c544079dfe3d4416e8f4083f3101c72881f91d210a2e03b806705163452704cf3f1d9206947044e4f87823cf21f3c02b197a0f9a061c0c31bb5384e7098f7896b72d6c7338e6f05c23c1a5adce6705be0b747274b4396722d6c5a5869f16853c0e378960e9ccf3c0c73382e31f013ac63469468983f07fc9638f64965708fc80548e5aa7a133c595460d8dae3192303c6070c1a307c4724e939d263e2475883151e553a4e78f8ea306223a4a78fc31306323c7a149c6db0525463633095f883db07b401551838d5e45f6260917b897a11ac214446f8b8612f42374df39be63a6a8bcd0fb22ef1ac48d14c1f83fe00a40f285c2887b307c21e41e983d208147b2c5ef0dd1307e21c84411ec9307660f8c1c86e345dc3158371194d45de1b88ca0a2eb012c11e80788d8301546ce86c0a11b42342a251738cc2096c912479388721e4a3c8c7a50f22503a88bce5d1ee23d8479e91171d3545c60258078887b3dc421e8f60a22f08e488b4d6b8dda554200ec51b1ad6007403c515baa321dc26e3c315065d367606b80df1c1d1b066c78d871b8e370c6ce80db0d81403e663900e8b3b15b42ce4df399b23cf41898f568d8311040fc46bf9c7a39746f981a51cbd191636086450d7d290615c82b314812e4e34b959917265792229c45307b6023c31c842681c7038c2735133a2aa1bb48994a3d85720acc51e515795b228ee1598a3a9de72b4c7798ad6a28b12049f55139809a111c03c51318e7e4c6205bc0b72801449607c8134a237472421283e387c6146a88bc43d03f137c613f82831be11e2e07e81a10f1519066628640a2271bec30350db8b5616844f24db7a1b61e3a14bcdb7052d1dd6020802f03f21dd427d87ab0ad6147c439480f90e64984407510582ce4aca881c167220303940ef50ff8042507287cc73f0e7a1dc287acbe707162e92879c43907ae1e4a815c2f308893c8624b800326260c3a78cc0df0eea1e0c3ca878f2802132404f4f13837248820adc1b92056056a116cf19045a08dc1148f20845b3c64789822d1e813c661158239046a3c6286dc23929cd42360e285409f2748640154ed99e7e3e3c35a8f929d6b2ea41d58b029d4b49dc4ab835d123d002614080089c5b40448af4e17987e2f1c571831b16f938060de92649bcb361c6f981891c0123f6219849511f90276aee809c9b9b373470b8ed9033a030a690c50308f606544cf48b9893a4232385c70b08f211d46f248a18ede1be43a486590dc20762385cfc908f637a2370c76503821d9a30ace15092e3db22fcd6170932125471645f78e163722096c9eb025a4c6c9bd82f1935615dc4f0412d882e42ac3b78981126a27ac4ff91411fe222e2021c41721563a940218981126a450487788a3117227aa021cea503e2105c69090db11421de444e88290fbe227c421885d226e3a9434b86e10dca1b9c17e81f1082e42ac16882c70db61c44ac682f1266a412c100873100ee01cc112854b0efa22a4498892f0cf204b44939035008624ca096c5af099e177a021c62b0c2a56649a385f70bf23ad49ee84d509a61b1c02185ab025a14aa178c2f117b1436e75281f1082e5844690c697124209541ae8d20917322e438890f5246e54fc85385ab0b5e245c4a789f713aa031c4de50b38b4a273a752cea5130207c420b90ab058e248412a835d29ed3a9637086e50dce0bf417881f1082e42cc3b7901b1d4942ce4ff89390efb09541ae91410efa28da20bc2cf1322105c4c58575131d105e86d82cf132242cc4cc876f1336265c4c782cf215625bc20b88a31ff642cc4cc8577130e50fc1ac94a71245436e167898f13220b3c85989990aea262c9bd8577130d433e1f7802a882f1c44a9f884d246e24fc2d5890f082e2632859c2cf13220b3c20450ab859e42cc4b794f1059e42cc4b790ab072e266c97a898f132215e43b78998882f541c20b899aa16742cc86d838b12f615e44bc50b3a15642cc86790f18ede4bd286dc38b1305433e1c5838d127925064a58577128142ce1c58391130942ae855838f07162432855c2cf121e0e544b74fe782e620dc80692011fcd427e15c8a3ea1371694af8871110f6226a84ac8d11831235e0b280f311ad229e37288a686c70d8c12a82cb1fe6222c806833b11221f6444987cd05ca0f148b650938dfe553a1b4c25506d241b2848c10124b934760238d1ca11b035c47e41e783ce07fa029c0fd087e014a835c6db0dce144a209c66b0cc6) (ReplayFast.packedGroup 6 0x3de46db80189f830a046dc4fad8dfa1cb24a2c57512891e4606f87909f272ca41c24f899fa64ba47bd4e57994e161c6454e479b9206547304e43a10e1144233950896131accaaf94168eeb391c7218e891bda3e547618f7b1fa6112c2668e57161208d43ba4f719ad234846bc4f699f863e541e28f7a9ecb35a40ca8d789ec33a240ca8dec9e833b245de4e478bf2390e7618ded1de238e40578fd29c7b4bec5894a919e122a445514d7f8e0e4caa6bacd751a6a1ad46bf4e37a10a42242594df38bda17ac33586632bc1378e2ec8df31cb936ae6128c150b6a30426d1cfb71f823d6a6cccd991bc611d46f34d9988f211ec7e3429f8cb2198414f4d958b2615ec57d4d8f9b1e27bc86d89d89b1f3fdc86d90b294a34d9c9eb92e51b1e29446d581951c85294652881951c7a1ad47234a5194a2368a6c7cd8f032206346ca4d8f831a06446c786b51b3138467178e110d6a38da760d2e51b2d3a7674e8ebb0d6a3b02743ce5f1d0e1ad47404f3f9e9e3eb435a8fa680333dbc70880191b89010e1828043209114b63878755215a14b279ed2c504460b441834f2b82024dc416781849df74f045ae8daa96e315ec2c88b7083db013481a841f03d93bce0cc81931b45394699886bc9bd32eb41918b529b3b19e433f8930885310a449841e983d2081a5c0c18d1df517e62fc8fcf2c2d2c6606d80e11c2901ae972806a91733dc445c84371ed12c2606e8d9c91b719ec845960e80d701ac58c8fed0eca236c5c086670cb240448828e50952b44fc93d48db80d62c647f6876517021cfc7798a9511b61da416781b30301236e33386690cb2123458488db07de01844648cfc952b01ac58c8fed0eca2e0454a8569066a01ac58c86fd17021d947f691db0e5a199c32c848d1bd22c22779c6630a163bd25c0cb1900d63cac3b24aaf82c62e0216ec2dd155d12fe228808f07ba12fa184c309290938d656b8e35178538c62c7857715f5101e2038b049bd30fe495f4d8781be038406d8d86906320c41c68ef2813b38c46f4807d01393cae32c8d369e3f140c7b04b19a1c22c6278ed0f722ed3c1e35a8fc888cf121c34890870916119c1ff45c58b8a248c1ba89989d4f07ac10d4e57829605447534e4b88ca505a16fd11507b10b7616f8e5705ba392a77fc6d70dca1b8c66d4b199632076277dc195032e369a0c5c1890316376277bc6b51f893bd632c9596949749dc1b98a4a963301ac58c86e122be3b2607980eb25f93af618a83191e753a2e159832328293a0e1e08f5e9c1f06747704b19963201ac964859500d62c6437e874d006d37be2878e089af337246f786b51bd135a67308e8b0d6a3a0a69bd02d006d319673085031ecd2d6e374872d05d645725a1c2b325992c8ea8e8a410aee455a58ccb1903b12c6e8518384813b3af4741809d1bd12c6603581c10ece19a44508b13a9e60e12558c749006d2a2e3068b22949f547449dc57b1481141e23290ca80d701ac0ec44d38b264602214c62b12650bd624392fb08ca114454583db09750a2e2328691091501ae035828b02ce1c8c2e686af0e7e134c0ef93d720ae141c038806f01ca2ef43939183085253f417a94ab1c1e35a49f9428b8b9a509c808828a89a7059c391806b0b9a1abc0ef93d726ce01c40728bbd0e4e5764260918329fa0b0432f94ab070a4b1418292c1119e134c49d4a39829a3a8a234c4872c521144410846903091f1633087c488d3121c0118469225d2326234809689a71afc5588aae80d701ac0734485859e56ea171c35f06ee0dcc53a406ba5ca01aa046c65b0cd61212035c06b0a1a023401a8486834b196c335848c80d70694822806a83d328e4824406b811a07a403581a484df233449b836d12d501ae03593d725fa1db20d2d2e505c6023439191350e4e06948248a3900de457a0d2c7230e4e1dbc04681e905c6134c46491350ace1bf4632911b1636542c3a9854b22be03949eb81d926ce01bc1db8207034a09bc5ad826d149d2a560378b0891931db458480f325f9134e17181e926de46ac3b642e38e461dbc393873f070a4dbc17141e9a1c207a21f3ccc5219e0f9a1b1cd7b028507e69bb8d7b1f2507a60fc808d0ba21c8c393876f0ec61d7c2b386fd22be03949eb9367037601bc075873f05c644d42a58c65090e4bec88d85050a1653cc151950b147207a48058b5b1d262d0c5898b192bd6134a116c0e505462294339920e83f3457c075806f011a17440dd936701ca131c39f87230e4e1dbc3b182e30ebe44d42b386fd09f6319424392fb22360fa428594f30546542c805822d147247341b188c903f224ea51cca950609232680591cd06c634dc4648c4914be23c451c4d37a4ee35e472682e10f1502363b78037919e00dc04689da97eb290431689a2860319b418042e3870a0b8c33694f285c70e141c382cf04c253cc594850b17ea198467891971a6d0b7e55782e305be3bd2751c315001137366e68ea29d43058c95d4e9b85a20c2a1efc45107be043a748c6791941399e37895509ca348ac2444e099c121112707c73f0bd640a4704c2f314ad10a62f685eb0cd610a470448cf810a233a49dc95512ca24ec4ab944d12d5382635793252bc5244e48889130aee2452209d3870825246648989150af224626d7ce5d03163b3a624c2b3071a0d7c7a24bf586162fd221ec43d1173)) (q (ReplayFast.packedGroup 6 0x34c2171c2e30b893bfe03a92a29df708dc8694ef78dfa47ea77acc911d9f161c4f74ebb97be161c4c84ea386ee0d844c84ea191a62fc273dcee71cf606246ef4e9d9c5e3dbc7c78f311d463aea744cef11bda06247444e8f8b2615ec64c4e559d7226aa701ca930b0a29ea6ffcc250b0a32426f8c39b229a552a6c5c57b0b22305a626cc29099231326c2cdf104ff362c13f82831b09362e7e08d8a9be337c40c48df59bea09fc1418dfe9beb380c1408ec69be337c472a82811be92936170826b14990e668aa839888f71a3ca344475800a11ec23a8cc89cef22743ec889f226e07dc2fd95b705d138c65f6839119592b6e7e88fd70c263cda56ace3115aa15e456d4e5d8af2305a6aece3b1ab9391e023804d0979390e3b790a29c6b2bb4631944d17112eee4788bba9c471d9c32c87489c2715d42c58c989c230ed4a934c05980a31aa703cbe315f2419c5d04de398a20ea45124dcd98aa370e2c989c29b6f0e5c5b34d61871a5682698c33100f134862b080191a623482615c58d185534c62b08019263630ac00c85610b1a4c6a695c57b169134864f58c1d983a317268cc32315b933ee62e89c9185715ec6294c1d8b023232604c58b2af530162bc8c5280334d9c00c413982724aa45ae4b5f8cde4d0217acb5f05ea133c6024bf5850e311a5d8cae115c52d7e26882f495df3cbc13f82831c0d29463d78872949f0b541688380942f285c76740078866001a2fbc5f71cc1285e6e181891cb9284e7718ddb031239da218c5cb23b510561eb84310829231e0c48e8e917321cc00687b090cb284c2d78a1690630b1c20b90ab0679207615982868eeb1a3ca4f45a78b4e27bc2de89da8b4f169c2d889e48e0306f468c46c1a4163cf21efc50507bd1a0639c949c8cbb1a04899456581b63582239c67d08e5152608188c6822b0dbc08a44cd82964c32209c4131f910c06331830085ef052c8924245848a0bda235c46b1761131634d94ae88cf1c049034111804a044216cc5c905b110f61c9886486571d0467d42f5988a132c61242df9dee3eea0d2c4bd087a13040268cfe81870c8c76c401983b2006406182f90ac24de2086d1150afa2692061c5610032550c9eb87270e520f6472191150219030632e8aeb26522bba01cc65920590066972856101821654881873d0182069400c8039272e457c1bf806f0d0a2284336866327120a841dd8b23018634c44188d2a834b115406093cc82c7199433784c48183158400c81a50182058c9358123020a3e4a0d2c5610e7a1a14060d629034900662b08018817302e456b858515ed02e62c8857b15a9006616f8019018215940ef401981720b7c2e482f50032119c2ca42df85be159488042df87b200e400c80b9205a228472184871172059c243819b038206e416f8ae7090e1c2c40e82b914f50b7e7838774821b3dc46db40b98032043452780c105be4f7a00cc03900324f5c05c91030187172425e853b03a502e69eb90f90032172438d8039037a06e425e804d0a66336c1a180b90ee21d842608cff070502e60de84bd009a43e438d81b919b60d0c3b7838119fe43341dd4019a20602e497787230072457c06a80c30376294400c8f0711420f6200cce111d0e3b646d1803f005e05441e280188187457c030806f01724bbc87c87230e3600e40cd81d31dfe172c29890530ee21d1c5288eff06560e048e6826105ae1824a359509133a030c3608f1f1cb9030e15c80c2865742ac84982d305a21824a359509133a3ecc6ed8d211ced030e15980c3078a3732061c0c31c4502e61ec88a1033600e40e081b90a3e02e2107d1dd2826152205cc72325de29448af80d51e0e00f474e8e111d0e3b640a5802f10e6083c00c87b106560acc3cd90d31df6133405c40398362158401c43fba05a0e1201cc03907f6293e2e483d908cf41c4843902d222a196432f84c1098a4adc21192be87f70fec2b18ea1007206cc97283d9205a119c45cc8a5164620767b98e471339182e7af8e9f06263d0a234c61d10390fee01c810d85be137201cc1b11f9a1584073915f0e464f5c87c806f0e364b940d981b5035e066c1ac87710e8e00e437286e7069204349a0854908d2061420294130042444c1c09063053a0fec91d860b16462b9c3168e3514f5182e8558bf52776368c2ba8b231bc50fee14e816b1f9e2c8c573862d1c7629ec4758bc2807301bc03892e527ae06d421e803906160dfc42f846907f64bdc912443d897a3f248a34039836601c403792e527ae06d40d78fcf11720a7401c86e909ee14cc8e78ef5203a0fec305843d149e2d7c07a862d183a384a21ec43d16bf2b9c15c8a850b2e29ea573c57b0b22163460448b9835e06d40d993d700c24b941ac838115ce14cc7e788b916be3de41598a4f185616045c38c61181a2cf2615cb47173638146484a4f8af6133c2c68c2a9173293c45c4fcf9e0e3a7476c8da3062625ec4ba857512f13f362b08ea09f9319ac33184c09f8f172425e4fc58e8248a2573c7410692346c3744ae195ce16bc2d28ae095cf2bf42d18ae69deb0a748e791a320c6418477a8029021d3de67bc857b0b1a2ba27bccaf70b022baa783cf071ef227042d289b49ef3168c2d789e49e0f27bc4db85b913b536de7e68f071ecd197632e85750b162bea32ecaf70afe2c1217ad49f25fa197417a40199ede) (q (ReplayFast.packedGroup 6 0x1c6c1e389eb06be2fb21e3ced9078e237c7b78ed1031e3ada38dcfa71e7e3e8c38d8e1e89630eec8af901127ae06cc0e081bd071253940c38a3926f612c251cd3d725ca330c8af9011226a1bf403890f90ee250fc7048ec12236473c9df452d9c3e3e0c7568f4f07823c9a258d1351f12346c25840b9a7ae02e21e0c0d914710d8e296866d0e8214b437283568173457c072807101720d8c1e090fb23050f0605c915f06c655846f9901100de01c49b381670782307c62481691ed2436c86782b30c163d7c1cd8bac98931d042964c1f878202e48af83632ac24d9c2e18f688c0f3b446e281891cbd170e75090db219e0accad943c1a2be02e41b194592ac237cc80886fd01ca0184037807125ca4d9c0b3872321f2456c1e0852d02fa170c6b483491c12142c5458d99203a30945b98ad70756368a2e1d0f90dfa436c86782b30b860d24704850b151618b46d545c38dfa20849bb8cbd0dd22ca41958f2b0c0e0a5c60f82dc8a5b1bf498c8fd487830d8c8af901126ce43e40b387230172516420295611be61bf4072806f00e24b942a585c31faa04ac624852d078235e61ac8e091aeb365c753452d98f632b458186a50a590f066d18ed907823cfa624cea11b1e436c867838d18920acc704949686c73e3c1b14d1b9c2632aa64fd06301790d8e1b180b926ce061c7b44363a2be404437e806100de4b949b380b902ce43e43b88c9f030e0d8c0be8d1b1ad20dfc1a48e090a162a2c6cc8c2518422dcc53d9455165d35a6a1f9377197a2ca481c8bd91b9e35e21b1c77122be01bc03880b902ce3f541b1835906fe01446b48d5d9d823a9a64fd15f26ce43e439190110dfa039497280b91aba327c0c3885f27fe389c7188ed91aea38247438e3b13de0e444c84e3b878a06546e24c9fa2be4d9c39180e5030e217c9ff8c9f1c76389e6d18e271881327e8af80e526ce327a6bcc2691c0535a68af936721f2404437e80e500de35a26aed15f202202e40c3806f02ce01c47ea90f90dfa35e46ae93189af3457c80886fd01ca01bc9b38d6982ce0a749c4931896bf2fbc30fc58717bd170e25e844b1be6217c2e195df0c3e130432f8b5e8ccb199433784c09a6f1bfc39648c78db21cb205cd3d70171111676d8e6d0312374a05cc4450e46457c0379367017206d40df88c700d6173487b8f1d24a231ec6208bed17522c0c3538ca4918f457c222872301aa02e40da81bf0376173c96484912a823e7c7c38ee11d5e391471044459f1e111225fc587195511160dd81bf036a02e48af90110b9e3eb40cd915b2002457c808943f26ce43e420980d500de4b9464f8fdf17b219647e084bf088a0dcc70144459f82231c69b8444918f07a44634d379c7646fc69b4c9f914a4412463c3051c9a293464f88c71b663f3435a839107f63b2a69bcf231e8a3dfc7548a391c3517862f08ca8918f3e141e28f508e37125c62046038e061d2a28dcdcb1cc6062476a40b9a7ae02e2258d16b215627ba1fdcc9102e22fc216fc2df1ebd0f8e6b488c71af102e67c7936725ca02e425883fb22be404487c871b0b9e06fc14e804b036a41f43598b0901920a8c1f1838103d6107c65e8cfd0c050fee2e79367037e229483e83fa896306fc7c784b126ce146c6b28487114a34da28dd0f9155d12c620985ce81734b942588d65090e3e3c1ac859f1d4e02e46ff8beb1f7112c69728f8f26ce06d40df851b22be1c8c03785cf21f238f48ad83590b3e1d1c25882211d4e449405c839b1bfd3a9e4f789eb17d6252a1f1d5df1fca0f8a258d0350d5618842588ea7209d146e7c785cf25ca3e3c9b381b5037e457c03090110dfa447c71e8037210e1d2425f8eed0a360a4c7408fc11f5a4afc30e8e3b224b02e46c294969c7b0a2c71e511f8cb24bf4558511780d61b8497e901c9f7332342c28c209f1f01ac4508cab1e0b27ac709c58719190a9606b82a4980b384c6024e8199e20d5a6e7c1e905fa081a6d9cf4b1f360f147c04a4d949a3d126c6c6d70dca1b8c6d04a4d9ba63dfc7cb8e6d149a3c123c5c235046e3e1203ac075254d17f6191878a861b364c2fe8db2849751c4186824b0e61237e6e78dd7078e3712069cf6f1dd63e9c6f38e8101a63e3a3bac07f01023632069c8df249e034a1ffc3ff0eea4772464c25f11910f9e985835304c60f9a7d9c5dd1f753c367dc8f0d1f36376c5e28fb2a20b23bc3b8471f8e3e1ba2411c313104502de03e80b6a20728cc515c5871455440665e91fb0055436e8748caca19f3d2458350b39fe6447a856caa314c60e8c5384e9594f63a5454f4341991e31f45f78bab02e20d02855c9ed13a226444bd89eb13b6279c277870f059a219c2f186ed23693bd677a8cae8803100c2008077279d11f6077942b23c211f27f4c8d31fd1079e11d81e726c139564ce8e54a1271c3c3888976989b0bd4626508b84320a9a132c67501120992838c2190541418611f8ea6a0931d441ec502b8e1e1c445c8501d991a30842c289ea9c07380c4974bc397be16145e14ff78d2e55b42b94fd793d6258c7e7d45512f53f067e089909f9b2fb45f48b2528ee29c27e0c9ef13d62694239892e9f270dcc5484f71925225d44ae94551391072e71581cb23e53cf634888ee9e6315dc4d74f2f86ba095434b877385721dca78fc6ef2c1d34c617a8cac8fdb1a243f645c58666) (ReplayFast.packedGroup 6 0xf8c277857308b6118484a8a7f28aa2df21f1c3e3152509a6701945504d22dca1e3c3590d2e551c42d8e050b6a2fac56141e787b20d8c68d870f013a079c37f803d0d2e550425883b128b61dc401b86710eaa4cf41e38bab15421384190872e8ce30ec412e859f030e41f42329361219a08f4a3844b1aa8212c4582912117d5079e0f3847b98f62d0454794551721079ea92809d0ce2346c0f38036853720f441d885d0536328489a912b0c5255720f3c697076240ac39b871b17562d448908c8f0eaa13bc44d887b213a328438383f903ea44d42ff847b1d8a09840f3816b2926310a38dc6970cf61e0c3aa87d70e351e0e34b859f030e0a5c78490b308ca41f444990cd05525232338d02b2a4a1cdc01b8d1b0ce22eac5a88b05191e2a8485783ab055e13bc33f889b1c6e21ec3149135194119c63c186710b6a0a5c7a4883917351f467d58eaf0a463eba1b3d0170fa2487a04ec367013a2f442c08bde86cf0274271809d07220d9c60e4879a87653d443c43fb8cfa22f204ec3fb007a02745f88ea117b61c3c3818bed0d2e1d5444f8843178650fc1ac8a71095618a45b48cf3a9121382475caf715e62b8c0b8961287f70d7c1fd446f87024b221fdc46f195a2eb41c583fb11d62a8a237ce1908de40ac63d8b9118de42147f88a0488df0d9c86d846e86cf40ac842889b114642747fd8366998f2b8c8338b7c8d1308248374341a2aa1d143448930813b3bd45af8cc707120d04709836b198e0e2434b867b205602748e8889b0d921fbc19e817119e519162638644998f55143b88d4917e22eb41c58cc69a931dc4aa28e19198d34d6378904699e72e6cab88a9299ab13fc73a4cc7870a3e7a652c6fb269d322e9a289e68ed717348ad876a9893323c2d98c42983f2f7c2d98bc697ef2eac653828716092d6e57b8b9b050e322a28ec257071a1472198d4c706612ac65cd8af719161a9c61b4a3997363224a268af6943f0ae438786970eaa228c7fd83912a260f3a47cc2c71ac1237e38b82cd10f9216e57b8b4717360acc702436786ce2a3ca5d8a928963161c25843c79136161c3bb83c690730eac37894348f071a5c92346718ce2226c3bb8e130e373c0c34fc587168d19c64338eb50eb5170e2c38b9a89c731842c08c90897f0e448c8875a89632bdc8398a9288df40f464643e3a8aa2e6a1f0c39106ce2a4a1e3d15519110d8e637858718f90cc6a608ac285db16cc62041ed98f6346ca7e8b030ede57643b491db18820ed46528ba90d4e2fb205cc72d06622d6a04ed08526661c3c5c8403d807a1c9c04e92e527ae445a04ec03d0e521c9c9b393d722be01bc390809d071207040d981ed030e02e47c489eb191a457492b84be83db02748af80e503824f5c01e87270e420f8205cc1871f1227ac63d8cad17da3104646870f1dfa52ea04ed15f20220394030806f25ca4d9c9eb803d0e421ca4393809d0b3e06d42e7841303da02e4069c0d301871b9c74040b98172030c39e92c906b238241f18ea681730e14aa080b883db2c2414e86b301920a8c338825b197a1ba4805915d16b607b41768a1c81a7034c37288f881a72ca48ae409da2be4044072806f00e24d9c9eb803d0e421ca43938167013a1d041b1816b01a60f1c1f0cf4128362ac21e3c1871f1231ec6568c41191a2c0c38784ef08c220e442d40d3813a00f48af87290e4e4d9c9eb80e520fa41ec0c38ec91f12407204ec03d0e521c9c9b393d7013a170c7c480c393d631ec6568bed191a2c0c1af900681733e7c7d48fb11ea61ad4718409daac6061c7c489eb18f632b47188bed191a502c387875d09c652ea01ec0b9007a457c80893d7076a0ec40d981c1037a0274a0d8f4101861c8cae9803681874f5ca0d8df322be40447d6915f20221bf497293d70e824d9c06180d32209030e3a090db219e36ac15991050686142c316409d817206f40e081b326ce00f41da93d725ca457c0309011076206e40cd8187013a033406140d386b238246ae40cd9a92335469a8cf307822fda061c1870dfa1d046bc81870dfa1d04677926f14ae034c6cb8eb6813b02e40de81c126ce00f41da93d725ca457c8088187076206e40cd809d1ef63b0c71c8f951f5a0f0479b9051258a17e47888a7e813b02e401e93d725ca330c1da915f20221bf41d88741013a1dc201ed3671f1e00f204ed15f20224b940d981c11d9250fc5de83591c12061c6ba403da2be035497293d7017206e40d981c1037a066c1dd80c30e4600f404e9459219a4144a24409da2be58b439190110dfa13ec06a92e527ae00dc39e80cd06b238241e389ef13d625ec75b89912b0202721e3c1871d1103369648036807b09eca728187007a3f4c7788ec31bda38e47ca8f7b2782053401683c1046a1e6479b878320a210cc7e840c3a2be40447d680b9071206f40e081b327ae4b948af901109620eec37e806100e243e40668df328b2506c86680c907c245ec2378219197a331c374905b05a644141ac83c71b2e27ac4bd80c312c50f1e7508d8f1b560a5c6ff85851736287c19192f084d316145cd40cda7ae43e48af901100de01c4972818704d203342f591cf1c12446a066d2e527ae152c21583c71d8235945578d9919aa033460143c793b627444db8eb70d3e27a2134c1870ee20f1c8e793ff239200a48ca8d99040209a453d43c78856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c4c889d113da15fc4e28037225625ec6b589e683970e346a240b3813a02cc0e583b500731dbc01c8766839702cc04e95db049602cc04e803d03962e445ed876f0df21cbc97a835f064207b20e5c0b3013a0cc404e80b304960d8c01e84ef0ede1be439792f506420d7c0e585b31c2d0d8e5ef876f25ea2ac2198c76f06c50a6e4379482849702cc04e829b18f62f6c63795db013a02cc39d86a91862118434c8b91140a0e2c3f987d504960edc579825720d25554104948118ed0a6e04e80b32bb60274059803d05360e241db876f0df2476c395859f0c5218e419884ef03960d8e88a8bc283970d7c0b881cb0fea20fc2b98461222a03d2198cbdf191a2e6c61b8af719121cec34c8d5f0566095c33c87f30faa210caaa927b05cf124c35d429b813a02cc125c76f21ed07b65ed8c7906362bca0e5c1cb02e20cc20f3ccc7178d045634781e681670f6468d8115013a4d4c1da80b318fa323c5d58c430e7211841258ca705362d441678aa10cfe10f458286b104ba431c924816b039207b4153958b10790a6e04e9353188631f42078717191e1ce4277847b076a0b2419182e7160a09741be883d0536207c45d8c2285cf1c5c106839321d641ba125c09d26a6310c34c8bab11e60ed42f586a904960b3c5948aa109ea3a04279867f02d605f401581ed107a210c88c82e71609092e04e83b50d5231f45d58717191e1ce42779353188611ec37e803d16a25494164824b04ba0d8c1bec1ed02d653ca1b1c83d05360fec611424b97562d44164832321ee31f438b851d160a1c9431c82b3072632846a083cb0dea2002059d5410dfa045404e9353076a1cfc01e80b3059e0df41b186b104ba431ca3e924903920a8c9f8824b006e161c72b933d090e32241f4862b0cb90d8eaa382bf0dfa4ce41b18587038e395c6d08b9b081e13cc1c9842d1ea90df604e83b501660b3c37e86a928de43ec8148e8119e205f40e48cbd06fa422c99c437d806e161c8958b9b15260e641c9921711250b9e1c9921681671cd437e803d0b860d8c2c38e57168e2e6c378837d06460b2444894b50fb213a405982e68b8702749a983b50d5243ec2cf80370b0e44ac1cc88910fb2224c5a38c3717360c8c1fd82c9182a44ac54982e519111476398950b2956330411f8b7e822b04541ec4349903a316a08ac11519562fbc6478171013a00f4aa28bab059a28141c587f30fea20fc0f686af2a362c1412b82b31a462fdc1908ca5055f3a4426241158c3e0454aa282af06920e2c2e14349813a546c01e83b70e7e0d241b180370b0e071c72b8b9b081e12c427484f30c8e10b43768f99267a3222258cd8d0dfe1ba428b851305e647247cc4349806e161c8958b9b19121bb4a6d8a92855f55147098587055e2bdc1598b5a855f00dc2c3912b1471045608a83d883db11ec25841cb95ee419c5cd41158dfa0274a9a803d039653f4a8d859f022a31ec5f68cab169e2ea47338c8c822b0abc5af8115191e2eac0b88a050fee12c208ac1150b85072e0e585cd27b60e240f682af06922fbc5828e8b17550d2633d837d111640341a48acd22922da21a4d23319ae2bda157c69f16a1072e68d81cb055e11ec1a4869e88f7312463e43498cf621e499c42af983e2f6a0e5c2af03961a7a157cc7d17de323c5828c4302e213bc230851c83970df4445861f201a20dc1658d6111d504561c59004813b0d2408a809d13de274438789eb0d2e19c41bf947d1296363c4ed8755113e24bc3ea88430cfe0abc35e839b217602ac0e589c50afa11ec4d241cb898e0dfca1f90430396506c75b4671813a17864f784e39fae24ba1a4c09d132227444f789eb1b1e287c4974115813a27b44f789d113d61a5c6c789db10ce15fc2c1889f113627144d288430eee24bcaa0909722aa322a04ec09d0ce21c6c3489043022a0274338871b069231fc5a9836f007a138c5518cad05722d4c3488bad0e2e0b2419185e1160e09441c992550d361f84651820d226a18e465445e195462d4c1d8946504c241ac0f383e910aa328a1a4c115013a19c438d8aa3195a0ae4648817d02f605ac5a9836f0d2223d43a0803d0df216044778c6106960d2488085e108ca40fc654884919460fe42838f6b091917865518cad0cfe31fc64884ef16a6061c62284610d3215cc41e87cd10861ae43149135194617843e08abd160d1c6e08a8ef48ce304546ff44b198fa323cb098c4284d30c8c44141e787f21c1ca344115813a079c08a8269191a161423d8c2084d302740f3811504d211ee3489042878f036c9f7928884d3027408a81e706fe51f4aa382bf090a380c1b98dbd013636ac5f58ad6822b11ec08a8269169d0de6232909484d32a7c1bc90e91a322ea208ac269022a2cf42c08b46822b1a5c1f1914b113a1f6408a94550b022e1a08aca85022a298a134c6970e1e079c01e870304d20a5c52a875506e6227c42184ab0c5233cc58b4269878e02740f38741007a09a4a1f835909622344a3290c90c9b057c9f944b18d2e1c3caa38e0510b6298c561914b0cfe09441cd889f1c6e1f34314916d226a2e9a1e3c1e70d2e1c3c0b583c7052e29545a3875506e619fc15c84ef0c9a226c2c287c910d6427459786bd0ae61a44263865508b6523c24543c783ce0f1ca1f8268878f05ac04e81e70d2e1c3c1e382690d2219c43aa889b213a) (ReplayFast.packedGroup 6 0xc0235ec3c11e491ae66268d3086571584278908d02fa0caa30fc76f0c3d1a9e21f87848c3f0f6400485cb09e2572c2b086fd00a2145a2feca5f29a5170e34888672835134e9bb92f6865b0cb4a9e448f86be292a073c0e714be23946d98e4f1e190fbe6c58fb88773151c8b18543089a53aa1b3d5cb07b100262e1800881cf296455b8b1d16b2039c1b38b3087073b7c73881891bad002605980090da90cb64728b368603146c1f383c50889039e58e8393156d021635c8ee080eb057c8ce405b80de35f2004c05b0d4e039c02d86a7039e0c04a7e82bf0ede00e41b7873f0336338c03a83b5036606f40dc8383010a34fc1dc8ceb199e4e24692832d0646002468b40858706338c0e782bf06de193426982dd07ce43fc0ff407580b61a9c042876f00720c0467186fd039e53f415f873f033654643b690fb0cc608841f78075070e123a296d2bf1bee077a247c36f0a5a17f4b018593172d01d637e939f01ca077c8af80750e62123c1fc8df687df056498c43e79cb236f40c48eca8603016c353876f07b20dbc02d86a70ec606fc042876f0ebe06d401d838719c60c0401c83e707dd0c066a683011a7e0afc1e28d2487df338c1c3873f0c9a0fbca8b836f05460a7412f823b283a0c3472682dd04d6164c534944f14e90fbe39f861f057e1934671838707de134c16e43ef8dfa1cc46d6851487cf06d46bd937706a607e41f38cc50cc2098c1f7941d0912483c81846b9831639d2353c05b010a228467186e107b2459c76481de8c3f01ac74744c9982e132461c4085810a170e02d876f08de40b41da920488ff0e2c1c68ad3158902160428038852f0acca4d405b80b60a5c34f803880b70a5c01c86d5052e00e402d836f0b5634642c9857b17450a5e14b80b288f71c5423d403b80c200ea23dc6a10c3d0de6af883971ff90a5e14b8855052e0de42bd8c9a86f315ec1bc836f052e2bf415994ef079e1ffc54d867f05661a6c3e68843115e514c35c81f12b7232521bcc2970d760dbc14b85c30af60de461e8a9b099e1a6415c867f0d7a21dc7fd847b07a50a5e23f86a708fe34ac23f8297100215ecaea889f10861a5c5598beb05660d64acd883716592006aea889f108611fc2e1857b07621a5c58a8397100241f4154959b165a0de6348837890030a5c2e78b33099e4b747db447f86de20e423f90e9100111fe41c836f0b861a5c42d85a5030e11fc34b887888ff2e3c578847f181921e61598c0d171d216e41c836f1a3215ec5c7483986de16ac68c88390af62e8241cc36f0b5634645b895d5113e210c2d58c3b0d2e0dbc68c857b0b862b043488a61057219fc1bc86bd099e2dea400cd191729170e40085c3168a2f7463a836f02e220e22e1c8010b8615ec63845c390021a9c400836f0b86234c42d45c386de1a5c40082cb0b8616940b884be90cf35bc886483990722e6242dcd1916c921562bd8b4c908316442bd8bc0907b15ec5f3483b8af6163462b483987160c8c9794801870220041c08f3d0d7616ac1b785910af6362c5e08a790d2e351c1658191097d20064008837a87e1cd2400c5910af62cb23fbc5910af6303a3ebc5910b1a301a3c1c78317fe13446194783899e304a39ac57b0b1a2cea38dc6f51ced1b562c9857b16951aee2c8857b18351a9e2bd8b3e8c7f1bf43a0863e8a0f44d499f85068c7f17ac35594d7207e0d1c67886e887ef1bec31f83f68d3f164c2bd8c9c8d1313bc7fb45c38b8631c22dfc5bf0b7216d461945bf987216fc638467187362a9232ecad914f918f677381911bbd18ee1cd953f20ca44ea30fc20d07260b2419187e08b872a3459f9455171d124e24995048b670e6c86b451d872e2e3a258c6ad054511ee1918ba4883336fc0c88ecc87331a8c125c17108c216e4125437da6aa1af404c845b2b550d8e6e981911db5096e12d9070862f1bfc18b43318d56106431d8620842f085c31e8622863f095c1c68b42862f171439742c1859a484c888831e851f0e6c147424b86be2104aff84be83db1fcc6b0409d86be532201ec629222500e604e80b300721734357803d0582264201ec5cd2bb227ac4bd803d13d254641db894b056654ac143403d8d5e546c125894a807302cc4e8809d007a0ed401c89eb136e07b44f489ed0cf6276c2d9846109de1ce41da88b32a8215fc4e2897b062e1bc4376896313ce0b3ca678e8119e205ac0be8573197a20f40fe885d0d1207ba18bc40f0e261d14449889110ba20a4a5a831720dd07b64db89db13da27ac2bf89c512f655040f686ed13ce44ac01b41ed8e2e16cc33d857f138a118427787390b06269489589e70bc61d140f688911116252c43e8837058e15cc0b5924883db0e4c159867b217a1d1201ec0b3132226dc4e8809d03da27a4198803900790cc61db8330807b02cc4f581ed132202cc4f689d1007a27143779520807b0274a9580b313da19ec4db89d113d2103c38985e50e7e00f44ed84ef006e34d44b1897b0716554425886ed09e6279c216933d1f310cc64a586a712f507b605989b713d61a644c8873b13a2027401e86a903da0edc4bd894b0e2e0b3412b824b0662276c277846106c627143f189e70bc619e436a4363936e11844f582b304ae1a6439d870326f6269475b867d0e5618a431c86bb28be279a198c76f0139092e0e589ec83db027487b876f0166)) (q (ReplayFast.packedGroup 6 0x2b43988cf7221201c407280eb241e07647e48009084e0be42a09381016605e43c18cc91aee34345e28d52815b01a4043800507d219ac37186dd0cb6076405684891b1a4eac2a180b30bd617b4a1293ab02f21f5a034c0870422080c0ec8009037601a408e8701006a1402380c6e31fb501a633681d9037e06d433580ad012e021c0af806903bd14060ec80b3000a0fa4056866b0cb612245734211810e196c36b910900c2039407590e103b2334c00482f9023a4122056c2110406021c36e8d8d2c5a37f40564211810e1b7432d8d8d196e23bc1ec40878cc61b8c33686e50e9e021c108820303b2066c00481af036606c46b6830b19f2150c3b682a7052a588c0668fc9030d08463a78211000a0fa433586e30cb617ac2f6910900e20394079920f1f92109c2a081d915ce02ca043c6e50bd217bc043820303b2140400440878dc61d3c04386630bd617b4884807100c203940798fc9084e365c2a081d9030e1c043b6474fa1c2021c37186e50dba1b5c0ec81bb0e9d021e37285e90bde1b5caa1872f0406076404385019ada080418544e78a02046a033c06700c2139a41bc1cf04011d3e0ec803b037e336a0e2c1c5030110661f78b23083111fe23f8bbe8b87284c2ee85c284d74b1474d821a82473784787826b1ebd009601281228e6b4bdca3546bba4c2133235cc50927f11a4e00481d88c9b03cc818451ba6f6146a30fcfab0bba3ea22fecfb31f7d12b625692ec8b873b946ee81891cf116365c08d930322390228dc703210e470a28cc01900d5122e07892d287ff108c2a24357a20615ec2c98a2e8013338c004432b99be0d5a0fcc1f902fa00aa0bdc17b06564f22004c3ff010e122c00444a98df21d3c690872e89171be43978d210e99118e73581951ba1065e2318199032e366a201c4030326065c72444639bb2065473a44039dc2063473a43ff810e00248b283d887c7023c28c43ad829a0eb21a5c34b1ee50ee67598e251f163cb41e08f5887072bbc7af8f1b050a38521a5cf6d1c2a3d9c7908ed2868f39eca4b8d8506010cb62a2808f0a25087630e821c861b1aec6ff430197622b8495842dd917647f2133c05111d9092e97d848b19960d5a090c47704cd040e278854481cf3dfc41b8f44810f187c04380e70ee2441439e865b0c99039e043815f0242040c004939709e2187c23187710df215846d040878c3e021c0da81bf03821dc40e780e72002441432c86610d220b1415192690601039e30f80870b3e00242e481b5037e07041ac8ce301ce23b414c8e650496163439a857b06462e1214ccb63040f16342c08c9107222f7a073cce3039e002447682c501ce216c7bc82b317d636ec41d8de881cf519412e829d0962402a043c00911da187c04387710076073c9d68ce3220a2f6432f8691058a081c433840324d2039c43d82990b86433423581bd03f20c0214cc51b29c6123c1f387850d720cb4191830d0706298a073c61f010e1dc488283470d2249a400488ed17b24eb42018867039e081c16286610cb2338c0d981b10546170c073848f25ee293410d828f0531039e30f8087220a1dc40d885c3039e0b1432c866103660a8c004865b0e7a1be441083470d2249a44768bd9275a100c433820719c6220c0be93770e46343c11182991616216c59182dd01cd0d1e3489269039e0b140d781b703724004452830083df176c35340f58a8e013467240878012187c1ac8d210ee2338c37c87310c5203d41a385470a86101421186e7010e0e0400488ed10b6187c3b886f919c6073c01d8cdf28ca0b141ab8f7907121a6c15983cf1b761ffc3fd88431fc2425ca74928128ce2992043c0091a42187c3b886f90e8e338c39880f5068e150c37186e70a8e107421188ed10b64eb401d846303de4d04043869309521acc1ff82bf1ef20acc1dc41ef83660024476885b19c6348430f87710df21cc43a393ad039e00ec1a5817d208a0b146748e7304423de40f7869b056636b446883b9a93e18b45738b73184a381459740f5801223b442d8ce31a42187c3b886f90e6218a43a393ad039e00ec231835925da03d41dc85470a8617ac2fe8ca50c3a1b9c45e838119be51946ce83571ef2520c1c482b32c0903d69d681cf0076002409e813b035e06e49f08d9707020984a358ae701ea37fc2dc83e3168d234607980e2868f4eb40e7803b08c604ec0d781b71a024f846898fc9068e4e1245ec54309f21b9c04a956719ca0d2c10381ee91771b642a148af89324a22441c1b3035e05ec0be93770a8e341c1dc43478702293c1a3916119d121ee43d8191031a364243dcda5032a38fa43ccbbf07221ae243bc13b0669216e6158c1c875b0c4c1d640d184460884010806f01a12156771818f1bb50a6635c8e9317662de4590829914d5021e04392f719ca04f40c243b9a2c633041dc45fd8a8e186ca75451b8a3617f430383e706e6297452a85a514a5146e15f82dd2a8e2c3c1c1c36f0706146c18685a506462982180cce3091e0c0236ac3970e2244745f0424b8daa2da45d68ba916fa2e6c34b824a8dab0c8c36a430187760c0235ecf811d563d2c35e8e1c9073023c2a248379c363aa41e08f229003133c53647859dba39bc0c48dd4861b0c341358e4c8dab2d4c59a8b47164a502c1254127a6f246249359129024d0a3e1c8828e847f08fc8314301857e) (ReplayFast.packedGroup 6 0x16144f5940b066e0e44af6889f210e2f6404389d3125d1616a0589ed0fda24ba284c71112f5119e33f82b90f9a210c233447f8b9632447678caf08fe31842c089ee88ff324423f873d057a23b44f782f30b0a50fc61244c98012271223fc00913dd11161cc89ec8833195422f8461067630b460195cd18850f8e15c8a7b124a15ec53c43df86ba529a1d7c69707220d8e12a877285ff30443fb89a085fb37ec7f194a680170e7400583ae857b1bf427885ec857725244a7819912a6252c2d2893f072257b444d87ef127a450448e42a589e2158447685ed0a8a09b61798050833309b40cc894b12921bdc4a0937b128909b60ec81990b964d444a54199a6d625220c9c4c909a2133c600409b879e1ff43fd87ef1fc21b3a042c009038206d490d81cf10ce106404280390b9249a4162819303322efc43c8e951ba63b6c04d81711829066690d8f9b1e961e1417e82fb04da42b20c9d21b08fe21541b990ac810b106400481c1036a486c43381cf037606fc0cd82c5010a06640c982bd05fa21e424882ff1e720aec7058ecb1d2e053415242ff83220f1476a42fd9f020f147a54193838206fc00481b5243610640e782c50326066600481c1036a486c0e782c524d206fc37f836305c61d441f7857b1de62294520419385c61bfc3a888a5051d021600481c1036a486c0e782c524d2106443381bb037e02140cc828f10f222940c982fd1aaa0bfc3c242fd85c61cf417f83c31b5d064e17e82e307be1c9c39281930b9d0bf676e81911ba9066690d819905de0bf41f186890b9d0f8e17f82fd8e7a0b8c6a74199888a11fc50941938e7a13c434482fd0a8a0bbc83f83e2810b070400481b52436073c16292690832219c01d81bf0336124404287710e7a06641478193088a19b4177850905fd066600486ff114a1d420c9c193033236a2336cf971ba63b6c70d8f4515b22b7a042c0092436233c7cf8d59010a0a3c17d82ef161239cca5280c9083e19b401548cf85c60f7c452828f1bc2063c7744419801207040da81bf0b96173405981cf058a49a4433841888ff0d7c5df4419a4361bfc4678751114a106423f83ef16463bcc7a542bd839e49a46e98d9f1b12369c6e580fd078a02044118dbd0f62417407882bd0f36057c13d93c10176036c24884dd0f090a3e5b7828e943f27bc2bb89e4943b1c3c8a585b509de3faa431c69910c5274e3e688430cfe0ae412a8467946e07c423348f386ea476415c90bc851f0a3c479400d81b6125c0064947829e03e494588729203266c1c5898491eb1bbc3768c628dab04ac36a48f395920e2c56848eb872236da472d46716cd1a2e52094d08cfb19f434589348cbb2b6451d865c91bb0acc84f48d985d6406a1efc359245e0f7a469c92512b251544b846f792a2251c49f86f7127a55444a448d195f60acc64c48bf98960acc57248bd849e17ba44cc5e504ae2262002c00529fd1ae600286b8917700148a34075800a01d205cc005017111f6002847c910700145574265800a099241bc0051bdd20860028fc48faf00149a04783800a295a0adc00502b51d3e00288dc8e5b001460c471f800a409a389c005117d1a1600286848e030014ad14111800a044204ac0050129142600285088dd300145944089800a0222372c00510411b8e00293f885fb001417e46dd800a4fea36bc00527091a260028d388ceb001498b466d800a2872335c0052639198e002925e8cb70014991463b800a4c82285c0050a15185e002905a8c1b001482945ef800a19d22f6c0050dd10cae37f82cf065517ae1cd934283f34ddc0fc45e9a0de325a0b0c00502c246f438f4555800a1d04594919c8417082c30b452da1461e1a053c0a9290e01bc0534501872225ba247d03513a50bfe00282fe814f496405380a9053a008464f4489a106429c388897e88eb16d434444278d4a18ea0c1c393243d01de03b8182835711e40d54413aaf22aa205bc0d7016d101e2798ef687bf123c75240cd829a0332056c69b01590f261ae8d4684b71ab412d42958db20f7a10bc6ad042d08b601f8f18842310cc2aa42038e72426a0f1c14f1acd060e03281828357037c0d541c395aa101a0bcc0f1045903361158dc6815b0e34834408d8e262362043c92f06ba2642034c1b72441001603493d7000901a60348005015a080a034d10f000b01a400283e9011a196c0bc406980d24f5c0434069810e03349728cc30bd617b469095df00d2457c0e780e52712104c23a89a91356267465f40cd8792021e36b808701e6070c04380ad839e0a52043c6dd0dae02b43988d8d196e02b436b87312a8601a400283e9011a1b746c68086815b17a42f5852c810f11d44cf800509fa31b2034c06927ae02b403486e50bd217bc04387270d2620dc183408780d24d9c03485eb0bde17b434980870e524e0c0f193ad22be03948048413084e2402043c0ad00d21b942f485eb0dae021c39640ad815a00d4056821100d24d9c69086630cda12248af872703b201bc03080e52022066c00493890542104c08e8cd321c206bc0d980cd0eda061a244c0690dae12241e4872c815b01a469080ad22bd122603493671a4217ac2f695df0bde1ca49c181e312024022108d2e500d105e64778036815b18348084087860e091cafa4069810e00d40348087000a0fa433586e30bd2196c2f585ed0dae))) (q (q (ReplayFast.packedGroup 6 0xd49438e6080a7148c2ed8052826f01740d981251d3e148c0a7819b0092054c30581370f6a206c01a92f90ab5054e02494410b3e04944278f010466089c7be8f1b0096235c7b985db2b9600e2024c1b31ebe06c470a81251d3e148c2a5859f039e398407c88251ee603cc0a9807922e2012478d829d050a232a0a6c1251d3e05340cd882302663d7c29381c11ef511e60cd810b08233db430a8495037e3dea1e3c4af01d1054e730842f08aa113c2248f771ece570c7b6815307ae1274290841110261e8408c84e704db0b6c0044125801e38540ac81d903be04940d781bb1ef6066c07580f31b9217dc3dc8f72801f05640074125824a09b47a985851e863c4c74141259a7a241c76980ff02b2014437f91f5270204940ef8035033606dc36b8f7b01d63dcc70a8f6d0bf237242ec847908660f1a2c2cd3d27024eac02882ef0d11028605080b48a6311c423c85308ae3041c0d791f48ac70bec7804533a78a472470a8b1909224f92298d4631b9112062409462820304040d8925a85bb15b40c8807f0ef501b63d381591d3e044c03682dd0a6214943268f6c8a63251c0c6918b1da50b7674f854b1ef6175c291817305ba00e451442e181f24b5c17095bc89932c64457447f86e60db4466896a888b348439844198d621d9a1f0c5330a6234842b084bb0cbe11943a58594874313fc2ab413181fa0c6409842c383520c64161937c86df1a84106907686b719d489142e78d7621ca024c04922d1083ea09820f0ac6151a0a3c675028d0b0627887030e3d06663b786f90582245497a899105ce06643b291db13d619644bd89e905661d2c1ac828686930e3454a8d6085831dbc48a8e11007105ce473817317a20b0463094330f4e28944e2833d876a002468580b2863f0db4a29915105c90b9e2e5803885830b9c51282c109910bae156858306ea5312160c17317a20b3c37f82eb05ce28941608aeb0d4a239c01c844518be2e1c1bf871107561d74628889b213a0c7c673816b14ee1ba496284e9214a15cc2308c2c863f0bac1608aeb170e0eac35287110eba227c3ea8c5b03062a12175c17317a20b9c5128039138a00242228c5f059e0dfc62885b9185a2a141608aeb0d4a0ab41b982eb14160c1c885800085d70b0457582ad04a22e1ca1b81f1258a09cc85287c918b61f3c0c142e7938a317462885bd05822bac5f5837315090b0616089c5001228941738c61167a2e1c191836f18ba519cafb88a285cf0b042648a2502e62f441608b3d170e390c62f960b18b90b060b98bd1150a50cc721837f18c251f45c38c5d144a1c4499d89c482e705cc6308b8718ba519c44d87ef138a28146284173970e0b9c51283a1059a31741ad8b3d0dfe0f840b98c4f00d61c5c09782c10e5e0c8418e87dd0fde1b444e242c185ce2894b00876f18be0b9c5128b8702e6313c097871718ba01ac1f083a1059a0d6c59e86ff286e0cf416091c70fe61fc410486ed10861f7c62c831d083240cc1908c5b0e621a5417541738b0a05ca175c629212e2a120b9cb8705ce28941d082cd07c20c7c19e87f5107e0d2439f835b167a1bfc19b93d9206e05cc3978c2d0b3e0bac62885ed08c258321f0c35d15090d2662e85190b0a05ca18fc2e72c0228920b9cb8705ce28941d082cd18ba0d6c59e833727b240dc616859f18a205cc23f8461067a222c3fa883f0ae61b1cac9960f18bd0b9e5c38c5d0e7650dc1a48629150a09548a0835d05721fcc3ea884307c2317c3b792f52bae2bac20c8c2d0d360c7c62c82e72aa90f861f0850986c2317457584192bd631621a4ca850ae231641ad8b3d0a120b445c38c5d0dfe45041ae90ef112a1d4462f876f25ea35cc57594ab069115c65c38c5d06b62cf437f8a850efa07c4304907f0d1e1652284c35b167a1bfc28485710e5616163b794328ae318a401c950715d62e1c62e9437290621b43f78d5f1389142639f8c5d06b62cf437f806b0a321c7c29895071176314457585090ae21c8c8ed45718c52317434d835b167a1bfc0358c510e3e14c45c3873b286e316c44c84610e463fb4616450998ba541c575869b170e0d6c59e873b286e542c62d86c1041a142442888990ae23cd2284d50718ba18ac62c8a8506ba10621b2c4131d5d0d6e1ad82db06ca31844e280091bc50d9662e835b06ca0b2c2848c5f25b6222c8068d6115d64bd48c28a250b3e11fc628436585b60d942648a2486cb31440b9943706b60e3c1d4924d18c243bc44a83650ede317a284c76f05b60cdc237447fa01a05cc1c786d31fcd11163a183d883db0d8412b8d430d8a1b2452481ec88332bac5c387e306910f86a8380388673172423f859f0b0a0f8419c8c41073227aa19cc391281619b44f3940b072219b4af6889b0fde227c2f184450e860ce436486f308310ce633c85e328161e144db83912bda227c39d84610cae0e44af6889b213a271427685730a120ce23c2c7430e7a178c1c895ed11361fbc44f940b09f60af416384198832564449747738cf2127cacc84050c52473c8094445872257b444d87770ee611141b0960e888b111462147738d8e1b24376959524691d46376960e87c311fc64683910b3e0f8237bc4e90bd916162c28c8d07220f86af688a31ff60f844ed46cf86c23c7a1f0c3e119191616a0583910b0a19b63ad889b0fde35441cc8a7e8b0b) (ReplayFast.packedGroup 6 0x4c415d876f13de25ec38883ab215e22743ef81370b92572c374812b1792258a09bc9b713d61dbc4f78131057625ec857889f10860294a1f90d1134904c6036876f13de029409889e90bca1a7438689eb026e26dc0a6947d0762467c4b189db1e0e0b1c23095e9113e227440f8843185e05cca1f8eb717b21dcc4f3414d93d61dbc4f7813113d21c344c88391029a421209bc9eb00da00e43b789ef014a22cc4bd8137132258440a6c8a31ff600cc4974137819617241d884a326ee07e420e900e826327ac03688b30072031c3b78f0713de26dc35186ad026226941fd889f17c225ea098cf3d014b02943b789ee814b02941bf84e2817751544f540a5932224bc12a806d03360d644f5819913de1a5c836897a80db02944ed80490ede27ac4f780bb06b20ea44c88e2b00d902ee79e80490b4e27bc4ed80bb02de441c03640bb80920e744d2857d02e6117caf6889b213a1be405d857313a213a447685610a262f64092d221107102964ed873d009205ac0c090990df21dbc4f589ef0b4e0e74af6889b213a029405d89d10dca3cf44d2845f0afa15cc0b984e90ac2144c3748bd91ffe0ff205dc47508be02be79e89a4814b06041bf806d92c63f3c49740559dc21d8c76d40538ac201aa025d0e70e8901265018a310572012450d88f114290126518804b146a24541b9867f0572285438884e128aa0e5c0248321141e38dc1bf86e90c522d5c38994ea8097012c51980531c862822029ca3104f60afc0258a3305721dbc009404b94562452024c357122900ce1c883de802f00e448a401380060762008c61b096a4c0a003c2f30bd9000e0cd81251d3e01247bd81b5037e07047698e151ebe03f40018f1b053a0a1418c80070f321ebc3e18823276e02947a18e611e020bec00482ba800f066c0928e9f00923dec0df81b51da607047af801100063c6c0038f771c2a0a1404093c10176035458c849124563dca003c3191c2a0a1428f814f0a4a04c47b687b30f621f1c3cd93c100aa2c641098f730c221442001c0110a3e049474f80491ef606d476980fd03823d7c0df8e150082073c0cd804b00263c74003802903c2098412d81eb03ca0a8c7398f01085a00c47b685251eee059c977800300f23dcc7648878800f004c13d804b0022147c0928e9f00923dec0da8ed301fa07047af81bf1c2a073c0cd8d3d000e005c7bb8167284e4f448af84fb0dfa37245ae87990f461ebc4118f4320c60cd405e82db197a13342f685491cc1005e00881251d3e14947b6851f039e00e42a7854d029e01247bd81c1037e004c13d8e15036a3b4c020819b043e50bc2588f7d04be1934a0e8f731b922c640168b5d0f321e8c9f3942325723d0c1198e6102ca158ca024007802609ec00881251d3e01247bd81b51da606fc70a81c10082073c0cd842f000e3ddc2928f6d089211342238f731efa3d9c58c803327821e649f394231e8608cc11f8f0122e60a8a003c0491ef607040df81cf036a3b4c70a8f5f08aa11442258f731ece3db41eb9421000d004e0e7821b00923dec0da81c104c2005a001c08108aa11447b98f6700060f5c009401780923dec0e08f5f039e088487b828e802301247bd81b51da606fc70a8081024a3a7c07e81c11ebe066c0088f7710961ec43cd80171ee62c64001937d278202d47b68f1b04f6124423480491ef606d4769819b024a3a7c07e80111eee212c3d8879b037e385400b8f73163207047af808126fa3c6c9e0827b1efa494c9628f00802f01247bd819b036a3b4c00881531eed00460928e9f00923dec0da81c11ebe06fc70a81cf0336059c09b801701e6004200bc19b00923dec0da81bf026e059c76981c1024a3a7c0e78f73002e013400d853727a240446e480531ece11dc17f87c526f653cc58982e31ea5014e29b85331aca1e645288e60802f01247bd81bf1ee62c640928e9f036a3b4c07e81c11ebe38540cd8d3d1eda0d2c208843300da22e43d88e611046005c7a14049824a3a7c0e780491eee059c0298ed3015e385402380e51a3a006c03c8f731eda11442938f671022200c4228478815f01247bb8167024a3a7c0e780af0a3e149c7b6801b01e64b9c01c40af8156014c0248f77033602bc09bc45508a2112c1a540af824a3a7c0298ed300923ddc0e7813727a24f5c6e48f73093202ba09bc053024a3a7c76980fd033601340308f6d093a01b43d8814d22123d0a036c79b102a5004001830f1b923dcc9688f6680a701247bb8167024a3a7c0e781b11c2a014c7b9849900da3984a2092c309f614c42ec8f67007210e428f855f03564f746e48f6d009a4f82036c1b11c2a014c7b98499163206cc7af80491eee059c0928e9f039e066c0a580f911fa3db4026844b00364f446e494010f321e8c3d781331046147c7a1901100b613ec443405383663d7c0d88e1500923ddc0b381251d3e073c0798455002345c403c8f1b053a0a140084049824a3a7c0cd852300a63b4c0d881b31c2a01240af81651cc221cc41287ad0f623dcc3c6879b026e3724036848118c904de7308f5f1d3e073c0cd807d01ae50045ae82c3092209ec78d8eff08e2027c135800880934eb401d80531da6049474f8523029e01040e78049026e077c9f09441006a03546e484fb1ee600b40f74053824a3a7c291819b00a63dcc0a9c1251d3e03f442587ad0f42)) (q (ReplayFast.packedGroup 6 0x58c235846d0cb60d6c31d821500560b5416c429789765164337870084d748ec22c90a504821aaca6b829700f21c8c39484f104d6136c68e94030952165214bc5351f6909ae36c83e084cb0afc587801284c70ab449a41c393ee0aec49a867d0879053615982ba8183219c980406786e60aea026d5db008f019c0a68265204609940e19507029a019c9a9804d008e17c42bf8e3517a50136629858b1919011e132814d1816070ca83814d01821abc2e68bbd08ca09949a981c322de50341c49507029a019c39f804d008e09ac47a8bf318c632c4166825709da098a135cbbd009a119437d868f07ee0afc2f7824f2b5209ac4ca8c672ade2a9a135d32706ea0ab413582870b8a11ec593426b841a1c541ba82ad06de3c54314844484cb05340338c051955098e3508715041a4fd490e84050fa654ea0e1c14d00ce4d4c3b583b704c61f8c0e18bf9177232146358cb509d6178c37990151555070e0a6806726a6070c0a6876b076e098c3f180671c6a099457a8b95289a3202132c14d0ed60edc13187e300ce3fbc27588f50c8d098e3b583b7029a019c9a98263161a2fe448289031772321465d8c6b190648fc275820d0d421794166873b20ce0c6c14387f30fe20c9c19482b110ba21f444b86190de6102c31b42638ed60edc0a6806726a6070c13282630b1631ea132c3611712319c5768287055a2a1a131c6ef09d6191c7f741c397a6162c5f6414d8b9a1abca7d8067029a32ac033814d17722c349a98bf913fa357c80687fb06be23541e7857b11a105369a98067029a2f8c9a98067029a15e45f6414d80ce4d4c357873f03863c14131944d04ca11942bc814d192509962c78e5c84c7019c5d08067047f15e478241c380ce253c2c98b02829b1a3c1fc81f504ca1232033c5cd0d5e0534033867b06c2070c113951b0eda0e2411f8ac315fe2bdc16686ed238e05c44a5423f8b9a1abca8d814d00ce4cbc113c2b3044d070e033814d03860acc15c823f2a361f8c131858b147d098e39d850915862c0436786ef059a224490e84ed15ed08fe0e182a90b9a1c1c11f83b7019639a48bc90a12a9108fe0e182b90566019c52182b3265d08ce54e90e5065d089e1b0867b0e761a6c12b838d044d070e033814d06c219ec39d85cd0d5e1db41c481c30d36095c113c2270e8a1b1436483491ac202ac3f988430cae541422d908e844f095c34d873b1126222c3ea8843201a4b34a8286510156131ca5041c3829a019c1b085cd0d5e1db41c494fd079e0d8433d87ff0ffa210c3f787770e8a1b2419d81c30182193c2834067829a1abc033806b04661dac1c486fb044e1a6c12b82b3047e098c166826b13f2275ca408ca50e2e082419087e084d70acc0ee94f517ad098e0a6876b044e08fc4c142278ed60edc0a69181044d09366af913d052d08ce2e686af0eda0e24a7e8067029a00e41198d95047f0d7c1c482b3079e1ff43f78d5f013a2e8a119c951130627cc12b82b30cf2289c4fc84c50fe6450449b4067a81a06e403342158dfe33f42f640678b9a0d9a026d373214a108c198821522e204ec7da4047808e013472394b300cd089e56388f1148d084e211922282a744d489586292afe26520a6c14d0ed60edc1c493530d5e054c1098995044e164c5b682330ffe0b8c14b4233a42e29d2113d353044d084e0a6815300121dac1db93530426089e2c98ace8427164c159861116da083417181ef870a0afc3608f1483bb1c54159889706de41d4325829a82a74d4c0a98998833350e440b8aba82a705349a98408829b4d4c75d935317dd04de34c845d09961282098c695099e528c85841258d2e19fc15c82550eae0d741e4886b06f904362788542815f01b41ec40a5a4421e0c2a140658112032200ec7030ac247f4032801d0e7a0af4179838080cb15843818bd9287e13c48e2812523f9018e1568012803b1c0c00e82c100c60d0c711876f0039018e80087630e99018639e82bc803b1cf415e8e2b0e061cf400e943f17b223b4910878309e20cb200ec01d04c61754236802305ae38ac27887030e7a01847ff84b50a6e17bc3a3851a803b0b5416b85d5003a2e34471802a803b0b5416b8e2b0baa13c4052801d005611ac20e88ed244214342a240618e061cf4152401d8e06019403080630aaa0072052c2d505ae1c0c346946907e60774015406d814a005c4e88039015e26441c7806d12c625ec92287dd0fde05bc926406d815e01b4043892f014a005c4c8838f007227444bd812f059a1c5c8a087f121de1f7c41488a3063a0c841b2810d13de519c4f5410d8dfe1cf481b872f0b3e152c28c852b025a1bda057c06d125e02bc4f78e430a5a0ab405dc2bf002502be05289db00721d4c2e9892f00da029401c89d1002e16dc4bd812f0176258c1bf84131d85029605287a7009102960cd819900da02940b9937b09e21c0c4f7873d0ac20af48b288b7058e0c840b093c9015e17244db84530d46151436a897a815f459445b824d0e7a0af42b0937b09e2150c461887711b2023a052c9db021a01b605280af13b601b4095c57d02e501b6052943f134a01b44db845d0ede27bc0958131057626441d389db217e227c3418bd913cd01b639e870300da00e43b789ef02560af41638131057613c42e4813713d221644bd413785b2429491d82d1238104ae036803909e2) (q (ReplayFast.packedGroup 6 0xc03a8e2b001101d603a943f00fa0ed4048ca1f135d01f603a943f06a61984301806d0ede3cc44f2407586fe002403a89e113fe1ce41da804d137a11844c0876f1c864dec87b81c3135501d61bf800900ea0ed41d88343161e25b449c89850f0e0b24191831f04a227d423d89fb0d1a1cf415e901880eb098403e807528ca390c15c84a304ba0dfc004870312da024437a89f50d1a3ac41fc83f3014e00ac0628bb70cce30d443082a681230dfc004896d058e128c12e8703018627ec42489f50d1a3ac41fc83f310c2029c01580c501222eda061c37f001226144b683230946097433f83590e061cf410b86ad186a27d48a181f705ca18a48a987db22ba193c42187472102117412682f480eb01f41bf80090f0e053415f82610e06030c03a81151b06014c0b1411584a225b44c282c906460e4c23d831f1e7627ec4fa82451aad030e1288009009a25b44c282c9064611ec18f89fb13ea18e481a868d1ae101d6061837f00121c0c39e806d022a146403a8516822b26143f289c080fb0dfc00488a11271000e0008e2b001204ac1ac811500fa0ec4001892d123e248409183970e22519c154889f113a41f440f87df124e22042dc846104120a7c14e80ab262a04dc0ed88d3098e092a001c11505720814a8b8002840b045415c8e2b001201f425183b10186519413086970e061cf43a3820504d208b41f48293106e144a134c359072e3ff4a33422d84ba25544be88490bf625fc41a86ad049a21bc1b0899d21010816004806d07620984251825d0d2e1d4c3818eb107f20fcc05388d30056566c5db916110d6199c7838fe1186a437c5f0897e80fb0454715800903361e1c1ac814d024619fc34b839b085a081445689550e22519c2708e37113e0c9c19487cd0faa210cae790bb2a0a01b403e844104590816128869706b251544bc806d0b4a48c444f87cd08ce1f044be41238d2e247c6068920822b38ac00489e1001224d44b483590e0626041cb82c9064609a44a783b10946030c1308123040a3b5c2b6884d0e3627c408a89ab0aee01b2102c727234242da091d37b1f1a029c12291a9024504ae715800929c604ac338800117b2253c985943f1fbe19dc15f820504fa2c745338baf055a3d1a13ec6a50e6e1c44857889f113a228c3ef8ffb06c62a5c52c8a7d12620c8c440845f0bc6195c13e83d086c742bc44f86a504a209a45a48b551662178c69942698e2209a2095d4e31c56002415d8e2b00121a5c000943f00da0acc469959b0aee21ac9af8978800333ec0008e430ede0f82000c36302563dc4000857b02e50d8e0b9883b139904ae000837f11de1a44095836288d31694268826a88bb097425183b10d5a446422dc1990bdd1136a3e8f70888f1194396434d801227820f0c34d03c104ae2bb812a8823172c208443d86e6529a1fecacd07fa0aea216c2b9017510460c0801c87fb15ec56543fb82b20c621f2d0e91936168464343e191ba02ea1efc4cf04d5090634b824086c705cc573899e807b1014a09803d10e109ce0b98dcd00032a0c62988a118ae1a5c0008bcf07220d741b1400b871e0f7a000c9c307ca2ba41f083d918a60acc0058a83057e09441b9867f0002282c0f882730f9a1ffc1b980130ede16cc62b43e193860f84005c3fb18ae0f94574800914462a0c005817287f705cc1fd876f1b990fee62983e5042a2ba21fbc68b01750f961fb8c571c8631541fd8b3b07ca288c5c2960b18a50fee1fb8c572a060f621f2c3f718ae0f941ec43f793860fdc511800928fa0dfc1ec43f7970a270c629871126762a0a1f0c37f07c10f96a81800913850f8662a8dc302e50576211815c824b246448483a912360494485890d28aa245a1ebd2ab2ab5049648989090d22245c1d4891b2086243c092847312210f260b088b687570b3419d43a9914224620b0c4f10dfa45940b088ec874f0aec10ac2b3017500ee01d8214867b00ec19e41f9807607e2195c03b06550c5e01d831686fb00ec46b436f80761cd2125c03b0495034e01d80d2818700ec0614367807651aa1b2c03b0c810d8601d88a6818f00ec063434b807626b219ac03b0c1d0cb601d8d0a863b00ec682431b807633fa18cc03b27c10b5601d923c858700ec67a41578076055a158c03b19dd093601d8cec844700ec6734221807633820f0c03b19bd077601d83e4839700ec66841ad807621a20ccc03b1989034601d8cbc805700ec0154079807601e201fc4f107b100c6a7e81cb0ede093415f8009076a011c16d8031007e06b4572403f808e0e4c5c1858716f500c651e803f15ca2e0c0188c46807f164c5718a3d0b2630fc5be8031833208340ee8f170c6618c406892c50446482c1108e0d1df200840f08f3b00de00fc01881fb0652028c3de8dbf01ae1dfa126c76f008e0b0c3b780470562072c12682d485b30e341c58abe85ab2b9445f8bf5170509363b780470562072c0d68593187e20745be41cb8ede011c87d83b5076e0b8c35482c305aa072c2c9824d15c9072e62181cb15c50b0e1618bc685ab2afc0e58b828587164c5e542b186ee0d7c5e5429b86be0dcc536429781660122135c6971ca109063ab886b0955084e34c959c811f47f428a85410e0e023a0b1c76f2459057635594d724761164852824104d656140ae80790e3a1c8c1098561052e136c68e8ff9264a) (ReplayFast.packedGroup 6 0x20a47fd9081116203141e990fd0b6a25e2062c0c504720f4a062c44107a60cbc3f387e90fd61ef486988c52be609c412981fa81330dd415c8098815700cc1ba803d057225dc04cc397022a0f3a019c03d006602644358fe1026d026601e87a7024a00e401e803313ae0814314867f057204ac0b182130576424c4bb87d513660e6c21388530412123a019c0ab018e02640198998813300f43d380170cfe0ae438785ab04d61344aea889f0f9a05ec26780c5098e060c348873d08ca19fc1ac828b013209dcae7824f057607e635985ee830700f43d380170cfe0ae438785ab04d6134479e817b8066261a063c03d0f4e005caea889f0faa1f3433f82b90e1e16ac13584d1099e081431486970ea60cdc3a080c705760afc216839b04a242ec3b892ab0df209dc13a835906da07c483f8f3d12b2269c20b8307204a12142f983330d723702063c7a7024a09143d3803d002e19fc15c870f0b5609ac267899d137e1a44821895b28aa25ca062c0331311010e01e8042815700f43fd8fe10087519c126403d8ea60ae41028629007a04941ce80ab0c56429c4518ffb018a031c39e86f9294e0f441ac836d06421cc42b0868500862f644b240c793e61becb12832107a1031601e8125073a02ac85388a31ff60814314867f05721d4c3a1837521520f2c37583212c4902ae01e812502f6081431480ab247603141118375018e27a208ac6970ffa1fec3bb8fe12bde4762063c39d05f903161028629015648ec01e8125073a0ae434b806d1bf6227c45188431ff6566ca5389a906b250fc4e3857513bd02ae062817b01562622062c03d024a0e7479740ab82f626ec1028629007a049415c86970e8202ac15d91cf12e62f84a2a88a312b63fec37f82cf11761cc4190947e815709ec3a082050c5205ec01e86970ea60efc4b98be128aa226c4ad8777059e1a240ab832d13620d649428222807b05ec10286290cfe0ae434b819b045a227c45187cd0faa3fec063803d015648ec019898912e61d04a2a80c512b60aec167868904a20a244d88115136902ae102862902f600f4063822d11463fec44f87d50f9a066c33f82b90d2e00cc4ca874112fe51544b382cf0d12271c4ef80ab05760944144811585d6045411140ab807a08b44518ffb006626541d881f8807b00f411688a31ff6227c4218033040a18ac34b90810faa05ec31485c9136a26744c48973137244d4a2a81831362256c15d857f28fa0dfc4df403d845a228c7fd889f1086217401982050c561a5c84084c70faa05ec055945503060aec01e898912b61d04167947d0d120dfc4da89b10afe26fa01ec0cb219a539425e941b0cde1014aac82091182264c4ab803d082e1a22055c22d11463fec44f8843006608143158611018e1a5c84084c70faa05ec31482b912e6090415d8251051202aca0d822d113e1f3438682050c56066c0bd86290cfe0ae44be897b258225e423483d68483032c4b7897d2836215c46040c78d2e08b444f88432102131c0bd867f05720e5c1cd82bb12e6032c2e480c729ca25fc4bc897b12e21c34234422d82f6519c12082bb045a0e444b9896f048b230483e823d058908b685386970eb6090415d946702f6147c116897a84831a5c102862902f60e6ca338489247625ca111c9bf247627e20bdc17b0576088c216875300da1dc2111c67f057216bc1099089246105ee0bd812523be227c421889b11463fec1208741057219fc109909d0b820814314869712f61c44a2a806d048a0c84270835906ea11fc37f82cf0d12088c4e585bb13c509163a982452c4a1bfc23f42458ea6589437586ff128625aa120c241006625ba0bdc67f02f609044b7835d04aa4d542308978848319fc15c869717c2227c44d88430fde084c8a0899082f70ec41028629018a07e4386867f05721d4c1208245070e467c36d96250762090415c867f040a18a406281f90e1a09141c3825d29e611fc2518321234213840bd8979130615fc226424589221d4c0368f0707bd09063a082050c521bfc167945b0d120cb41ac8445064213844bc89750afe260a0fcc2050c5225fca2a89670dfe516c1ac85e7088903161d884a304ba473c3848421043207e4015817d018a0caca3284b10db63f648d38444840b19fc15c84b3048221bc436886b106a42743bb8fe128ce0814122896f12f257a42dc84610d9a1b0c386857323b225fc0b589830d5a38ac61a8955247225f2122c2050cfe0ae4259886b1fc2519c437907504821a5c122839d024a092c126c9772ad225e2125c973018e25bc4bf88c10e1a52fa122c2050cfe0ae4259886b1fc2519c43687771c6e57b485386c30e1e476410b822d8b6204dc0928973018e25fa10bc06d13d9081633f82b90966085c4358fe105760e6caa5864904121f3c34b8251051248c439b86cb2b4e126ca3382050911085e4358fe10576552c3878136840b42944b941f793a208140fb89d6840b08144ec898d0ede1be44ea806b0e5e0c841d390f1024a25dca80892a840b070c4ea41f78af2273a0edcd7b03f1030e10980c310d5070e4c68137113625dc3f791411255058e44f8137a8ce25da095c92b0ea6363c0ec89772172228c7fd803328aa26344af837f28f9048e11b9242821b13c40868051011d04562ba806c81871ce42308862814f1dc4132407d89ea0b5c2f640758002))))) (q (q (q (ReplayFast.packedGroup 6 0x4f486e405f801a115468080f30ae23b8404f853b02b2013c7d7813f037215b466e8f9f1f4a3e1c058834b22ea18947d88f290622184c5cf400d8ae23b8404f853b1f4a147c0278faf1f5210cc24a805f033606dc710800d108e042a02fc04f1f5e027c29d8fa51f5212542198571008a14d428f8d5922460d6c9108027021239d40508789002603840768fa1061e20240178d590cb61c843c58f8702a2017a076c50b061102867d78fa51f5212547708f9f0ed20d440d3924b0142501c25e40a190ca28841d18a18813f05640a1921102d23b8404f8dd900fe03fc73a818b01ee013c7d7819b036e06e46bd8e2101ae005c0fb85a90b42028204fc0eb02b2077a027c1bb0a7206ec027816f1bb2037c0768fa8809f013c0b78dd8809f041c7c38fab02aa15c40bd8ee102b206ec04f8fa50a7e048c4068141004e03dc73a92af1f52054c04784771f42013c05793b082a700b47c38fab02aa13eca98804f278a02bca098e210efe11c49f6409f8ae23b8403f802d020e3e1c7d5815502f606ec022843502a607cc86987810f1e1e94402809f08e2056c27d92211cea54c413c94cb1e160b6c947840104763ec42f88f290c2618d20adc1071f0e3eac0aa8435005a01140a990d30f4a15c477081bb2572488473a41538ae23b8403f817b020e3e1c0ac81bb046a08e491080af1ea63ec40a382c31f51041e0dd8d590e9e1b6c0ad815302f6041c0e2817f069d05ee0dd92211cea3b840c5816f81d60c0a0adc1bb02b5054e0a98e21037604940ad8f9f034605b62b88ee082b7056c037901e82a7039418141479f4254c487940af9f0e08c40578f0a824710fc04c92af1f5103767d083ed00823ec47d08525029e10dc39980dd1ea610dc0168415061e1844309862f09223ca4921930f01ae388206ec437005a037409140b1878a004a057cf87045608e4794904d1f61013e022804f278a3e92056c44b284e14ec757851f02ce02b47d78d590632006c6ec80f301ca3ea47109523093250043cc87af10e61a1473a40ad889614dca13409d8bfe4cd204cc43508763e941ed8fa0811f1e4495c408788ae136c03c40739e6638cc75f8f7507823e4200ac68f0e0e0fe4762913508ca123486a80ef0146115c00a80210ad253b408f851480db090c0e5405589e2023a025c51f052d011e1ed93b5260a50bc30e81eb094a17ba01fc23d039500c600b80092a0e00c4581803f07fa0cf43748b0509e22bdc2bf8172807f005ca83803f26722c1201fd5071586172c3b795d90862290c5718b0104aa19fc8a087f30d022bda018c031007e2fb400b8ba91abe40343fd838d1fba2a7a018c03100961dbcaa04031802e0024023803116d20cf43748bab09e2060c5cd40318b96005c0048047009600c42489507007e015453886a90726005c90b889311422fbc2cc915528662fa40a98098807f005c004833d007e1ba202ac2b3132a08343b781ee80970acca8380ba808f228400b804700960274647404b86be0acc1c682570fe61f5405682091756207465386a929020aba023c04704ae1cec34d80170cf60dac02587f321de210c44a960f0d8a1b240e386570566124c1a4404b802e0dac19b80092a0e1cfc83388f90d1250cc37781e71a862e6a00bc21700da27ac33d8073132201f402582bb002e011c4db81ed13b5005e0398087024a02bc02582bb00e6264419f87f3125e1f54039899100960aec1d2801700fa085c4f580b1136e1abc2e382268097005c02586ff00e6264410b806d125e4a3402a888b2aae4554a1989e709e2158428983f9006d015603e80172a0e02bc39f804b00da085c80688310d12060c4ed401780e6005c0368384802f005c01c807d00e6264410b80af0302051c751838f00a9051e00b89d113b616dc0398039030202bc025897b08263a32057c07302dd01f64bd89eb13de1a5c0398991042e0da4497404b80e6264403e82bb12c60b2c10b86f100da54d44f5867b071a012a03ec07300da54d44b1899113d6085c2f0807d1e06222c806838f02da493203ec0492a0e005a039c92f0e8227ac03680c7134a01cc05786fd09e20af42b088ed00fa471437482c7022646841fc89632a4a1cc414889e6825f13c40bd407380da00e403986df24224e042ae83d880e727ac03989b70d32085c036814728661bbc0fd89ef13d601ac4bd801713a204bc497806d042e550415c8395129a08149a48629070e0c84a7586e8828f00e44f580c7134a07ec0a389ee80e724bc4f5806d006e0f64111803313dd014637e874109e20af42b088ed238a01f4374855500a246841fc83f500e60ffc32194dc84474d4c0a384f111da171c37480512b95051e4bd83a9072a24bc4f582b900da550402986fd0e82085c4e88147025e08141c3933d13ce1bb447942059d52430474b41fb925e00cc4f541838afe50ca0bdc6e904cd058e1fc88e0818f031c2388036826f00cc4944103a38a417c081412b927216bc08ac699127200f444f881f1086127cacc84050c521884214410d857e0b1411e93a6818f1d0c10b88a10aee031649680ab8066279204cc73f0dfa014c15e88c3238a23b4086845305de1cc2021c5a1136900f6a338921006700cc44d8042806700cc04c803d049a00cc3bb91d90d8e0dd43e58d2d22aa4b6c10280ab0e1e026433f82b90d2e227c44e88a31086) (ReplayFast.packedGroup 6 0x115ca9880dc80bb017422483c680bb00fc014861e809700a40068eaf004e39d40a58fa12a6211dc047403f80523eac0068eaf002e00fc3e885251f4a012c0138e752596347c058404b807e00a400687d11c423abc02c803f0096005a02cc1a9008f23a47cf403f802e00a47d5800d1d5e009c73a80f9029600b401f8047044a01542ab882f0f42046c16d888880ab00a47d5802719a9011e00b802d00523eac0068eaf004e39d40a5802f097100fe00b802d00523eac0068eaf004e39d40a5802f008220cc7c380291f56003475780271cea052c0578fa12a62155c416882f0f561e8417b8325252500b60148fab001a3abc0138e7501f2052c02e843f0876110c21a80991f523e847d88fa506fa3e1c01681350f661fac01f914f065d00fe8a28196805b00347578d59062a011c7944029801a3abc0138e7501f2052c014805f1dc200fc0168119039a062a016d3d71f5201647d7800d1d5e017c77081a1007e012403480271cea1e7c3d287ab10e6149c2d485ab1f4a112c02a802d141a3fb4508403f801a3abc02c8faf00be3b840d0802927ae3ea40138e7501f2052c03480090232203c66c879f0f4a149c3ca87ab1f4a112c02a8f8710460c547cf8f29037a00fc2648e2080d3003475780591f5e017c77081a100524f5c7d480271cea0b6c26682e70f3e1e9428f85270f563e949db844b00aa3e1c69b831500d1017e02c8faf00524f5c7d480271cea0034757805f033606c40d98e211f3e036c47e8fa50896027c00482db099a1e7c3d287ab100e01b204fc0271cea003475793d71f52017c01480591f5e06c471080db11fa3e9422581b31f3e066c07c814b023233643d2831300db01547c3405fa80e01647d793d71f520034a9185d9009101668708ee100b200a49eb8fa9004e39d40b3806d00be4b940c5405f9dc2003475780271cea03e40a5811919b21e7c3ca87b7024a06fc0e08e211f3e020402f839f02ed01b60068eaf004e39d407c814b0082066c0ce819f1c423e7c9d78e011ac62ff46ec818b096e004c7c380df1f4a08d4684405f81b64f0202cc27b00b200a40068eaf004e39d407c814b00be38840ec819b036a3b849e087990f460464136811a80bf06fca034059a7ae3ea406a80db2a2206fc71040298f4e009c73a805908a200a202cc4fb27ae3ea40068eaf004e39d407c814b005e0104a13851f02661ecc3d887eb00aa3e1c01680cd1e5200fc00980e1046a434c2198fa5039e02b202ac00d1d5e009c73a814b005e01040d6872900263ec407084411df500b616d800d1d5e009c73a814b005e01047c3914f00da004c070823521a601642208fa11b5a3ec2014c5031f41009e04f8027001a3abc02a8ee12752035407880e501d6004c7108dd9033a00b402f8fab029e10fc0768491092e3e948e48fa100521eb43d8878d0f3615bc9e182ab278100a601380551dc24ea406a80f10026039471080eb1bb200b402f8fab087e03b42488071092e3e942128029001a3abc0ce806f01fa212c07b93c1265a09ec10d8f2881ef4ea40758dd9004e015477080d501e2004c0728e21005a017c7d5843f01da124424b8fa523923e8423b8071084a0f540068eaf033a1dd43cc879710161e341f594110a9a0a5a076c00d1d5e067407e93e50f321ebca1193d5046e08a47d280a19f6201a68288f2880bf015477093a901ca03ac3ba8dd91c4201c42638027001a3abca138d6509f63e84385931f0322124424b87931f4a0f549ff4055a1c2009c0af800d1f5e176402a805f0fa228a40eb80e52a45017e02a90911bb23ebca20800d1d5e14347d084390356040471040559f5e176401c802783b2017c0138055288241146ec84fb001a3abc7d5814f1f42147c0da81b11f5e388404f80d70bb61264090405f9dc2009c7d080551f5613f40138fa1001a3abc07e80551f5610ec0a7851f00be506202ac0550a1e1d340138069013f00d47d44069806e131c972848680ab356434240279ab2009c2868684804f00340138faf1f56147c75793a51bb2013c77095cb2881013e0d082dc804f009c0278dd91f56147c02a80690c3e027c0a28ee0813f0034757815f01fa01fc42587b10f3643740af81bf038238847cf80d716ba4df41418f291ea603c411e91712272113c7d293e31f5101a602481b51dc2064400b40559f560034757819b00d2027c02a8ee0813f00b40068eaf029e0104adf81451f52122c06f86a7002602bc11782fb1e1501a602f8ee1028a187a013c4fb1ab24c24013801f020a00ec9cb405f801a3abc0cd8055833a4b4c0728e20809f3eac6ac804f00be015427d812926121bfc30b405580aa147c0068eaf04924e5477080f7036a497202fc15f0c3e43742e484de80ab0034757819b262a38848488e0e809f10fc9688fa8801b013c7d7809f1f52003402a849900d2388202ac00d244200344838ee1013e3ea40278faf00be147c0cd81b71c42036c944879d0ff2042a006c00d009e017c05081af00a902c60c58ee08143028473a815903aa03ac0c5816c814300347d5809f1f52013c7d785db002d027e01a804f00be045c00680559cea3b847d58faf0806175c2b6811309fe4a1c13987a900aa209c238859c80bf499c0b48ee1001a3eac0278faf033606dc710808127023b8473a80fb08064a1c2b68d26801b056404f800d00be)) (q (ReplayFast.packedGroup 6 0x86c06894e1202218049bf910506b22b9c6c78d9900fa26aa07ecfc7083a1bfc2e4853d02761b5c0d7803b06320c6c260866922c103ee034846e81f3526470640f78d6241ea076d41d24d200849068088800f1bfc00340e983b200248f981b31c55006600c892881c3395400b40df9dce42d47ce40dd9e8a3b340c78dbe810f021c6fa828104fe063c70d40879d8e3c8c0c78db880a3014404390ca808716a402140d78d66016206ac97d174e15ec5ce40d38722248a066c397130103061c2800c816324041cb8500815f0aec2f58393130902b62bd81248157164c09240a18dfe1cc204fc191031a366a04aceeb0322379a041c01308c60f1473e405f848e0b5202bc0571872168461940578b52168c6384051a26a0fe434790cb091a115c8764019802e025400c8579126d006600c89390ede4dea00cc0950032169400b4019802e006449b803d8af2025200cc9350d2e1d4c39e8691287e0d64050893100321b0c36486f50eaa01fc44f889b2086210c3f78923002e0e4494d833b0576093c32a803d124e11940fc403d9b3a1adc26784290d5a045200cc095126a1a449bd943f0142006449885e3126a50fc34887030e7a025400b803d113a014482180991246070c277805e80a324d46ce8753012a01fc1c080571256014447682bd054a249c04f86172342537430d8461099e04aa02bc931012a13bc055401992620d6434b854b0032005c49595d509de2874391889d00ae020c03f80ab84062482041c9310bc6410c491805f80be248202bc92b2baa228c7fd889b0fde2274414889f10ba101438784ef1b3a24c434b88a911561b2437a807f2086248c1c884bf25360cec817808302ea0aec12c91cf124224cc2148b9300ae102c20684d5111d0286050912b1265028689a862907f24dec38180150e46249c8e2887f1255026615e82f311d901be11d806e812b278449680ab012a4dec4968099001a2c6c036409f8dfa04bc0814095925a278404a89b5018a1a64029876f002e278c04c82b9099e236c37886ed00fe27741fc81f503fa14543df811f06c9025649689e10cfe00544ee809d13ca1dbc4f180990dda0d04449889510863fec04a8016813b2784019892c81330d641ba943f13c502564bc892d0572084c69d89b5011f0134092408188460574a0f407f92d201fc4b68033123d01fe4b4808112d6005c03f80c712b24dec4b0857512b9020600b857912c101fe3b7896112d615e400b40798aea005a037c627288e188a034c06f00d200e40ec406980d21c14ac986ff0e7a3484395816102e616042cb8c1480df01a4382806e80d32284ac987050dfe1d2432c865f00d20dfc03c83bc80fb25c449289af2b02261a03cc01711d2219c0608f071caa3f4a036c2bf00ee004a034d51700d21c14009806d2a8e164432e406d8dfe1d24330865905464eb4072915f062d01a6034806d00f901de15d814d04c501b6382806d00df073c162801307de16441f1406d80d21c1417881cf058a1c1406280130aee0f8a034c6ff1c4501960d881d880bf1cec46f405d86ba0eba008c6d90021016604a806480af1c54105405580de01da018c0310071013e39e88f680971bf406940478dfe069201fc69106dd007e00f8110805b159c2b48078804f15c41a882d723e9004627886e2801b00446ac802d1c42036c06b8fa91bb2003423e93ad09590036008802d00ae00a47d5800d1d5e009c73a80f902963ebc3e8952310961ed440d85d7074100b698a801100523eac0068eaf1bb2037c7d4802d1f5e1f440ec81b1009e3b82016c1bf095e43140744011808e3e1c01f80291f5600442a6802d1f52176c7d7804b1c42003475780271cea03e4885801303b2066c0da81c110963b847cf87b101020a0caa64047804e00a40089531007e3eac2a6802d1f52176c7d7843f001a3abc73a80f9005e0c8405783ad008d00460068eaf004e39d407c814b00aa00a47d5800d1d5e01642928fa50a3e00fc0168fa90bb63ebc21f80271cea052c01780411ab21e94869805d1f0e0b84115823504723c2c7948f531f62079430e821d00220274820828d0bdd01760068eaf0082009c73a802f029600a47d5802d1f5210fc3d290d300b214947d2851f2216004c11b8229014101660148fab007e00b47d485db1f5e012c710800d1d5e009c73a80f900ba1e7c3d58059109501760068eaf004e39d40a580f900ab046408d82db0d2500b601f80291f56017c016864d1f4900b601680291f56003475780271cea052c02084350a4a015403680f300ba3e8426e84710ab2130a016c0291f56009c73a84ff001a00a47d58eaf00d23e942928491004e39d401680f302960104036805d1f421ccc187406d805e490a034c03f00523eac253805e805b012c01f80291f56009c73a800d1d5e153c21a8553005a3e9440784a72a45012e0148fab007e012c02fc5d71f5d0176227808e809700a47d5804b085e10fc1e38fa8809701747d2805f1f5206fc87080e51dc2026424893151bb201a4025803f00523eac0138e75001a3abc04780f9029600bc020818900fe4ec403683d50421026607280291f56003475780271cea554c950802300f637640c5814700d201b4047c225015e059403c406d81f2052c017804128461c62034c0e52185017e0148fab001a3abc01384af037e4a841e38dd9089e) (ReplayFast.packedGroup 6 0x3d5c79d802f04563af406d81e280bb00040ec81c121c200e402785c31142024408a401d81d60072027c0f32212219c34881cf275a340401a93d725da076400186ff0e7a013c2e4808124fe150ca0f87310c860c2c27b93b50c0a11f4071404f8002076401c804f013215ec5d08a6100ba2d9a04cc04f000207649d692ed009a023c43384650d221cf43888091022a02641af87590222226c52287ef0d6622f4872409980022f8c53788e51fc610f2048c00103b215ec01c404f800207649d692ed009a00e4048883d009e326c0678a9a812300040ec93ad25da013401c857b1749023e0ec80391fd22a441f280cf00ba2e642d08ba4811b15ec08a408980020fbc2bd859110820c3402e8a7880f3000439e954701ae018402c82b9195a2fb41cc8c4080d301a400140778e7a0044099407594e6000202cca9314e200c402c40638e7a220a030ca930572323202cc00102e20d7c54f8aa31b6a298a027c57b0001011639e85610d0901062bd868a803b1cf405480a30d220222001c6930003000400b892d0aea005c000892d0aee049a000c0410202000c00080fb1399000e45080450082040400189d900b2266c00e804e80b301040228337070250fc04840458082000c39e804513b2016404c943e80b30114027c0410121011600b800300b2005c27882c10dd204b420895c8808301140278041070250fc00b803305e101063a9804100c2011402780170ea604042bb80a5003b50fc278870311da208403a801c80c31d4c0018118809f011400b8003009e01660fb89cf06fe50fc2bb82fe809f00cc0968061008b005c0808273000216944c5945d022225d2021c03b09f20cd2005c8430c8a530a001c04300060e2428f95170016076402c806d0026011483e85cf00c5011602282b9009d018e036827b0336005c7b49543221237b4079956101ca3f4c71c8eb90271016600581d921e201b2005c1d90ede000c00580b0809f27fc1c88996808b034c49c400b8ede000c057876f2a2e000c1c4873d04ba128c02286ad2622002c063869108b50116a8b907d0ede010c00180170a3e002c0628ab5009e11842678045127204848408875093d01163298044809f042c4e04045a01200cc4994043802e147c6c780430b5a023a005c0cd13fd000e0058003008302744f2400b8ede002a001c0590ede005c00185770149000e00b85a1009e1c3c3ac88a31ff6018c2a68107287e0d641e7804f002e018c2a68107287e0d642778d5b0e1e16843ac8045003200cc2a7855111463fec44d87ef10560104001851f00ee0adc15a87810fd61a4400b873d079a01e42ee93ad25da400a03cc4650d66111c2f78997049e08ca031c04f0e1e016400b85a10eb2228c7fd84ef1ab620ac020877908e2000c28f8529080a01e400c8107006650fc0228359205e018c03b82b7056a177c21984d9092202342e790091f7a1c8c8e740639ffa1d62027c059002e1684001851f13fe24e415c8063009e15d44e6404f93fe1a4439e943f2a2e3d6c7ac85cf0e46058c7ae89f50c5627ec35590350c7e1884027904b0702129c20f92fb231a0a54044803a80c724e44ff82b908e2005c2d080030a3e545c39e8f5b03b2173c2ee84911eae4eb40da81bf037612b423e8ecd1c1a3a6498f8dbe80b3005c00580590a9a018c9bd81071399018e00580a50aee005a02cc003001601b428f80170b423f0c2e785d3019638a40cd813500c624e415c801300b2041487184d11f75016635984910e7a11c434892ab00b24362031c1350006002c036851f002e16847e185cf0ba6032c714819b0d66124439e86970066287405b8577080a37840318104826b000c005806d0a3e005c2d08fc30b9e174c0658e2903361acc24884ef0e7a27fc3878d5b105615dc29492ab135610146f0806388fa392a005c003083201b2001c01700c615dc0018575024d000e03180170aea002c00b80630aee00cc4d5869111de0d6438785ab0eb2076444d87ef026e04d41a28002826b19540198135132d04de005801700c6356c41f8577006626ac34888ef06b2076438785ab0eb2226c3f7936502d601d44cb8255026b43944c0412780322492022c8a9006622d2020c045008214ba052c1051355018e04e800b802e02944f2800b0ede281c4f0400b814a2794031800b057d018e3b1892d0016018c15d400b925a0ecc1db898f024a25e4166800b13c1029605288a1024e0eec00b816b03b215d403a4127914227fc68888a11272266c0678984814b02949b780fa814b005c2ba8577135e2734a1f80a513360d1403a81d8814b005c2bb89af0aea2734a1f8359127247bc80687fb294e27fa00ec73d014a007409341338e7a1be42f640e1832615ec070412f890647fa095c15f275651047ea41298bba17647ba4123955a2eec5fd4121938227ec20789d882370d7434c84cf05725814840411993aa042608489d8822f0b641fe839316c1045647590f48017221489e800a82230e8ca148ff1109901be0fa83f100dd042e1cb8972821300cc49540c7818e0412083c137139104164d780331249040e38491cf0432341a080c0170aea16244f089a32696031207dc76f01f503fe07f8fcb0a063a1207fc4ff01fd030617180c081ff13f473f4025840200940f4407da2fa12f437f866509820c6c2f6846d177a013401c941b03ba))) (q (q (ReplayFast.packedGroup 6 0x31e0008e8e818300046ca40bd80021afa05bc001162500de0008036816b00041b840b180020f62054c001230102960008770814700041c240a180022ed204fc001174502760008ab88137000459c4099800232aa04bc001126d02560008982812700044cc4091800226fa047c00113f902360008a2e811300045f24087800231ca040c001175501f60008ca680f7000465740798002280203bc001170501d60008bee80e70004582406f8002311a034c00115c901960008b1e80c700045a540618002296a02ec001184d01660008b76809f0004523404780022a62022c0011501010e0008aa0808300045c5403f80022a2201dc00117a900be000826e805700041714025800254a2011c001070d007e04f8e49032a36c200ecd0303223332008ca63000229a42c98920801f072465c40078e0e01ba001c0c10003000c0748000800722840ec80070372070401181cf00061bfc39e95cb0cd6003c0b380691a421c9c1828bd90049003e008800f000207640038023038206e4ae581bd009e4eb400e916329ca2b9c0b9858100c10076011800103b2001c0e081b90a8613dc00186ff0e7a572c33581b30a8e49fc00f8011001e06f40e782c504b61ab4015801d04be232404b8ae70cbe01e2008c3bb000d003e01181d9000e06f40dc81c1009e4eb4007926925ca0074a7286ad22c5003e13d80030dfe008c39e800103b2001c0e081b92b9619ac0de81b3009e066c0e782c5275a003c50b86071bca361c2b2879d103200440178fc728361acc86694e5083a010c02383dd1ec604a431684d6805f004400186ff00461cf400081d9000e07040dc95cb0cd6073c16281b3009e06f400793ad05360f9c690916304b603d2008c0030dfe008c39e800103b2001c0e081b92b9619ac02781cf058a06cc50b81bd001e2324064820f01c218b4601400781f600bc00880070046147c02781d90336073c16293ad00061bfc39e95cb025600ec032904525ee217c372802b00f6024c20d828f1eae03e474c8e0d1cb6361c0e880b4807700040e793ad005e0764011800700220b14ae5812b03a64c5414c9496805f0044011804f0002073c16281d90b3e43842e585c9005e00ec1af803f00823d5c766809b099e05c461e403f807600041af8011004607642e5802f0b3e00fc04d81228077004401181d90b96167c01d807517f60de45b5403b802200040e782c5004607642e5802f0b92167c02780411eae00ec40040418022000401181d90b960234017403b9eae10f426787fb16c2394c5e6402f804600040ec85cb0b3e0ce45388bf116d20dcc1bc401180460764008802f06722fb415c8a70805f000c0088023000207640df90e1009e073c16286ff0e7a011401d829d005e087c80580210c1a0af4a0e866b0b8500ee0208000805f008c0ec81bf000e073c16280030e7a0a7410c84b104be0884099803b05a61084081802f0a8901160088023000207642e5808c807f023400040118022000407281df02be457c88481d903624c54011804f2c3a21ec42d83c50572170c02c40118002076400381d325ee073c16280030dfe1cf437281850126106c0209546801f285c6f284990c0d001e00081cf275a056418c81df004607640d7804f058a000c37f88a1000e0044007803f026614d427b804503ca0c2c0348725021e121c57381731f7203fc02e94970d6a284a02ec207000101161108c9f043500fe007815903be008c0ec813d0376073c162800305a2086c8059063017a040c6839055005f1c8c034400f800e228400081cf275a056418c802303b2013c39e800f000603f40d781bb058a0a741478346802323b401140078046228400081cf275a056418c81d9009e1cf4007800301fa06bc0dd82c5008a04ac00880771186001c16882ef29ba50bc14e828f01be037404383008047073c9d68063004605640b48319270200fa011c05d005e22840e782c5051e008c03280730539008e031805d0046073c9d681d903a63f5498a815f007d01ce02e802f11420a3c0e782c500061bfc39e806525ee229483187d680c7017401780231142013c0e782c503b2558c147405d8046228402781cf058a4eb40ec8003037a017425e83bb0d6643348be801d0ce6096c150807d20a244248af80a080bb000c37f873d00ba19ac03988a100ba00040e793ad02be0c640c381d90366008c01c804f287e018c04a85dd1dde06446f5407391420764044803880bb073c9d681d9036600fc18c814901d64424a0e8021003a22840c381bd0372008c027819b058a418c02e8f6f1c5e036474e405d839e0b140ec819b004606e40de88a1030e06cc01f92e501d64424a0e8021003a418c03981d90bba00e201fc8a1030e008c6cb8000805f008c450800103b200e402781cf275a00bc0c3900301c2017401f8081208a3fd2040c1d307f639ea01fc04f0002073c9d681d90006057c095811d063200fc31e405d8002076498a80e503624ea473d402f8046228400081d90072013c0e782c52ac6023c0208f5a804722840ec8039009e173c01192e5005d008e01181cf275a057c18c81d91142173c01c804f005f0a2c0444023800207640dd81c11142173c0df90e10072013c0cd81cf058a4eb439e805d24d2507407591e1003a1a44011802101ae44243319063051e0ee40208ecd1d32396c78b8e0d1eaa) (ReplayFast.packedGroup 6 0xbc06286ff09de160c0828d8f063a00cc4fa80150c5622444fd898510521ab438b91d4806700cc0484029802e00641678029007b005c002803b814e01e201bc017003202c43a083c88033006400b402d80d60292010cf371f860a1471c4019800a0292008c09703b1003647680b08007003400180a50042009a001c0cd076200340528002801b03341db82bf000a01341c48011017602a43b18761001a0064012c00500a600ac0518f4d1e9e176c9d692ed1e950066002800d0032011c2ba803e80330064044857500750066054835d004a006408d8076804b046c034401984aa19fc14380dd023601ba006c0a900e6010c03a80250102095c143867f01ba01f2005c2b9007a455444986ed0016193c4a64007814a0032002c005009a0762002c007004e0ecc8638019000a174200cc6b1218e097408681bf00310016002802309e202c2013c2bb01822bdc2c38072800b009ca87945b000a003c05880532b7e4322013c2bf000a00b40cd80db006e3d140138b111d2e06a47054037800e00f4033804e800b00b40039491057e486c06d8005007a013c1b6809c800b0d4c334866103361d047658f45033e068c01380051bf100b601b800f0162014c20381db0199001e47f800f05661e9c003801181560364018400780920ed4026800f006200b4035851902ae003c00384cf016a011404d839304a20c8c1b6847b23fe01bc3ff86a9242d001e007869b000e01dc022809b21020c8c1b6812e800f003c003805b198213947ab8d2f0726027c0288010800f1a6c025873908c20154032801106da094433f81310aee02fc2ba80a100b20354020942d000d01561c98d291e760c8c030805184a20232025c09f1a2a018a016c031076a013401683931eb24eb497685dd1ead00b604a857b013d00a64668092804309ec10a4019876603da00ac03d0ea1003e007823f011d003e0148ba1191a00b444a8ffb001e2be44f095fb152d003e0288be30f4e28b400a8c8d005a224c42e804d18720064638802104e6097486386b100961ba4a66817d001e034410482190bd1012e3d3804a802b2e8464d8397193601445f187a7145a00646388ba1011e01545a486f1002a224444587df1fc241e444690af041216fc4608af880ab326c0288be30f4e28b45d0801918e21c5c54b80390bea0f94052801315f101465d08c8d005a222c8069141152d00665d08021011e09cc278801900a228b401e86e916921bc419180152bee2252028c019004209cc27886e9069900665f18019011e0dac4f04019991a00b4445900d13c22f8c047836b00322e8470388fb2a0e28b200ccbe3004209cc5d0808f193627841b594310b361bb44768c170032324a025c34d145900560108273011e45543a28c930d0e0052016c02104e6023c8aa858f1926005600a8c16804330240474015a26a006c00a81f5048e07fc010801907f2145422c941d25da121a003c6a9000d00a601e808e8033006c27d808f005249b400c837b00fd00a6047802901c62a5a014c01b011e00a45a4858700fd00a60fa81f10226023c3788ff311221f6417482c9230d006e0fa81fd226a091c1fc868f003635fc28a84f50332432c24680ef0059006e0fa81fd226a091c08e811f03320142009c3b129c206d47e14001a7ae076401487270002348467181570005000601c87290e4e38b48ac81ad0002006c17f805700520c840258013185216ac56e8b7480270f8c009404b802600f41e182df00b9006e0b380710e4e000c39087270e5200a400d92e5039e012c41085050e15006e0ed84f30dd2338a000c16700e2006c000805701ae1c9c394802922b206b416f81cf22124b9497e80e523463d94057401b8e4e38b46a581ad0052006a000c727005200047168d4b035a006e88492e525fa0394001907b01c1000602b900900520c840b380ad08ca023c01e800101960154359902100363f940bc400180021c3404c85791be22c0a04ccdf115f1023e04c80c7011d02b680487270e5210ac0c385cf1b022b6c59580d702ce4b945458071a022077a02bc7270dc219a40148769036a1ca40b393ad039e44242b5804b1d92005c05b8084805302b403887270e5200a469092e501ae442407980f127ee40440ec88e9007206cc89380571d122a2c7c482f080e301c40568bfd02ce1c9c3908729066240d4014923b035a15ac659805b01e623a400986ab0cca130405c846d01a2096c0614071815a2ff4393872100523484474910900e203cc9fb84bd0cca45fa056c0ad2211030e05d80df0d1502b667186ff06b2059c03881d9036600ac3a082cf0bda0d5415881e10ad5023633f80c280930124056808c815702ac024402381461ba401140e38b0e038a04bc009002d024e011800c812315fc093403d86ee0dd407140178006029401e809303b202540268091002e023c1c5811b012d024e00b84090125038e49680970afe160c09340e181760fdc15f801301bf15e4aa340878b4a16ac04340dd873e1eec1d540cd819a049206dd547015215e434540d98b2600f601e8036805f008c017800c80af061c035805681af4ea406b850d01e603ac243803681af40449d44025804a01d202bc057191a0bb463d40bb815202ea01ec017007a02c2069c72f06fa1caa067c4cf022d029e01980968003000405340cd80020d5a064c0010d3d)) (q (ReplayFast.packedGroup 4 0x32403d4005800a0042009c59301660762003c0030116001c0088005014a4b5401140118146000a003c0031a42001c6348882800f00b49b885190072164c2bd80a30192027c1fb8087072e004a001c01102be41740ec803503be066c07280070006005439f8005009a00c436e8017053a00ac00c81bb01ce033c35e4019809a24ec01240158032000e003801102be077c07281d90336417400a80a500060e0c14e8026800f07640cd86930036000c00a800700564164a3e9060802b00440af869303b24eb40e7831905de00d482b873f000a00ac35c8015090e021200dc01102be077c07293ad039e0c64349803503b2417482b80190e7e1b7430b80530e6240ec1db94fd22ee2294042821906cd00669d6801102be073c18c9057014a1cbc06b85612882007436e40118162073c0ec80190366134c0d781b1036a0044ae5800900560014a3e8027014a3e4c10d8020803307640048019243600ac008401983b2005e0cd80028023001c00280110e7e00540ec85cb00d64eb40e790e10b1a03ac8848305062e1d7c0764015800e0764018804d29fa02c415f8007017a0092005c00f002e001401d8015002e001400c802f018a160c0828033127215fc4e6800b003627d200ac01900da00dc00b81d9005251940be84a3007a18a400280190212) (q (ReplayFast.packedGroup 2 0x1c00280090002000c05286e7001a231c96a8713003e017c185400d85f2550c00f400783b200243748010800307640098753014a001c00681b326ce00049728082801b003401c80090dfe004c3a980a5000e06cc87080b10a2e4b5406995430bfa3d842d285ab0a390036003800c8027001c0068013000a) (ReplayFast.packedGroup 0 0x5800f03b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31556 : (runProg 6 (evenMask 217) (s31556,get4 s31556 0) p31556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h80 h86 h91 h96 h109 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31556 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),(R Z4903 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1763,(R Z5655 u109 109),Z1763,Z1763⟩,⟨Z2600,Z6920,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z5146 u86 86),Z1135,Z1135⟩,⟨Z1963,(R Z5803 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7160,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5293 u112 112),Z1331,Z1331⟩,⟨Z2151,Z6286,Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z7511 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5459 u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2355 46),(R Z6708 u64 64),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),Z5011,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R (R Z5689 u112 112) u120 120),Z1805,Z1805⟩,⟨(R Z2660 u123 123),(R Z7000 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z251,Z3885,Z251,Z251⟩,⟨Z1178,(R (R Z5176 u86 86) u112 112),Z1178,Z1178⟩,⟨Z2001,(R Z5841 u112 112),Z2001,Z2001⟩,⟨(R u53 Z2819 53),Z7238,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z5326 u91 91),Z1394,Z1394⟩,⟨Z2194,(R Z6446 u64 64),Z2194,Z2194⟩,⟨(R u124 Z3094 124),Z7586,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z718,(R Z4840 u78 78),Z718,Z718⟩,⟨Z1565,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1565,Z1565⟩,⟨Z2402,Z6761,Z2402,Z2402⟩,⟨Z3413,(R Z7747 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5065 u86 86) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R (R Z5734 u112 112) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2707 124),Z7058,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z316,(R (R Z4175 u86 86) u120 120),Z316,Z316⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5214 u91 91) u109 109),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2027,(R Z5871 u120 120),Z2027,Z2027⟩,⟨(R Z2885 u64 64),Z7290,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z541,(R Z4772 u78 78),Z541,Z541⟩,⟨Z1473,(R Z5383 u112 112),Z1473,Z1473⟩,⟨(R Z2236 u123 123),Z6497,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7641,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u80 Z741 80),(R Z4858 u78 78),(R u80 Z741 80),(R u80 Z741 80)⟩,⟨(R u32 Z1607 32),(R Z5524 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2421,Z6821,Z2421,Z2421⟩,⟨Z3500,Z7794,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z5773 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),(R Z7117 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4407 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R Z5260 u109 109),Z1302,Z1302⟩,⟨(R Z2079 u120 120),Z6138,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2941 121),(R Z7361 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4791 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1504 32),(R Z5420 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2271 124),Z6602,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3246,Z7661,Z3246,Z3246⟩⟩,⟨⟨Z811,(R (R (R Z4879 u78 78) u109 109) u120 120),Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5561 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6855 u64 64),Z2507,Z2507⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z4930 u112 112),Z917,Z917⟩,⟨Z1770,(R Z5664 u109 109),Z1770,Z1770⟩,⟨Z2608,Z6971,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R Z5155 u86 86),Z1153,Z1153⟩,⟨Z1973,(R (R Z5817 u109 109) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2762 53),(R Z7171 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u78 78) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5302,Z1337,Z1337⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u121 Z2981 121),Z7528,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z657,(R Z4815 u78 78),Z657,Z657⟩,⟨Z1553,(R (R Z5469 u91 91) u120 120),Z1553,Z1553⟩,⟨(R u46 Z2359 46),Z6721,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3359,Z7699,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z5022 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5704 u120 120),Z1815,Z1815⟩,⟨Z2666,(R Z7008 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z3977 u78 78) u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1182,(R Z5186 u86 86),Z1182,Z1182⟩,⟨Z2009,(R Z5846 u112 112),Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z7248,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4758 u78 78) u86 86),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1400 32),Z5339,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2210,Z6457,Z2210,Z2210⟩,⟨(R u124 Z3098 124),(R Z7596 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z722,(R Z4844 u78 78),Z722,Z722⟩,⟨Z1569,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1569,Z1569⟩,⟨Z2406,Z6770,Z2406,Z2406⟩,⟨Z3420,(R Z7758 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5072 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z5746,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2723 53),(R Z7067 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z323,(R Z4196 u91 91),Z323,Z323⟩,⟨(R u57 Z1239 57),(R Z5221 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z7332,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R (R Z4776 u78 78) u109 109),Z546,Z546⟩,⟨Z1479,(R (R Z5393 u109 109) u120 120),Z1479,Z1479⟩,⟨(R Z2241 u123 123),Z6522,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3205 u110 110),Z7645,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z746,(R (R Z4864 u78 78) u120 120),Z746,Z746⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5538 u120 120),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2445,(R Z6828 u64 64),Z2445,Z2445⟩,⟨Z3527,(R Z7807 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1087,(R (R Z5100 u86 86) u91 91),Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z5782,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z7126,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4567,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R Z5269 u109 109),Z1313,Z1313⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7369 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4795 u78 78) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5424 u91 91) u112 112),Z1509,Z1509⟩,⟨(R u124 Z2284 124),Z6622,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3260 u123 123),Z7667,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4884 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5566 u112 112),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z4951,Z940,Z940⟩,⟨Z1787,(R Z5673 u112 112),Z1787,Z1787⟩,⟨Z2613,Z6979,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R Z5164 u86 86),Z1160,Z1160⟩,⟨Z1977,(R (R Z5822 u109 109) u112 112),Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z7213,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,(R Z4739 u78 78),Z436,Z436⟩,⟨Z1346,Z5312,Z1346,Z1346⟩,⟨Z2182,(R Z6398 u64 64),Z2182,Z2182⟩,⟨(R u57 Z3012 57),(R Z7565 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4819 u78 78) u112 112),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 Z1557 32),(R (R Z5474 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2363 46),Z6737,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3376,Z7724,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5038 u112 112) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z5718 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,(R Z7026 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z301,(R (R Z3991 u78 78) u91 91),Z301,Z301⟩,⟨(R u32 Z1190 32),Z5199,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2014,(R Z5853 u120 120),Z2014,Z2014⟩,⟨(R u117 Z2847 117),Z7259,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z514,(R (R Z4762 u78 78) u86 86),Z514,Z514⟩,⟨(R u124 Z1435 124),(R Z5359 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2216,Z6470,Z2216,Z2216⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7620,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u80 Z733 80),(R Z4849 u78 78),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1593,(R Z5497 u91 91),Z1593,Z1593⟩,⟨Z2411,(R Z6778 u64 64),Z2411,Z2411⟩,⟨Z3427,(R Z7768 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R Z5079 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R (R Z5761 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z7093,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z4252,Z330,Z330⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z6066,Z2044,Z2044⟩,⟨(R u57 Z2927 57),Z7340,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4782 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5401 u112 112),Z1496,Z1496⟩,⟨Z2249,Z6538,Z2249,Z2249⟩,⟨(R Z3209 u110 110),Z7650,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z751,(R (R Z4869 u78 78) u112 112),Z751,Z751⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5544 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6838 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3538,(R Z7831 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3829,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1097,(R (R Z5108 u86 86) u112 112),Z1097,Z1097⟩,⟨Z1924,(R (R Z5792 u109 109) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7134,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4651 u112 112),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1319,(R Z5277 u109 109),Z1319,Z1319⟩,⟨(R u121 Z2112 121),Z6214,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2953 57),(R Z7396 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z609,(R (R Z4801 u78 78) u91 91),Z609,Z609⟩,⟨(R u32 Z1513 32),(R (R Z5446 u91 91) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2310,Z6642,Z2310,Z2310⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7676,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z864,(R (R Z4890 u78 78) u120 120),Z864,Z864⟩,⟨Z1744,(R Z5571 u112 112),Z1744,Z1744⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,Z4968,Z956,Z956⟩,⟨Z1797,(R Z5685 u109 109),Z1797,Z1797⟩,⟨Z2639,(R Z6991 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨Z1172,(R (R Z5170 u86 86) u109 109),Z1172,Z1172⟩,⟨Z1986,(R (R Z5833 u109 109) u120 120),Z1986,Z1986⟩,⟨(R u53 Z2809 53),Z7229,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z462,(R Z4749 u78 78),Z462,Z462⟩,⟨Z1358,(R Z5321 u91 91),Z1358,Z1358⟩,⟨Z2186,Z6414,Z2186,Z2186⟩,⟨(R u124 Z3089 124),Z7576,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4824 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u32 Z1561 32),(R Z5480 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2367 46),Z6746,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3385,Z7734,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z5057 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R (R Z5728 u109 109) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2694 124),(R Z7035 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z306,(R (R Z4036 u78 78) u120 120),Z306,Z306⟩,⟨(R u32 Z1197 32),Z5206,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,Z5862,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z7275,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z523,(R (R Z4767 u78 78) u86 86),Z523,Z523⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨Z2222,(R Z6489 u64 64),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7633,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u80 Z737 80),(R Z4853 u78 78),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5504 u91 91) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2415,Z6809,Z2415,Z2415⟩,⟨Z3445,Z7785,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),(R (R Z5084 u86 86) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),(R Z5768 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z7108,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4312,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z5254 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2053,(R Z6100 u64 64),Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z7347,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4787 u78 78),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1500,(R Z5408 u120 120),Z1500,Z1500⟩,⟨(R Z2266 u60 60),(R Z6568 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3234 u64 64),Z7655,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R Z4875 u78 78),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨Z1680,(R Z5551 u109 109),Z1680,Z1680⟩,⟨(R u46 Z2456 46),(R Z6847 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3833,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1102,(R (R Z5130 u86 86) u109 109),Z1102,Z1102⟩,⟨(R u46 Z1939 46),(R Z5797 u112 112),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2754 53),Z7140,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z5288 u109 109) u120 120),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7503,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z621,(R (R (R Z4805 u78 78) u91 91) u109 109),Z621,Z621⟩,⟨Z1517,(R Z5453 u91 91),Z1517,Z1517⟩,⟨(R u46 Z2351 46),(R Z6670 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3337,Z7685,Z3337,Z3337⟩⟩,⟨⟨Z885,(R Z4896 u78 78),Z885,Z885⟩,⟨Z1755,(R Z5582 u120 120),Z1755,Z1755⟩,⟨Z2583,Z6907,Z2583,Z2583⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R (R Z4914 u86 86) u112 112),Z914,Z914⟩,⟨Z1764,(R Z5656 u112 112),Z1764,Z1764⟩,⟨Z2601,Z6923,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z192 1),Z3854,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1137,(R (R Z5149 u86 86) u109 109),Z1137,Z1137⟩,⟨Z1966,(R Z5807 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R Z7162 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4713 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5294 u112 112) u120 120),Z1334,Z1334⟩,⟨(R u46 Z2154 46),(R Z6292 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2978 121),Z7516,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4811 u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5462 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2356 46),(R Z6710 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3353,Z7694,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z5013 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R Z5691 u112 112),Z1808,Z1808⟩,⟨(R Z2661 u123 123),Z7003,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3886,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1179,(R (R Z5177 u86 86) u112 112),Z1179,Z1179⟩,⟨Z2003,(R Z5842 u112 112),Z2003,Z2003⟩,⟨(R u53 Z2820 53),Z7242,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4754 u78 78) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1395 32),Z5329,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,⟨(R u124 Z3095 124),Z7588,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z719,(R (R Z4841 u78 78) u109 109),Z719,Z719⟩,⟨Z1566,(R (R Z5486 u91 91) u109 109),Z1566,Z1566⟩,⟨Z2403,Z6767,Z2403,Z2403⟩,⟨Z3415,Z7751,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5066 u86 86) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5736 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u120 120),Z7062,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z317,(R Z4186 u86 86),Z317,Z317⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5215 u91 91) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2028,Z5947,Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z7291 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4773 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1474,Z5388,Z1474,Z1474⟩,⟨(R Z2238 u123 123),Z6498,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3158,(R Z7642 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z742,(R (R Z4860 u78 78) u109 109),Z742,Z742⟩,⟨(R u32 Z1608 32),(R Z5525 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2423,Z6823,Z2423,Z2423⟩,⟨Z3501,(R Z7795 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),(R Z5775 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z7118,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4499 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R Z5261 u112 112),Z1305,Z1305⟩,⟨(R (R Z2080 u112 112) u120 120),Z6150,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2942 121),Z7364,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4792 u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R Z5421 u91 91),Z1505,Z1505⟩,⟨(R u124 Z2276 124),Z6606,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3247,Z7662,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4881 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6860,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z4936,Z926,Z926⟩,⟨Z1773,(R Z5665 u112 112),Z1773,Z1773⟩,⟨Z2609,Z6972,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z5156 u86 86),Z1155,Z1155⟩,⟨(R Z1974 u110 110),(R (R Z5818 u109 109) u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2763 53),(R Z7172 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4735 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5303 u120 120),Z1338,Z1338⟩,⟨Z2176,Z6370,Z2176,Z2176⟩,⟨(R u121 Z2982 121),(R Z7530 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z658,(R Z4816 u78 78),Z658,Z658⟩,⟨(R u32 Z1554 32),(R Z5471 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2360 46),Z6722,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3372,Z7700,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5029 u109 109) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5709 u109 109),Z1816,Z1816⟩,⟨Z2667,(R Z7015 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z281,(R (R Z3979 u78 78) u86 86),Z281,Z281⟩,⟨Z1183,(R (R Z5188 u86 86) u120 120),Z1183,Z1183⟩,⟨Z2010,(R (R Z5848 u112 112) u120 120),Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7251,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R Z4759 u78 78) u86 86),Z493,Z493⟩,⟨(R u32 Z1405 32),Z5352,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2212,Z6458,Z2212,Z2212⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7599,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z723,(R (R Z4845 u78 78) u120 120),Z723,Z723⟩,⟨Z1571,(R (R Z5492 u91 91) u112 112),Z1571,Z1571⟩,⟨Z2407,Z6773,Z2407,Z2407⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3757,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5074 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z5748 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7083,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,Z4220,Z327,Z327⟩,⟨(R u57 Z1242 57),(R Z5227 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z6022,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z7333,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4777 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5395 u109 109),Z1481,Z1481⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨Z3206,Z7646,Z3206,Z3206⟩⟩,⟨⟨Z747,(R Z4866 u78 78),Z747,Z747⟩,⟨(R (R u32 Z1628 32) u64 64),Z5540,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2446,Z6829,Z2446,Z2446⟩,⟨Z3528,Z7810,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z5101 u86 86) u91 91),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5784 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z7127 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z4583,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1315,(R Z5270 u112 112),Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z6194,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z7385,Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4797 u78 78),Z599,Z599⟩,⟨Z1510,(R (R Z5427 u91 91) u120 120),Z1510,Z1510⟩,⟨(R Z2290 u112 112),(R Z6626 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3261,Z7671,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5567 u112 112),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6875,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z4955 u91 91),Z942,Z942⟩,⟨Z1788,(R Z5676 u120 120),Z1788,Z1788⟩,⟨Z2623,Z6980,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3877,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1161,Z1161⟩,⟨Z1981,(R (R Z5824 u109 109) u120 120),Z1981,Z1981⟩,⟨Z2806,Z7221,Z2806,Z2806⟩⟩,⟨⟨Z440,(R (R Z4743 u78 78) u109 109),Z440,Z440⟩,⟨Z1347,(R Z5313 u91 91),Z1347,Z1347⟩,⟨(R Z2183 u110 110),Z6402,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3013 57),Z7567,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4820 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 Z1558 32),(R Z5476 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2364 46),Z6738,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3380,Z7730,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5040 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5721 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z7028,Z2673,Z2673⟩⟩,⟨⟨Z302,(R (R Z4024 u78 78) u112 112),Z302,Z302⟩,⟨(R u32 Z1191 32),(R Z5200 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨(R u117 Z2848 117),Z7260,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z515,(R (R Z4763 u78 78) u86 86),Z515,Z515⟩,⟨(R u124 Z1436 124),(R Z5365 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2217,Z6474,Z2217,Z2217⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7624,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u80 Z734 80),(R Z4850 u78 78),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1594,(R Z5498 u91 91),Z1594,Z1594⟩,⟨Z2412,Z6796,Z2412,Z2412⟩,⟨Z3428,Z7770,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R (R Z5080 u86 86) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),(R (R Z5764 u109 109) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2734 53),Z7097,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z332,Z4275,Z332,Z332⟩,⟨(R u121 Z1271 121),Z5247,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨(R u57 Z2928 57),(R Z7342 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4783 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5402 u112 112),Z1497,Z1497⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨Z3211,(R Z7651 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z757,(R Z4871 u78 78),Z757,Z757⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5547 u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6839,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3539,(R Z7841 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R Z5111 u86 86) u120 120),Z1098,Z1098⟩,⟨Z1928,(R Z5794 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2751 117),Z7135,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4668 u112 112),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1320,(R Z5278 u112 112),Z1320,Z1320⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2954 57),(R Z7397 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z615,(R (R Z4802 u78 78) u91 91),Z615,Z615⟩,⟨(R u32 Z1514 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2321,(R Z6650 u64 64),Z2321,Z2321⟩,⟨Z3317,(R Z7677 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z871,(R Z4892 u78 78),Z871,Z871⟩,⟨Z1746,(R Z5573 u120 120),Z1746,Z1746⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z4972 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R Z5686 u109 109),Z1799,Z1799⟩,⟨Z2645,Z6992,Z2645,Z2645⟩⟩,⟨⟨Z248,Z3882,Z248,Z248⟩,⟨Z1174,(R (R Z5171 u86 86) u109 109),Z1174,Z1174⟩,⟨Z1992,(R (R Z5834 u109 109) u120 120),Z1992,Z1992⟩,⟨(R u53 Z2810 53),Z7232,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z464,(R Z4750 u78 78),Z464,Z464⟩,⟨Z1363,(R Z5322 u91 91),Z1363,Z1363⟩,⟨(R Z2187 u110 110),Z6418,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3090 124),(R Z7577 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z705,(R Z4825 u78 78),Z705,Z705⟩,⟨(R u32 Z1562 32),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2368 46),(R Z6747 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3386,Z7735,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5061 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z5730 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2700 124),(R Z7036 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z307,(R Z4107 u120 120),Z307,Z307⟩,⟨(R u32 Z1202 32),Z5207,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2024,(R Z5864 u120 120),Z2024,Z2024⟩,⟨Z2882,Z7280,Z2882,Z2882⟩⟩,⟨⟨Z526,(R Z4768 u78 78),Z526,Z526⟩,⟨Z1469,(R Z5374 u109 109),Z1469,Z1469⟩,⟨Z2224,(R Z6490 u64 64),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7634,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u80 Z738 80),(R Z4854 u78 78),(R u80 Z738 80),(R u80 Z738 80)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5505 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2416,Z6818,Z2416,Z2416⟩,⟨Z3446,(R Z7786 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5086 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z5769 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z7109,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4355 u91 91) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨Z2060,Z6106,Z2060,Z2060⟩,⟨(R u121 Z2934 121),Z7353,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4788 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1501 32),Z5410,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2267 u60 60),Z6570,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3235 u64 64),Z7657,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨(R u65 Z1689 65),(R Z5552 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6850,Z2459,Z2459⟩,Z3568⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1129,(R (R Z5131 u86 86) u112 112),Z1129,Z1129⟩,⟨(R u46 Z1942 46),(R (R Z5798 u112 112) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2755 53),Z7142,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4692,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5290 u109 109),Z1328,Z1328⟩,⟨Z2136,Z6250,Z2136,Z2136⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7506,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z637,(R (R (R Z4806 u78 78) u91 91) u112 112),Z637,Z637⟩,⟨Z1518,(R (R Z5456 u91 91) u109 109),Z1518,Z1518⟩,⟨(R u46 Z2352 46),Z6678,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3339,(R Z7686 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z888,(R Z4897 u78 78),Z888,Z888⟩,⟨Z1760,(R Z5583 u120 120),Z1760,Z1760⟩,⟨Z2585,Z6914,Z2585,Z2585⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3621,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u86 86),(R Z4920 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨Z2602,(R Z6958 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z5150 u86 86) u112 112),Z1146,Z1146⟩,⟨(R Z1971 u110 110),(R Z5812 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2760 53),Z7165,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4715 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R Z5296 u112 112),Z1335,Z1335⟩,⟨Z2164,Z6354,Z2164,Z2164⟩,⟨(R u121 Z2979 121),Z7522,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4812 u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5465 u91 91) u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2357 46),Z6718,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3355,Z7695,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z5014 u112 112),Z970,Z970⟩,⟨Z1813,(R Z5692 u112 112),Z1813,Z1813⟩,⟨(R Z2663 u123 123),Z7004,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z277 u86 86),Z3935,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1180,(R Z5182 u86 86),Z1180,Z1180⟩,⟨Z2004,(R (R Z5843 u112 112) u120 120),Z2004,Z2004⟩,⟨(R u53 Z2821 53),Z7245,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z490,(R (R Z4756 u78 78) u86 86),Z490,Z490⟩,⟨Z1396,(R Z5333 u112 112),Z1396,Z1396⟩,⟨Z2198,Z6454,Z2198,Z2198⟩,⟨(R u124 Z3096 124),Z7591,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z720,(R (R Z4842 u78 78) u112 112),Z720,Z720⟩,⟨Z1567,(R (R Z5487 u91 91) u109 109),Z1567,Z1567⟩,⟨Z2404,Z6768,Z2404,Z2404⟩,⟨Z3417,(R Z7753 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3753,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5069 u86 86) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1839,(R Z5737 u112 112),Z1839,Z1839⟩,⟨(R u53 Z2721 53),Z7065,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,(R Z4188 u86 86),Z321,Z321⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5218 u91 91) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2029,Z5986,Z2029,Z2029⟩,⟨(R u57 Z2916 57),Z7310,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4774 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1476,Z5389,Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z6502,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3180 u64 64),Z7643,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z744,(R (R Z4861 u78 78) u112 112),Z744,Z744⟩,⟨(R u32 Z1611 32),(R Z5528 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2425,Z6826,Z2425,Z2425⟩,⟨Z3503,(R Z7796 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1070 u86 86),(R (R Z5097 u86 86) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1900 117),Z5778,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z7119,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4539 u120 120),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1310,Z5266,Z1310,Z1310⟩,⟨(R (R Z2081 u112 112) u120 120),Z6162,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2943 121),Z7365,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4793 u78 78),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1507,(R Z5422 u91 91),Z1507,Z1507⟩,⟨(R u124 Z2278 124),Z6610,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3258 u123 123),Z7665,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4882 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5564 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6862 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z4941,Z935,Z935⟩,⟨Z1779,Z5670,Z1779,Z1779⟩,⟨Z2610,Z6973,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R (R Z5157 u86 86) u109 109),Z1156,Z1156⟩,⟨(R Z1975 u110 110),(R (R (R Z5819 u109 109) u112 112) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2784 117),Z7185,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4736 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5308 u120 120),Z1339,Z1339⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨(R u57 Z3010 57),Z7533,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4817 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1555 32),(R Z5472 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2361 46),(R Z6730 u64 64),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3373,(R Z7704 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5032 u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z5710 u112 112),Z1817,Z1817⟩,⟨Z2669,(R Z7021 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z289,(R Z3985 u78 78),Z289,Z289⟩,⟨(R u32 Z1184 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2011,(R (R Z5849 u112 112) u120 120),Z2011,Z2011⟩,⟨(R u117 Z2845 117),Z7254,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z503,(R (R (R Z4760 u78 78) u86 86) u109 109),Z503,Z503⟩,⟨(R u32 Z1406 32),(R Z5355 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2214,Z6462,Z2214,Z2214⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7600,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z724,(R Z4847 u78 78),Z724,Z724⟩,⟨Z1572,(R (R Z5493 u91 91) u112 112),Z1572,Z1572⟩,⟨Z2408,Z6776,Z2408,Z2408⟩,⟨Z3424,Z7766,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5076 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z5749 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z7085,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z328,(R Z4239 u120 120),Z328,Z328⟩,⟨(R u57 Z1248 57),(R Z5228 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,(R Z6028 u64 64),Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z7334,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4778 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,(R Z5396 u109 109),Z1484,Z1484⟩,⟨Z2243,Z6534,Z2243,Z2243⟩,⟨(R Z3207 u110 110),Z7647,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z748,(R Z4867 u78 78),Z748,Z748⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5541,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2447,Z6833,Z2447,Z2447⟩,⟨Z3531,(R Z7817 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,(R Z5104 u86 86),Z1090,Z1090⟩,⟨(R u117 Z1913 117),(R Z5785 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z7128,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4592 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5273 u120 120),Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z6202,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7387 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,(R Z4798 u78 78),Z602,Z602⟩,⟨(R u32 Z1511 32),(R Z5429 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2299 46),Z6630,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3263 u123 123),(R Z7672 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4887 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R (R Z5568 u112 112) u120 120),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6882 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z947,(R (R Z4959 u91 91) u112 112),Z947,Z947⟩,⟨Z1789,(R (R Z5680 u109 109) u112 112),Z1789,Z1789⟩,⟨Z2634,(R Z6981 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R Z5166 u86 86) u109 109),Z1163,Z1163⟩,⟨Z1982,(R Z5827 u109 109),Z1982,Z1982⟩,⟨(R u53 Z2807 53),Z7224,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z459,(R (R Z4744 u78 78) u112 112),Z459,Z459⟩,⟨Z1349,(R (R Z5319 u91 91) u109 109),Z1349,Z1349⟩,⟨(R Z2184 u110 110),Z6406,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3014 57),Z7568,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4821 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1559 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2365 46),Z6742,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3382,(R Z7731 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z5041 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5724,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),(R Z7030 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z303,(R (R Z4033 u78 78) u120 120),Z303,Z303⟩,⟨(R u32 Z1193 32),Z5203,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2020,(R Z5858 u120 120),Z2020,Z2020⟩,⟨Z2878,Z7262,Z2878,Z2878⟩⟩,⟨⟨Z517,(R (R (R Z4764 u78 78) u86 86) u120 120),Z517,Z517⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5366 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2219,Z6482,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7630,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u80 Z735 80),(R (R Z4851 u78 78) u109 109),(R u80 Z735 80),(R u80 Z735 80)⟩,⟨Z1595,(R Z5501 u91 91),Z1595,Z1595⟩,⟨Z2413,Z6800,Z2413,Z2413⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R (R Z5081 u86 86) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z5766 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z7098,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z4291,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5250 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨(R u57 Z2929 57),Z7343,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4784 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,(R Z5404 u120 120),Z1498,Z1498⟩,⟨Z2255,Z6548,Z2255,Z2255⟩,⟨(R Z3232 u64 64),Z7653,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z4872 u78 78) u120 120),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1659,Z5549,Z1659,Z1659⟩,⟨(R (R Z2451 u109 109) u112 112),Z6842,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3540,(R Z7847 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3831,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1099,(R Z5113 u86 86),Z1099,Z1099⟩,⟨(R u46 Z1935 46),(R Z5795 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2752 117),(R Z7136 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4672 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R Z5281 u120 120),Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2955 57),Z7501,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R (R Z4803 u78 78) u91 91),Z618,Z618⟩,⟨(R u32 Z1515 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2349 46),Z6662,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3319,Z7679,Z3319,Z3319⟩⟩,⟨⟨Z879,(R Z4893 u78 78),Z879,Z879⟩,⟨Z1749,Z5575,Z1749,Z1749⟩,⟨Z2581,Z6892,Z2581,Z2581⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z4978,Z966,Z966⟩,⟨Z1802,(R Z5687 u112 112),Z1802,Z1802⟩,⟨Z2649,Z6995,Z2649,Z2649⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨Z1176,(R (R Z5172 u86 86) u112 112),Z1176,Z1176⟩,⟨Z1995,(R Z5837 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7235,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z476,(R (R Z4751 u78 78) u86 86),Z476,Z476⟩,⟨Z1364,(R (R Z5323 u91 91) u120 120),Z1364,Z1364⟩,⟨(R Z2188 u110 110),Z6426,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3092 124),Z7578,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z716,(R Z4838 u78 78),Z716,Z716⟩,⟨(R u32 Z1563 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2370 46),Z6752,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3390,Z7738,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R u68 Z1002 68),(R Z5062 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5731 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2701 124),Z7056,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z310,(R Z4143 u86 86),Z310,Z310⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5208 u91 91),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2025,(R Z5865 u120 120),Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R Z7282 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4769 u78 78) u91 91),Z532,Z532⟩,⟨Z1470,(R Z5375 u112 112),Z1470,Z1470⟩,⟨Z2230,(R Z6492 u64 64),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7637,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u80 Z739 80),(R (R Z4855 u78 78) u120 120),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2417,Z6819,Z2417,Z2417⟩,⟨Z3489,Z7788,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z5087 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),(R (R Z5770 u112 112) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z7112,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4366 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z5258,Z1299,Z1299⟩,⟨(R (R Z2077 u112 112) u120 120),Z6122,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2939 121),Z7356,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4789 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1502 32),Z5411,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2268 u60 60),Z6590,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3237,Z7658,Z3237,Z3237⟩⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R (R Z4877 u78 78) u109 109),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2465 46),Z6851,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R (R Z5134 u86 86) u120 120),Z1130,Z1130⟩,⟨Z1954,(R Z5800 u112 112),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z7144 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4695 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R Z5291 u109 109),Z1329,Z1329⟩,⟨(R u46 Z2147 46),Z6258,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7509,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z639,(R (R Z4807 u78 78) u91 91),Z639,Z639⟩,⟨Z1519,(R (R Z5457 u91 91) u112 112),Z1519,Z1519⟩,⟨(R u46 Z2353 46),Z6682,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3341,(R Z7687 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z899,(R (R Z4899 u78 78) u120 120),Z899,Z899⟩,⟨Z1761,Z5586,Z1761,Z1761⟩,⟨Z2598,(R Z6916 u64 64),Z2598,Z2598⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),Z4926,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1768,Z5663,Z1768,Z1768⟩,⟨Z2607,(R Z6970 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z5153 u86 86) u120 120),Z1151,Z1151⟩,⟨(R Z1972 u110 110),(R Z5813 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2761 53),Z7170,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4719 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5297 u112 112),Z1336,Z1336⟩,⟨Z2166,Z6358,Z2166,Z2166⟩,⟨(R u121 Z2980 121),Z7525,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4814 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5466 u91 91) u112 112),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2358 46),Z6719,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3357,(R Z7696 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5020,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z5703 u120 120),Z1814,Z1814⟩,⟨(R Z2665 u123 123),Z7006,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3959 u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1181,(R (R Z5183 u86 86) u120 120),Z1181,Z1181⟩,⟨Z2008,(R Z5845 u112 112),Z2008,Z2008⟩,⟨(R u53 Z2822 53),(R Z7247 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4757 u78 78) u86 86),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 Z1399 32),(R Z5336 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2207,Z6456,Z2207,Z2207⟩,⟨(R u124 Z3097 124),Z7594,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z721,(R Z4843 u78 78),Z721,Z721⟩,⟨Z1568,(R (R Z5488 u91 91) u112 112),Z1568,Z1568⟩,⟨Z2405,Z6769,Z2405,Z2405⟩,⟨Z3418,Z7756,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3754,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5071 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z5745,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z7066,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z322,(R Z4194 u91 91),Z322,Z322⟩,⟨Z1235,(R Z5220 u91 91),Z1235,Z1235⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7323,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4775 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1478,(R (R Z5390 u109 109) u112 112),Z1478,Z1478⟩,⟨(R Z2240 u123 123),Z6506,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3199,Z7644,Z3199,Z3199⟩⟩,⟨⟨Z745,(R Z4863 u78 78),Z745,Z745⟩,⟨(R u32 Z1617 32),(R Z5535 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2444,Z6827,Z2444,Z2444⟩,⟨Z3505,Z7805,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1081,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1081,Z1081⟩,⟨(R u117 Z1903 117),(R Z5779 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7122,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4564 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨(R (R Z2082 u112 112) u120 120),Z6170,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2944 121),Z7367,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4794 u78 78),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1508,(R (R Z5423 u91 91) u109 109),Z1508,Z1508⟩,⟨(R u124 Z2282 124),Z6618,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3259 u123 123),(R Z7666 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4883 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5565 u109 109),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6871,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z4945 u112 112),Z938,Z938⟩,⟨Z1782,(R Z5672 u109 109),Z1782,Z1782⟩,⟨Z2611,Z6976,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z213 65),Z3875,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5158 u86 86) u112 112),Z1158,Z1158⟩,⟨(R Z1976 u110 110),(R (R Z5821 u109 109) u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2785 117),Z7212,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4737 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5309 u120 120),Z1340,Z1340⟩,⟨Z2178,Z6394,Z2178,Z2178⟩,⟨(R u57 Z3011 57),(R Z7538 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z660,(R (R Z4818 u78 78) u109 109),Z660,Z660⟩,⟨(R u32 Z1556 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2362 46),Z6736,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5034 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R Z5717 u109 109),Z1818,Z1818⟩,⟨Z2670,Z7024,Z2670,Z2670⟩⟩,⟨⟨Z290,(R Z3987 u78 78),Z290,Z290⟩,⟨Z1186,Z5197,Z1186,Z1186⟩,⟨Z2012,(R Z5852 u112 112),Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R Z7256 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z512,(R (R (R Z4761 u78 78) u86 86) u112 112),Z512,Z512⟩,⟨(R Z1418 u60 60),(R Z5356 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2215,Z6469,Z2215,Z2215⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7604 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u80 Z732 80),(R Z4848 u78 78),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1573,(R (R Z5495 u91 91) u120 120),Z1573,Z1573⟩,⟨Z2409,Z6777,Z2409,Z2409⟩,⟨Z3425,(R Z7767 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,(R Z5077 u86 86),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z5754 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z7089,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z329,Z4250,Z329,Z329⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z6062,Z2038,Z2038⟩,⟨(R u57 Z2922 57),Z7337,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4780 u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R (R Z5399 u112 112) u120 120),Z1495,Z1495⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,⟨(R Z3208 u110 110),Z7649,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z749,(R (R Z4868 u78 78) u109 109),Z749,Z749⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5543 u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6836,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3536,(R Z7822 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R Z5107 u86 86) u109 109),Z1093,Z1093⟩,⟨(R Z1919 u109 109),(R (R Z5789 u109 109) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2749 117),Z7131,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4607 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,Z5275,Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z7389,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z603,(R (R Z4799 u78 78) u91 91),Z603,Z603⟩,⟨(R u32 Z1512 32),(R Z5430 u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2302 46),Z6634,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u124 Z3291 124),Z7675,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z859,(R (R Z4888 u78 78) u112 112),Z859,Z859⟩,⟨Z1743,(R Z5570 u112 112),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z4965 u91 91),Z950,Z950⟩,⟨Z1790,(R (R Z5683 u109 109) u120 120),Z1790,Z1790⟩,⟨Z2635,Z6986,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨Z1167,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1167,Z1167⟩,⟨Z1984,(R (R Z5828 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2808 53),Z7228,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z461,(R (R Z4747 u78 78) u120 120),Z461,Z461⟩,⟨Z1355,(R (R Z5320 u91 91) u112 112),Z1355,Z1355⟩,⟨(R Z2185 u110 110),Z6410,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3015 57),Z7569,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4822 u78 78) u120 120),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1560 32),(R Z5479 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2366 46),Z6745,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3384,Z7733,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5046,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u60 60),Z7034,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z304,(R (R Z4035 u78 78) u120 120),Z304,Z304⟩,⟨(R u32 Z1196 32),(R Z5204 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2021,(R Z5859 u120 120),Z2021,Z2021⟩,⟨(R Z2880 u64 64),Z7269,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z518,(R (R Z4766 u78 78) u86 86),Z518,Z518⟩,⟨Z1447,(R Z5369 u120 120),Z1447,Z1447⟩,⟨Z2220,Z6486,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7631 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4852 u78 78) u112 112),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1599,(R Z5502 u91 91),Z1599,Z1599⟩,⟨Z2414,Z6803,Z2414,Z2414⟩,⟨Z3441,Z7784,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5083 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z5767 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z7107,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4310,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5251 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R Z6098 u64 64),Z2052,Z2052⟩,⟨(R u121 Z2932 121),Z7344,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4785 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5407,Z1499,Z1499⟩,⟨Z2264,Z6562,Z2264,Z2264⟩,⟨(R Z3233 u64 64),Z7654,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R Z4874 u78 78),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R u1 Z1663 1),Z5550,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2455 46),Z6845,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3543,(R Z7852 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3832,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,(R Z5114 u86 86),Z1100,Z1100⟩,⟨Z1937,(R Z5796 u112 112),Z1937,Z1937⟩,⟨Z2753,Z7139,Z2753,Z2753⟩⟩,⟨⟨Z387,(R Z4679 u120 120),Z387,Z387⟩,⟨Z1325,(R (R Z5285 u109 109) u112 112),Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z6238,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),Z7502,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z620,(R (R Z4804 u78 78) u91 91),Z620,Z620⟩,⟨(R u32 Z1516 32),(R Z5452 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u46 Z2350 46),Z6666,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3331,(R Z7681 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z882,(R (R Z4894 u78 78) u120 120),Z882,Z882⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨Z2582,(R Z6900 u64 64),Z2582,Z2582⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z5007,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R Z5688 u112 112),Z1803,Z1803⟩,⟨Z2658,Z6998,Z2658,Z2658⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨Z1177,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1177,Z1177⟩,⟨Z1998,(R (R Z5839 u112 112) u120 120),Z1998,Z1998⟩,⟨(R u53 Z2818 53),(R Z7237 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z482,(R (R Z4752 u78 78) u86 86),Z482,Z482⟩,⟨Z1367,(R Z5325 u91 91),Z1367,Z1367⟩,⟨Z2189,Z6438,Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z7582,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z717,(R Z4839 u78 78),Z717,Z717⟩,⟨Z1564,(R (R Z5483 u91 91) u109 109),Z1564,Z1564⟩,⟨Z2401,Z6754,Z2401,Z2401⟩,⟨Z3412,(R Z7740 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5063 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z5733 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2706 124),Z7057,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z315,(R Z4167 u86 86),Z315,Z315⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5211 u91 91),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2026,Z5868,Z2026,Z2026⟩,⟨(R Z2884 u64 64),Z7284,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4770 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1471,(R Z5382 u109 109),Z1471,Z1471⟩,⟨Z2233,Z6494,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7640,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u80 Z740 80),(R Z4857 u78 78),(R u80 Z740 80),(R u80 Z740 80)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5521,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2418,Z6820,Z2418,Z2418⟩,⟨Z3498,(R Z7790 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5091 u86 86) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z5772 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z7115,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4368 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5259,Z1300,Z1300⟩,⟨(R Z2078 u112 112),Z6134,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),Z7359,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4790 u78 78),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u32 Z1503 32),(R Z5414 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2270,Z6594,Z2270,Z2270⟩,⟨Z3245,(R Z7659 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R Z4878 u78 78) u109 109),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),(R (R Z5559 u109 109) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6853,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3839,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R (R Z5141 u86 86) u112 112),Z1134,Z1134⟩,⟨Z1962,(R Z5801 u112 112),Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z7150,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4706,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R Z5292 u112 112),Z1330,Z1330⟩,⟨(R u46 Z2149 46),Z6262,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7510,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4808 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1533,(R Z5458 u91 91),Z1533,Z1533⟩,⟨(R u46 Z2354 46),Z6702,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4900 u78 78) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1762,Z5654,Z1762,Z1762⟩,⟨Z2599,Z6919,Z2599,Z2599⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31556 ok31556)
