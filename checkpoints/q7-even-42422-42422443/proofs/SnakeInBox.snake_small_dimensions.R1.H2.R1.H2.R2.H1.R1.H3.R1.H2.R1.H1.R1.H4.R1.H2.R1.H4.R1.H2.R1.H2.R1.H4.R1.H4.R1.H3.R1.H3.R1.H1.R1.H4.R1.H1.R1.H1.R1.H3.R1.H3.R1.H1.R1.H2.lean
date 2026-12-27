import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31043 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 104466221613116) (lf 90117)) (node (lf 11342766245) (lf 1144039658134208540) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022401787740766228) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 127552879132686) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 1026916379263352839) (lf 1384601) (lf 1384601)) (node (lf 105015105904783) (lf 8855464075059188760628) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080987069898653896) (lf 1022424878693253158) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 111830139851395718072385586) (lf 14899380244) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 125353251864654) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 1117004865827618892) (lf 12819308723) (lf 12819308723)) (node (lf 1117012018962432152) (lf 6936642381429482881036) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832141374) (lf 990888685379911706) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10478020867438799962132) (lf 102266258702364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819341489) (lf 9298194958719975735382) (lf 12819341489) (lf 12819341489)) (node (lf 134705543946405) (lf 999881590177972238) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178821) (lf 7674737335355692335136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3506557) (lf 990910678028714046) (lf 1597573)) (node (lf 1532075) (lf 963872586516316206) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386436) (lf 1022401787874983958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177957) (lf 999883789603913748) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 1026919677798285319) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849705) (lf 1144026468021420108) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486623812) (lf 936849884207251512) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 7674566193072293806102) (lf 7852564565) (lf 7852564565))) (node (node (lf 83572884127876) (lf 136348368306260) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279119913) (lf 9298194953222417596492) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 84671790792716) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 108861986488346) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 117660227125276) (lf 2214830105) (lf 2214830105)) (node (lf 4765294659) (lf 9372026976508780085344) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 990879888481452046) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359055) (lf 7674593222366639472676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 12482478087) (lf 114362363281476) (lf 1155205)) (node (lf 12685025421) (lf 1144009971320127534) (lf 12685025421) (lf 12685025421)) (node (lf 8707854109071898132620) (lf 1022418280818081818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 990882087907393556) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174434898054) (lf 123157785649248) (lf 79174434898054) (lf 79174434898054)) (node (lf 1532083) (lf 139650460008532) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 124809335324742) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7969849206241004863510) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 1035951068658057312) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 1117019159478976590) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401054597152) (lf 990896381021896716) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 7674584212968361459744) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 1144026463994478620) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 1022398488668962828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 96766553096206) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473751) (lf 96768163708966) (lf 3473751) (lf 3473751)))) (node (node (node (lf 598033) (lf 138546786828295) (lf 8560262142076933308496) (lf 598033)) (node (lf 34637904994343) (lf 102266661666868) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 124809335013408) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 999902481301864468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 139650460082302) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1117018064396681316) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865737) (lf 1859804) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 14899396630) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 1080990363466727526) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 1080989262411497556) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 7010429358823966933006) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 990893083829141536) (lf 3457327) (lf 3457327))) (node (node (lf 11745419427) (lf 138546787287068) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 15234859020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 7674728318260832927758) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506533) (lf 108863462883376) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155655) (lf 3408249) (lf 107764756545596) (lf 155655)) (node (lf 11879653541) (lf 1144040757645852700) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022413882368851988) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 7010438369321756573716) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 1116988373152940039) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 9150666023434607001652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069898621072) (lf 1022435873809694758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859795) (lf 6789095455934860443670) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 131950321729614) (lf 12013756563) (lf 12013756563)) (node (lf 12819308695) (lf 1117004865827668044) (lf 12819308695) (lf 12819308695)) (node (lf 14967087307) (lf 999880490532110348) (lf 14967087307) (lf 14967087307)) (node (lf 17114710238) (lf 999900282681229338) (lf 17114710238) (lf 17114710238))) (node (node (lf 4228128795) (lf 102266661404700) (lf 4228128795) (lf 4228128795)) (node (lf 12819243169) (lf 9372026971011221946454) (lf 12819243169) (lf 12819243169)) (node (lf 9003056068993060733092) (lf 6789095451536813932558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 108862389141536) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3408255) (lf 14765506622) (lf 1597575)) (node (lf 11745452171) (lf 1080966176828162094) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 1022413882503069718) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 6493974571253223391252) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 1080962875676033076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 126456320278606) (lf 1450153) (lf 1450153)) (node (lf 12544308434414017740820) (lf 1044959920468590648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 87970996813846) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 1237015) (lf 1237015)) (node (lf 1405189058262794264) (lf 9298276018015710412876) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101321431) (lf 7674566187574735667212) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 114359544709146) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 131953878499356) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 9298194966416557129828) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7674584203072756809742) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490127) (lf 7010591500505180471332) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 5637373957) (lf 14765555780) (lf 1105927)) (node (lf 15906349221) (lf 9371954891426951331886) (lf 15906349221) (lf 15906349221)) (node (lf 43435743043599) (lf 1022435873004388378) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 126456320532582) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 1080981570796257366) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176198) (lf 1022435876628267088) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13872496543863466033208) (lf 104463671476246) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825475609) (lf 1135030260460388448) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276699) (lf 1135039055815114830) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 990906276626694156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359007) (lf 7305658338692754096160) (lf 3359007) (lf 3359007))) (node (node (lf 10773348921001831055364) (lf 125351037091868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878649892996) (lf 1022407284762116108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608659657) (lf 8560117990604973473806) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 990896382766727206) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1106053) (lf 139646432673799) (lf 14899871824) (lf 1106053)) (node (lf 34637770711055) (lf 1116994974249844788) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1022408385884373028) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 999903580813508628) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1008918475777507404) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 1117019163908309094) (lf 134702859493557) (lf 134702859493557)) (node (lf 103972048106303450790821912) (lf 5903597691702104670220) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756220) (lf 6789122479731647971354) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12550627467) (lf 1135033558256893959) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 1135033558256894036) (lf 2072765) (lf 2072765)) (node (lf 1859779) (lf 990873291411587086) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 990895282852429856) (lf 3244337) (lf 3244337))) (node (node (lf 8486285992611741450374) (lf 1080981565829988380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 1022405085873045518) (lf 5973286983) (lf 5973286983)) (node (lf 9150634525732254580904) (lf 990900779202691086) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457383) (lf 14899609648) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 118759872987196) (lf 286731)) (node (lf 15637815465) (lf 1135043453861691420) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 936830092997951508) (lf 13758980291) (lf 13758980291)) (node (lf 1071986468854513834) (lf 5903651739295679725588) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9597722763) (lf 102266662068276) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 112162668970060) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1022424879364341808) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 990876590483390486) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 139646433083399) (lf 46732801122323) (lf 46732801122323)) (node (lf 12013854871) (lf 9150548943038434689100) (lf 12013854871) (lf 12013854871)) (node (lf 14967005339) (lf 5903651734897633214476) (lf 14967005339) (lf 14967005339)) (node (lf 3162371) (lf 103364428267546) (lf 3162371) (lf 3162371))) (node (node (lf 1812127759) (lf 1008905279020367900) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 8855464099248444571744) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 990876589946519566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 114359947362336) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 9059926021) (lf 7969885260326791331908) (lf 1335443)) (node (lf 12685025451) (lf 918829986730311726) (lf 12685025451) (lf 12685025451)) (node (lf 130306960662733) (lf 124809334931478) (lf 130306960662733) (lf 130306960662733)) (node (lf 2072813) (lf 7674566191972782178324) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 1144013270325116980) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 139650460008526) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788998) (lf 15235252284) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443547829) (lf 7305658333195195957270) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 1117010364392734806) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515689) (lf 139646433132622) (lf 1515689) (lf 1515689)) (node (lf 139653010940118) (lf 87970325725196) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178773) (lf 1044956070164627482) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 112155421147164) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 9150666050922397696102) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 7674593210272011567118) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375445) (lf 104464611000356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 125353386082332) (lf 999913479773749318) (lf 581639)) (node (lf 1062952877965000868) (lf 8855473078959908634670) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322920481182758518798) (lf 1022407286104293408) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114718439) (lf 990888684977258516) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 131953878499335) (lf 2214731789) (lf 2214731789)) (node (lf 31339638579221) (lf 1026943872825852000) (lf 31339638579221) (lf 31339638579221)) (node (lf 999917328870719638) (lf 15235416144) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641107641) (lf 999907978994302998) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780631) (lf 1080989262411497477) (lf 10805780631) (lf 10805780631)) (node (lf 846779546229620890) (lf 1026938369496236116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890961569) (lf 14899314700) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293473) (lf 7674638256163890004000) (lf 3293473) (lf 3293473))) (node (node (lf 15369412773) (lf 138546787237916) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1022421578413490188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 8560136005003482988558) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 127554489745446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646727) (lf 102266259431470) (lf 1818844) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 963869282075836468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461164236816) (lf 936838889090973732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 107762072190996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 1080976069681348684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 1135039059975962736) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 999877191997177868) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104597410012) (lf 7969714100451206758426) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 33537319477275) (lf 1135039056419192944) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564859) (lf 1144046255204073556) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 5903633721598635327502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211577) (lf 990896382364074016) (lf 3211577) (lf 3211577))) (node (node (lf 3825541159) (lf 1026943867054456860) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 936826794463068174) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 999913476015652878) (lf 893027) (lf 893027)) (node (lf 3457387) (lf 999903583229427768) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 999906882167013438) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 810743596075876398) (lf 3154468875) (lf 3154468875)) (node (lf 1663115) (lf 124809469132820) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 6936669407425293664276) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 98964972666932) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 1035940076964331596) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728659) (lf 124809335144496) (lf 1728659) (lf 1728659)) (node (lf 8121131061) (lf 6493974572352735019030) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980732527781374738436) (lf 125353386082388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167016493206) (lf 9298167931624653324364) (lf 101167016493206) (lf 101167016493206)) (node (lf 122060556288154) (lf 6936669403027247153164) (lf 122060556288154) (lf 122060556288154)) (node (lf 3178761) (lf 104463939911706) (lf 3178761) (lf 3178761))) (node (node (lf 1288047087359016974) (lf 1144013269854748700) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 104466222547104) (lf 9298194964217533874272) (lf 104466222547104) (lf 104466222547104)) (node (lf 128108608413863) (lf 6789122473134578204686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391821) (lf 1044956070567280672) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106501) (lf 98964972404764) (lf 7969930296323065118788) (lf 106501)) (node (lf 12684976269) (lf 1026916379263615022) (lf 12684976269) (lf 12684976269)) (node (lf 130306960629901) (lf 1022405086678351898) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 87970862596116) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301985295) (lf 12483338324) (lf 5301985295) (lf 5301985295)) (node (lf 1482931) (lf 126456320278612) (lf 1482931) (lf 1482931)) (node (lf 122610110882003) (lf 1044959920871243838) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 7674674279463350894614) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1135024762902249558) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1135030259721961550) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 101164465455116) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 6493992592248802672672) (lf 3293461) (lf 3293461))) (node (node (lf 3422855203) (lf 1026932871938015260) (lf 3422855203) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 9372081023002843512934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 7674638246268285353998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490133) (lf 127554355527716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 136348368306204) (lf 14765572166) (lf 1630343)) (node (lf 1062952877964951692) (lf 9298276001523035996206) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843434573) (lf 1022420480244023328) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 7969822183543728963604) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 138550948438140) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 1135030263882940512) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 15235481688) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905573990584) (lf 999917874599100438) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12416393365) (lf 1117018059967332359) (lf 12416393365) (lf 12416393365)) (node (lf 173726931255324) (lf 1144031961552699476) (lf 173726931255324) (lf 173726931255324)) (node (lf 1013431976714764448) (lf 5903624714399380570126) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309861) (lf 6936804522011184791584) (lf 3309861) (lf 3309861))) (node (node (lf 10846892702916925472774) (lf 125351037141020) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963880284776317062) (lf 1022435872064864268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388457) (lf 990896381156114446) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375461) (lf 990896383437815856) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 95666437783598) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 8855401024664405458996) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 15235055652) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 999917874464882708) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 1144026464464650316) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 1144052856300486780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 6051198665889813790732) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139544861982818492) (lf 6789140494130157486106) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 18143888187405) (lf 1135043454599921784) (lf 18143888187405) (lf 18143888187405)) (node (lf 2089151) (lf 8486529212276024311894) (lf 2089151) (lf 2089151)) (node (lf 130307766132901) (lf 7010438366023221690382) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244349) (lf 7674728328156437577760) (lf 3244349) (lf 3244349))) (node (node (lf 7046766629) (lf 1035953265466703900) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 124809469083662) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 118756785979406) (lf 614443) (lf 614443)) (node (lf 3441009) (lf 14765457464) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7969876248729490063420) (lf 155653)) (node (lf 11879653543) (lf 1080990361923141660) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022405086275698708) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 5682272796012252938260) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 1035923580733145134) (lf 1646745) (lf 1646745)) (node (lf 131404458745999) (lf 9150611980239078457396) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229187940496) (lf 1022425978204897318) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 127553281785876) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 125353386082382) (lf 10403111059) (lf 10403111059)) (node (lf 12416606375) (lf 1135019264605536332) (lf 12416606375) (lf 12416606375)) (node (lf 9150593986187843141784) (lf 7231790286609372577804) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832075838) (lf 999895884634652698) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10478020867438799962124) (lf 1116988373152940060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819341473) (lf 9371981935014948159574) (lf 12819341473) (lf 12819341473)) (node (lf 9003074085041039229124) (lf 82472901722126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 7969885240535582031904) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3539325) (lf 999917877283455038) (lf 1138823)) (node (lf 1400971) (lf 1008908582790103086) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386380) (lf 1022405086409916438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980517101) (lf 84672327663636) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 1035926879268028468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 12482936910) (lf 11879702673) (lf 11879702673)) (node (lf 12544182333624451366932) (lf 1022431476971077688) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564533) (lf 7969714098252183502870) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 136347495596039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119897) (lf 9371981929517390020684) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353229) (lf 6125039685380314759180) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7969930273233320935450) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 123157785346076) (lf 2214830097) (lf 2214830097)) (node (lf 13356277955) (lf 9372081019704308629600) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 999887087736193038) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408207) (lf 8560036937906308562980) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 12483354652) (lf 999917877686108228) (lf 1220741)) (node (lf 15906349233) (lf 8412679163596036030510) (lf 15906349233) (lf 15906349233)) (node (lf 8707854107422429315212) (lf 1022420479841370138) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 8560027921910960783380) (lf 7449927727) (lf 7449927727))) (node (node (lf 95667176464518) (lf 123157785665632) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466531) (lf 1008923976758198358) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 124809469542470) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 990896381692985366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797333) (lf 1080987064797626464) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 1135033558256894030) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 999903580276637708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 90170691190816) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 5637783580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1022399588180606988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 7305739393590442262542) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178841) (lf 8560118003799113007142) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335897) (lf 138547525812252) (lf 118761215164496) (lf 335897)) (node (lf 26941189316623) (lf 1008908583192756276) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 124809469231136) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 8560136008302017871892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 112159246368844) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1135032462906196068) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 127558584352872) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 127553416003606) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 1117019160351539302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 1117018059967332436) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 7231790287708884205582) (lf 843875) (lf 843875)) (node (lf 3506479) (lf 999900283083882528) (lf 3506479) (lf 3506479))) (node (node (lf 127005338427555) (lf 139646433132572) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1022398488803180558) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 990899679691046926) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359079) (lf 114361021104176) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286727) (lf 3424633) (lf 108864268189756) (lf 286727)) (node (lf 12416524453) (lf 1117024657037197340) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022418280415428628) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7674521155976508391444) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 1135002772535476270) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 9298239976024551850036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609772716176) (lf 1044959919260631078) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 136348502523982) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 8265105227498765598796) (lf 12416508055) (lf 12416508055)) (node (lf 14967087259) (lf 81373255860236) (lf 14967087259) (lf 14967087259)) (node (lf 17114710206) (lf 101165404979226) (lf 17114710206) (lf 17114710206))) (node (node (lf 2214780943) (lf 918833285130780700) (lf 2214780943) (lf 2214780943)) (node (lf 12685090993) (lf 9298276023513268551766) (lf 12685090993) (lf 12685090993)) (node (lf 9003074083391570215076) (lf 7010456380421731205134) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7969930276531855818784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3441023) (lf 14899724350) (lf 1204363)) (node (lf 12550758563) (lf 1116994973847191598) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1022425977131155478) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 6789122476433113088020) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 1116991672560844852) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 131953878499406) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 15235219512) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712114357) (lf 6789140491931134230550) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659603) (lf 1026938371845161046) (lf 5838659603) (lf 5838659603)) (node (lf 11511308765289616048152) (lf 9372081008709192351820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114603743) (lf 7969714092754625363980) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 999917874867535898) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 136351925075996) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 8560027918612425900046) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211601) (lf 8560118002699601379364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 122887) (lf 5637373959) (lf 14899773508) (lf 122887)) (node (lf 15906152589) (lf 8486529190285791756334) (lf 15906152589) (lf 15906152589)) (node (lf 12322920481182758551622) (lf 124809334964250) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 7010510426915794632724) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 126456320548966) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 1117010367815286870) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 124809335406672) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872496542763149099064) (lf 7674728322658879438870) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972959257) (lf 1144037459580928096) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 1144046255204073550) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 114358605185036) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490079) (lf 8560036935707285307424) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927599102173188) (lf 126450682937372) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 101164599672846) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 104464745218086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 810743599364210734) (lf 127557308317776) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1135009372759359540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 1022413883442593828) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 104463537258516) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 1135033562417823846) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297449857048) (lf 7010402336126691033100) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065690684) (lf 6936696432321592819738) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 102264984453258) (lf 1144040757645852677) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091061) (lf 1144040757645852756) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 8559955861018387841038) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 999902482107170848) (lf 3260721) (lf 3260721))) (node (node (lf 1384489) (lf 1117010363385823260) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1022408384407977998) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579047833768) (lf 999907978457432078) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309929) (lf 127555160834096) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 14765490236) (lf 548875)) (node (lf 15637881001) (lf 1144050653250650140) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 1022431474555158548) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 6125012668180596998164) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 918833289090400308) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 963882482926272588) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 1022425978875985968) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 999883789738131478) (lf 8389599349) (lf 8389599349))) (node (node (lf 46731190542357) (lf 139647037456462) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819161239) (lf 9298122895628379537484) (lf 12819161239) (lf 12819161239)) (node (lf 14966939803) (lf 6125012663782550487052) (lf 14966939803) (lf 14966939803)) (node (lf 3416479) (lf 7969849208440028119066) (lf 3416479) (lf 3416479))) (node (node (lf 4228079639) (lf 1026919677798285340) (lf 4228079639) (lf 4228079639)) (node (lf 855787295642878112) (lf 9298185957018279116896) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214782563847118798886) (lf 999883789201260558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 990910676015448096) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 98965106622469) (lf 990900782826569796) (lf 1597587)) (node (lf 11879669901) (lf 8265060175009817395246) (lf 11879669901) (lf 11879669901)) (node (lf 121510062301325) (lf 124809469149206) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 7969714097152671875092) (lf 1941709) (lf 1941709))) (node (node (lf 13758505101) (lf 112162669371468) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 117660227125332) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788950) (lf 1022425979815510078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135043461982748852) (lf 999895884366217238) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429659287) (lf 1135024762163740677) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 1135024762163740750) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 7674638245168773726220) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 14765211674) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 112155823800348) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 9298240003512342544486) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 990883187016384526) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391829) (lf 8560172045895129923620) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 114362497499206) (lf 1171591)) (node (lf 1062946280492531852) (lf 9371981913024715604014) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 96766955749396) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 131953878687856) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834773) (lf 1035951072080609376) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 124809335472216) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 990906277297782806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393367) (lf 1080989262411497479) (lf 12416393367) (lf 12416393367)) (node (lf 855786745484361882) (lf 1035945568885194836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890896033) (lf 127552744914956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 990888685782564896) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 139646433083420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1022424876948422668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 103363622961166) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473761) (lf 8560118009296671146032) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187973) (lf 918829990421299246) (lf 15571058792) (lf 1187973)) (node (lf 97318524510375) (lf 1026919677798547508) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 1022431475628900388) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 7969930269934786052116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 1080976069815566412) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1144046259230720112) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 78074720927756) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104597409980) (lf 990879889286758426) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 15944730714125) (lf 1144046255673950320) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1135043453861691476) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 6124994650483552600078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227961) (lf 999903581618815008) (lf 3227961) (lf 3227961))) (node (node (lf 7046766631) (lf 1080987063388209180) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022431474152505358) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 114358739402766) (lf 892971) (lf 892971)) (node (lf 3285391) (lf 104465953177656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 999907981678657598) (lf 1138821)) (node (lf 1342097980609806346) (lf 918836590242529326) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 7674539170375017906196) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 98961684070407) (lf 11476787339) (lf 11476787339)) (node (lf 1450159) (lf 1080976073238118476) (lf 1450159) (lf 1450159)) (node (lf 48933972369477) (lf 1044959919931719728) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 126452763508820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465954029718) (lf 8855464088253328293964) (lf 104465954029718) (lf 104465954029718)) (node (lf 120960373571738) (lf 7969687071156861091852) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211529) (lf 107762474844186) (lf 3211529) (lf 3211529))) (node (node (lf 1288063580436119566) (lf 112162668904476) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 104465954111648) (lf 9371981940512506298464) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407143297191) (lf 7010483402019495477262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440973) (lf 14765260832) (lf 3440973) (lf 3440973)))) (node (node (node (lf 172037) (lf 98965106622492) (lf 990906280384790596) (lf 172037)) (node (lf 12685025445) (lf 1144009971320078382) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898132676) (lf 1022407285701640218) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 6789140490831622602772) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 12483354708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 131953878499412) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 15235317828) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 999900282412793878) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1144031961552699399) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 1035953265466703950) (lf 12416622745) (lf 12416622745)) (node (lf 193520556769312) (lf 990895281510252556) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326229) (lf 6789140497428692369440) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 1080976068271767580) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 9298276037806919712880) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 990888684574605326) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 6789194543922755797030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 335879) (lf 136347495137287) (lf 14899789894) (lf 335879)) (node (lf 1433647) (lf 9372080992216517935150) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 1022425977802244128) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 101165002326036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 138550948454524) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1144037463137697888) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 15235530972) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121530463204868280) (lf 118757322850326) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 1080987063388209236) (lf 12685107381) (lf 12685107381)) (node (lf 1013431976714698912) (lf 6051198666989325418510) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162407) (lf 7305739403486046912544) (lf 3162407) (lf 3162407))) (node (node (lf 10847144904496058220550) (lf 126450682986524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035937878814244998) (lf 124809334849548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 999903580410855438) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 999903582692556848) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 963865986829303854) (lf 1253521) (lf 1253521)) (node (lf 131403519221927) (lf 9150548929844295155764) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579089) (lf 1022413883576811558) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 118757188632596) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 9060384846) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 112155823816780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 6124985642184786214924) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 6789149501329412243482) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477269) (lf 1144050653720461432) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325167) (lf 8855464093750886432854) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 7305586271203111387150) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309885) (lf 990899680899006496) (lf 3309885) (lf 3309885))) (node (node (lf 3825606697) (lf 1080989262411497500) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1044959917650018318) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 122060555796494) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457393) (lf 14899675192) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 999906882032795708) (lf 548869)) (node (lf 12416524455) (lf 1117019159478976540) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022407285298987028) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 5903633724897170210836) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 1080959577006932014) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 8855473082258443518004) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080978823225868432) (lf 936839988602601510) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 126452763508814) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 1144026463994495052) (lf 12416606359) (lf 12416606359)) (node (lf 1117015867454455960) (lf 7969660049559096819724) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14093884496544902529086) (lf 96767358402586) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813719) (lf 1135002771930857500) (lf 2214813719) (lf 2214813719)) (node (lf 12819308721) (lf 9150666042126304673878) (lf 12819308721) (lf 12819308721)) (node (lf 9003074085041039229092) (lf 5903651735997144842254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 990900780410650656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3359103) (lf 118760007204926) (lf 1204359)) (node (lf 11745452195) (lf 1026922981299617838) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 1022407285433204758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 6051252713483388846100) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 123157785346126) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623764) (lf 1022435875017654328) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 990879889018322966) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966046916740) (lf 138547391594580) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405154423310975000) (lf 9150666036628746534988) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139103322218701) (lf 6493974566855176880140) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178765) (lf 990906277566218266) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 125356808634396) (lf 6509830173) (lf 6509830173)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 87970459942926) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440975) (lf 6789194542823244169252) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 112159246352412) (lf 8560262135479863541828) (lf 1351813)) (node (lf 15906250893) (lf 9371909855430677545006) (lf 15906250893) (lf 15906250893)) (node (lf 8707854109071898083468) (lf 1022425977399590938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 90169885884436) (lf 8523735119) (lf 8523735119))) (node (node (lf 95667109314694) (lf 125356808904804) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466515) (lf 1026938375267713110) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 1044959921408114758) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 999903580947726358) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 1080987064931844192) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 1144040757645852750) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025212113) (lf 104463000387596) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 6494001599448057430048) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 117653516173340) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1022401787203895308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 7674674275065304383502) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211609) (lf 101166210285606) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598057) (lf 139646432673797) (lf 122060556337232) (lf 598057)) (node (lf 34637904994319) (lf 1035930180957028404) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1044959918857977888) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 103364025614356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 112159112200268) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 1144039662160953444) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 1859806) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065756268) (lf 6125039693076896153626) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 1135033558256893957) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 1080990361923141716) (lf 1548469) (lf 1548469)) (node (lf 1876195) (lf 7305577264003856629774) (lf 1876195) (lf 1876195)) (node (lf 3178801) (lf 8560118000500578123808) (lf 3178801) (lf 3178801))) (node (node (lf 15503515811) (lf 1026938369496236060) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 1022399588314824718) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063144) (lf 999906878945787918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408231) (lf 118759067680816) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 114361826410556) (lf 548871)) (node (lf 15637749925) (lf 1135039055815114780) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1022420479438716948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859755) (lf 7969669061156398088212) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 1144009971790233646) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 9372026952319524274228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 15235072038) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 138547525812302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 8486466156383682871372) (lf 12819259559) (lf 12819259559)) (node (lf 14832787611) (lf 7674521151578461880332) (lf 14832787611) (lf 14832787611)) (node (lf 17114579134) (lf 990895282449776666) (lf 17114579134) (lf 17114579134))) (node (node (lf 4228128791) (lf 98961281417244) (lf 4228128791) (lf 4228128791)) (node (lf 12685090977) (lf 9372081014206750490710) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 7674539167076483022862) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 990906277968871456) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3473791) (lf 127556100358206) (lf 1335435)) (node (lf 12550758539) (lf 1135009372356706350) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1022431474689376278) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941733) (lf 6936696429023057936404) (lf 1941733) (lf 1941733))) (node (node (lf 9887797112474236461060) (lf 1116991671687872519) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450129) (lf 136351925076046) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 124809335242812) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 6936714444521079078934) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777027746147745798) (lf 1035945571099918422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515701) (lf 117653516222542) (lf 1515701) (lf 1515701)) (node (lf 140202833862871) (lf 990879888347234316) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 118757591285786) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164750401552) (lf 138550948364316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1613893) (lf 9372026978707803340900) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 90169483231246) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244369) (lf 7010609514903689986084) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 9060384796) (lf 127556503011396) (lf 188423)) (node (lf 15906349197) (lf 8855464071760653877294) (lf 15906349197) (lf 15906349197)) (node (lf 100949364581849158054887438) (lf 1044959918455324698) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 7010555462912068419604) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 131953878499333) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286643) (lf 1135024766324801622) (lf 33538930286643) (lf 33538930286643)) (node (lf 972895731106496662) (lf 124809469624400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238745) (lf 107762206408726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844221098) (lf 1135043453861691470) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025113761) (lf 118756651761676) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 91270202834976) (lf 3211553) (lf 3211553))) (node (node (lf 15369281699) (lf 131948912164892) (lf 15369281699) (lf 15369281699)) (node (lf 47834057990211) (lf 1022418279878557708) (lf 47834057990211) (lf 47834057990211)) (node (lf 132506789404873) (lf 990895281644470286) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 114360350015526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253511) (lf 810743599498428462) (lf 14765719640) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 1144016572014116916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553310987325458780586000) (lf 1022418281489170468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 990899680093700116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027071633) (lf 1035940073407561804) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 1144040761672581222) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 7674485122781442850828) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 7010483408616565243930) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18143888236565) (lf 1144040757645852679) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1117024657037197396) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 103364830920736) (lf 3309873) (lf 3309873))) (node (node (lf 2751782949) (lf 1135024762163740700) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1022413881966198798) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052578913616040) (lf 108861181181966) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359083) (lf 7010609525898806263864) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 14899707964) (lf 286739)) (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1022435872601735188) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 6493947549655459119124) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 98964972617780) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227842846736) (lf 1008918479200059468) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134419) (lf 1022431476434206768) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 8559982887014198624278) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 123154362794068) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954128038) (lf 9371909871923351961676) (lf 104465954128038) (lf 104465954128038)) (node (lf 122060556353738) (lf 6493947545257412608012) (lf 122060556353738) (lf 122060556353738)) (node (lf 3514795) (lf 999903581216161818) (lf 3514795) (lf 3514795))) (node (node (lf 4228079631) (lf 1080962874132037660) (lf 4228079631) (lf 4228079631)) (node (lf 104466222612656) (lf 8855473106447699329120) (lf 104466222612656) (lf 104466222612656)) (node (lf 131407277777095) (lf 84671925010446) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 999917875270189088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 95666437472284) (lf 999907982081310788) (lf 1597603)) (node (lf 12684976293) (lf 8412634127599762243630) (lf 12684976293) (lf 12684976293)) (node (lf 130306960629957) (lf 1044959918186889238) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 990879888884105236) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 112162669387852) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 123157785346132) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 936853182742134846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 96767089967126) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429642899) (lf 1135024762768031830) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 1144031961552699470) (lf 2039993) (lf 2039993)) (node (lf 53332287299617) (lf 96766418878476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 14899429402) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 963882476215304220) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 9372026979807314968678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500754985) (lf 8560036925811680657422) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 14765293604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 131950321729564) (lf 999917877820325958) (lf 1237127)) (node (lf 1062952877965000844) (lf 9150666020136072118318) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6936804515414115024916) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 136351925182584) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1080987068354396256) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 124809469689944) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905574121688) (lf 999913476552523798) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14563877015) (lf 1080989263955099748) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 1080981565829988436) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 5534689832924518449166) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 999895885037305888) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 117653516222492) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022425976460066828) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 7231979438893234110478) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490145) (lf 101166881374256) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 95666437734446) (lf 15571075176) (lf 1253509)) (node (lf 97318524510351) (lf 1116991671688134708) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1022435873675477028) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 990906277163565076) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 1117004866700378188) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1135043458022473848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 5682263784414951669772) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104597278908) (lf 999887088541499418) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 33537051025429) (lf 1144046255204073479) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 1144052852273938516) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 6493929531958414721038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 104464342564896) (lf 3277113) (lf 3277113))) (node (node (lf 3288670245) (lf 1135030259721961500) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022435872199081998) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 990910674807488526) (lf 909411) (lf 909411)) (node (lf 3375473) (lf 107764488110136) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 999913479236878398) (lf 1204357)) (node (lf 1433771) (lf 102266258964526) (lf 1433771) (lf 1433771)) (node (lf 42336231399437) (lf 9932922900) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7969687075554907602964) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 963869285229969460) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 1117004870257147980) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 15235153968) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 7010483406417541988374) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840616371656237060) (lf 126452897726548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 104465551376534) (lf 8855473095452583051340) (lf 104465551376534) (lf 104465551376534)) (node (lf 122059885199514) (lf 990876589812301836) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227913) (lf 7969885237237047148570) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580436086798) (lf 12482887708) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 103366442483872) (lf 9150666047623862812768) (lf 103366442483872) (lf 103366442483872)) (node (lf 1071984270166999238) (lf 7674566188674247294990) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457357) (lf 14899478560) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 12482478085) (lf 999913479639531588) (lf 303109)) (node (lf 11879620749) (lf 1026916379263664174) (lf 11879620749) (lf 11879620749)) (node (lf 8117504253868195217548) (lf 1022408385213284378) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 7010501419716539875348) (lf 7584210991) (lf 7584210991))) (node (node (lf 96216999387275) (lf 117660227510358) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170915) (lf 136351925076052) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1022431477910601798) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 101165136543766) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1144031962157006934) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 1144039658134208590) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 999902480764993548) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162391) (lf 6936714450018637217824) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1117004865827602460) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9372081028500401651824) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 999895883829346318) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408215) (lf 990888686185218086) (lf 3408215) (lf 3408215)))) (node (node (node (lf 204817) (lf 136348502523932) (lf 127556637229126) (lf 204817)) (node (lf 26941189349415) (lf 918836590645182516) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412361) (lf 1022431475360464928) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 7010609506107596963860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 139650460065918) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 1035953271103864932) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 127558584336488) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904768684216) (lf 122060555862038) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12416458905) (lf 1144039658604183652) (lf 12416458905) (lf 12416458905)) (node (lf 1548475) (lf 1144037459110920276) (lf 1548475) (lf 1548475)) (node (lf 1013431976446263456) (lf 6124985643284297842702) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 7674674284960909033504) (lf 3309863) (lf 3309863))) (node (node (lf 11745435815) (lf 131948912214044) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 124809469067276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 8560145012202737745934) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424613) (lf 104465416306736) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 1008901982968873006) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 9298167918430513791028) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353737) (lf 1022418281623388198) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 1044956069761974292) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 117656804573262) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1035940071326990412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 6493920523659648335884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 91269800181786) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477261) (lf 1144050653250650119) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325103) (lf 9150611998930776129622) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 7674521152677973508110) (lf 134705812644005) (lf 134705812644005)) (node (lf 3350935) (lf 999906880153747488) (lf 3350935) (lf 3350935))) (node (node (lf 7046832169) (lf 1117018059967332380) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 15234875406) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 14765113358) (lf 1958125) (lf 1958125)) (node (lf 3482023) (lf 990896384243122236) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 8560172059089269456956) (lf 90119)) (node (lf 15637749927) (lf 1135033558256893980) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022408384810631188) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 6789077440436839301140) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 1116988374025961518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 9150620987438333214772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653840) (lf 1022431475763118118) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007219) (lf 6493947550754970746902) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 126452897726542) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 963882476215369804) (lf 12819308711) (lf 12819308711)) (node (lf 14967087315) (lf 990873291277369356) (lf 14967087315) (lf 14967087315)) (node (lf 140203773386943) (lf 6936804518712649908250) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214813711) (lf 1144009971319816220) (lf 2214813711) (lf 2214813711)) (node (lf 12819308705) (lf 9298239994716249522262) (lf 12819308705) (lf 12819308705)) (node (lf 8707908163813707907236) (lf 6493947546356924235790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260741) (lf 999907979665391648) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 3383707) (lf 122060556189758) (lf 1335431)) (node (lf 12550791339) (lf 1035930180554375214) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1022408384944848918) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974509) (lf 6125039689778361270292) (lf 1974509) (lf 1974509))) (node (node (lf 9887580933094851559428) (lf 1080962875541815348) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132503030849681) (lf 125356808634446) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974708232082422267924) (lf 124809469427768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980582645) (lf 999887088273063958) (lf 16980582645) (lf 16980582645))) (node (node (lf 98966248267908) (lf 139646903238740) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 9372026965513663807564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295948) (lf 6936696424625011425292) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195149) (lf 999913476820959258) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 126456320278556) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7305649321597894688782) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 8560081973902582349860) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 9060335644) (lf 118760409858116) (lf 1613957)) (node (lf 12684927117) (lf 9298167915131978907694) (lf 12684927117) (lf 12684927117)) (node (lf 44535523106831) (lf 1022431474957811738) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 6494001592850987663380) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 125356808921188) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1035945574522470486) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 15235334214) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 8560145016600784257046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 1135030260326170720) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 1117024657037197390) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212065) (lf 8560172032700990390284) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 6789149504627947126816) (lf 3490077) (lf 3490077))) (node (node (lf 10773132748219717271556) (lf 123151745400860) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026932878448541828) (lf 1022405085738827788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 999900281875922958) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 103365233573926) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238684) (lf 14765654096) (lf 79791760605869320014184452)) (node (lf 25841409253391) (lf 1080966177230815284) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 15235022880) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856721) (lf 990896381558767636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 963882479503720524) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1080990366889279590) (lf 103916265447573) (lf 103916265447573)) (node (lf 103971162662587912732344344) (lf 15571116136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 6493974574551758274586) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 1117019159478976596) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 7674512145478718750734) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 101165807632416) (lf 3211569) (lf 3211569))) (node (node (lf 15503581351) (lf 1035945568885194780) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 1022401787338113038) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 107761669537806) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424615) (lf 14765391920) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 999917877149237308) (lf 155659)) (node (lf 12416589993) (lf 1144046255204073500) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1022425976996937748) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 82473304375316) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 1144009971924451374) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 112162668920908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933443) (lf 1022418282294476848) (lf 5704933443) (lf 5704933443)) (node (lf 134155586912434) (lf 7969687076654419230742) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1220629) (lf 139646903238734) (lf 1220629) (lf 1220629)) (node (lf 12819259543) (lf 8855401037858544992332) (lf 12819259543) (lf 12819259543)) (node (lf 14832722075) (lf 82472767504396) (lf 14832722075) (lf 14832722075)) (node (lf 140203706269886) (lf 999902481704517658) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128783) (lf 98961684070428) (lf 4228128783) (lf 4228128783)) (node (lf 12685025441) (lf 8486529217773582450784) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 7969687072256372719630) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 999913477223612448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3506559) (lf 7674737355146901635140) (lf 1597579)) (node (lf 11879669925) (lf 1144016571611463726) (lf 11879669925) (lf 11879669925)) (node (lf 114912724033677) (lf 1022435872735952918) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 7305631310497920057364) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731940491) (lf 1135006071070359604) (lf 9731940491) (lf 9731940491)) (node (lf 1974449) (lf 138550948364366) (lf 1974449) (lf 1974449)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 6789149499130388987926) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 1080981567373705302) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 136347495596110) (lf 16711622837) (lf 16711622837)) (node (lf 17114587351) (lf 999887087601975308) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 122060555894810) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 139650460008476) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 9372063007504822370404) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 7305658328797149446158) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 103365099356196) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 117656804573212) (lf 990906280519008326) (lf 319495)) (node (lf 846773498378748044) (lf 9371972905825460846638) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12322920481182758551566) (lf 15234973722) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194287) (lf 7969786154746709934100) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 131953878671472) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 1144031965579558998) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917878962077846) (lf 1044959922079203408) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905641238713) (lf 990900779739562006) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 1035953267681312868) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844155546) (lf 1144052852273938510) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890961617) (lf 14765096972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 6789194540624220913696) (lf 3244321) (lf 3244321))) (node (node (lf 15369314469) (lf 136347495546908) (lf 15369314469) (lf 15369314469)) (node (lf 56630687948871) (lf 1022420478901846028) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 999902480899211278) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408225) (lf 14765309990) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 102266259415086) (lf 14899937368) (lf 1384583)) (node (lf 91277957943850287122137102) (lf 1144013269854961716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298454544) (lf 1022421580024102948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 8560172037099036901396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027202705) (lf 1035940073541779532) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 1117024661466447984) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930391) (lf 990869992742436876) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664527069) (lf 7674566195271317061658) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888236557) (lf 1144040758250029158) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 1135039055815114836) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 5682272792713718054926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7969849211738563002400) (lf 3522869) (lf 3522869))) (node (node (lf 3288670247) (lf 1144031961552699420) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022425976594284558) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 990906276760911886) (lf 909421) (lf 909421)) (node (lf 3391851) (lf 103366441533496) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 127555966140476) (lf 548883)) (node (lf 3154468899) (lf 837768498414780462) (lf 3154468899) (lf 3154468899)) (node (lf 1663171) (lf 124809334915092) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 6789095454835348815892) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 98965106835508) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1026932877709574220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 1022435874480783408) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 84672461881366) (lf 8121131093) (lf 8121131093))) (node (node (lf 83417800140907063963435012) (lf 125353251864660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954128022) (lf 9150593979034708475980) (lf 104465954128022) (lf 104465954128022)) (node (lf 122060556353690) (lf 6789095450437302304780) (lf 122060556353690) (lf 122060556353690)) (node (lf 3383707) (lf 8560145018799807512602) (lf 3383707) (lf 3383707))) (node (node (lf 4228046863) (lf 1135006070465789980) (lf 4228046863) (lf 4228046863)) (node (lf 104466222612640) (lf 9150621011627589025888) (lf 104466222612640) (lf 104466222612640)) (node (lf 131407277777063) (lf 6493974567954688507918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 118757993938976) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 95666571690012) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 11476967565) (lf 9150503890549486485550) (lf 11476967565) (lf 11476967565)) (node (lf 121509793800333) (lf 15234940950) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 999887088138846228) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 12483354702) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 125356808634452) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 120959030550590) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1135024762163740679) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 1117015860944044110) (lf 16711622825) (lf 16711622825)) (node (lf 193520556769360) (lf 6936804511016068513804) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 127553684439066) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 1008918473160097820) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 9372063008604333998182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 91268994875406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473749) (lf 14899511332) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 131950455947292) (lf 122060556255302) (lf 1368199)) (node (lf 1062952877562298508) (lf 9372026949020989390894) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 53331750412365) (lf 1022418281220735008) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788341934) (lf 7010591491709087449108) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288604689) (lf 136351925198968) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 1117015865373425760) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106603593) (lf 1044959922616074328) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905574121656) (lf 114359276273686) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10805780629) (lf 1117018060839911524) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 1117010363385823316) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764496) (lf 5682263785514463297550) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 96767761055776) (lf 3227941) (lf 3227941))) (node (node (lf 56628003282983) (lf 123151745450012) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1022431474018287628) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 7969849201842958352398) (lf 132506789388489) (lf 132506789388489)) (node (lf 3514795) (lf 103365904662576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 95666571952174) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 1144013269855010868) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 1044959919126413348) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 114359142055956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1144050657277231224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 5903624713299868942348) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104060407996) (lf 87971265249306) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 33537051025421) (lf 1135043454465704056) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 9298167937122211463254) (lf 1564847) (lf 1564847)) (node (lf 134706081112293) (lf 6789077437138304417806) (lf 134706081112293) (lf 134706081112293)) (node (lf 3309881) (lf 7305793446681575456800) (lf 3309881) (lf 3309881))) (node (node (lf 3825541157) (lf 1144037459110920220) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 124809334865934) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 999917874062229518) (lf 909387) (lf 909387)) (node (lf 3408241) (lf 114361557975096) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 114361960628286) (lf 1335429)) (node (lf 1400995) (lf 102266259013678) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 15234924564) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 990876590349172756) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 1008905281503756340) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 1135019268766662732) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 1022425979412856888) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 7305631311597431685142) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 131950321729620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 9150621000632472748108) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 999883789067042828) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 999907979262738458) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 12482936860) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 1071984270166999206) (lf 7969714093854136991758) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490125) (lf 127554087092256) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 12483338268) (lf 8560226106682844512324) (lf 565253)) (node (lf 15906250917) (lf 1116988373153251374) (lf 15906250917) (lf 15906250917)) (node (lf 8707800064226900869260) (lf 1022413882771505178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 7231862348601457147924) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 117660227526742) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 138550948364372) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022435875957178438) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 103364159832086) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 1026943869403299936) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 1080990361923141710) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401054597152) (lf 103363488743436) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 7305649331493499338784) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1135019264605519900) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1022395190134030348) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 8560081961807954444302) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424599) (lf 8560081975002093977638) (lf 3424599) (lf 3424599)))) (node (node (node (lf 335889) (lf 138547391594524) (lf 999917878491414608) (lf 335889)) (node (lf 26941189349391) (lf 102266661617716) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 1022435873407041568) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 990895282047123476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 139650460008455) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1080989267377651812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 1802339) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 14765178902) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 1144039658738401380) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 1035953265466703956) (lf 16980091067) (lf 16980091067)) (node (lf 1013430876934635680) (lf 6493920524759159963662) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162411) (lf 7969822190140798730272) (lf 3162411) (lf 3162411))) (node (node (lf 15503532199) (lf 136347495596060) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 1044959917515800588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803273) (lf 104463134605326) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457381) (lf 107763951239216) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 1026916381478387758) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 8486529193584326639668) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353681) (lf 1022421580158320678) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 14765162516) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 123154362794062) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1080976068271784012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570648) (lf 6789068428839538032652) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529086) (lf 7969786158045244817434) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 1144052852743716988) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341497) (lf 9371972927815693402198) (lf 12819341497) (lf 12819341497)) (node (lf 128108474179749) (lf 990874390923231246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 107762877497376) (lf 3547567) (lf 3547567))) (node (node (lf 7046897705) (lf 1135032458745249820) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1022399588717477908) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 14899331086) (lf 1941731) (lf 1941731)) (node (lf 3506545) (lf 999903583497863228) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p31043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc7754d1982da05e468c51138dbe444c373517d893e45f28d4c2a506ee0cd41cd51a78082011414e821d04a54636355918ca3270abc8c951a58c1219ca8c6c043008a0ae48c651a383da322a8bcd17900cd468603391790159467e19a837106294676326870aa337192c2cf519989de1b528cbc64f054a19ba8cac3350dad463e2b2918ea32701040228253044223628c8c2af0cdd463e35485d50b051f7e3fe87dea31b0cd417d515b8c7e164238ec8050e3a019a237c46f22b6019a8afc06722be071a8c5c2ff0631462634d861b0ac20bec17c81c506aa15cc37391878fba203440e518584ee07a28b3d16922ce1b6239ec8130e79460e27c8086a2cf05748b35181895e23f28bed17d023245fe3e28733902a1cca8bec3ef09d545ee03380a722f31c9c38d47c78f8e20148bbc74f035945d63b98768a2e713e48b8c47f010d45be02a80570639200e40688030d0145b640287c68e5f204c397516b866a1b623e0c6bf09621f042c847ab8f561c9e40a8726a2d3057c8b3c0eb010d459602a80570631458e0768086a2c30eb4250515f8eaa1c6a8aec4eb0e3f019c38f87c8a2b71c7440287aca2b30ac40434757900a1d5a4afc95d12be021a8abc0e3010d45560b08086a2a70ad41598086a2a30a748a7c64f0515453618e83150206054c09b514ba26a146c3088499092e088c10f8036a293069429e51478ca21c2a3dfc80d0f7d45163eb87a8a2870584107914181de021a3f4c7fd0fd144fe32f8291050d44f640d87cea277205c3d0c8270f4144e635d863f0df944de07080c0a26b182c344851aa267089c84a5131879e1642897c6230de544b62028086a25708841608350a25311542d3866ca24f1c7c03351258e9e1dce4028772a24702e46ff47778f961dda890c5990bd1447e312866ca23b0e2c18a511b8c721bf23f8c64f0ce517ee3f885faa217193438446eb8dbe1baa164c68d058e0b24885851c8e271c4c40c5119844e184288bd1090c211c0e3708702a22b01fc04181b28fab191438147158e2a1f5227fc4d5096513ee27d808309fd1b9637086e52227437c37fc6e10d7618fc37f46ed8c3e1a743765111840e08042c247ed8ace15ac0f447178e2e1fb42fd510f8c4e3de4128829d03d1443605081672217105c01b4a5185822942884c415082200da883c5a90b2544163f3882aa20715a42b58036a12b0dc484a51018d7a1bf287fc81f0f3b1ff43ce50fd8a4a18bc37b4b3f86e208841ae8b3ea1f7197c87cc81910361fda87bd07d0fe9430631990c0a1eb18e4879c6e10dfd43c640b88258e2e209437e50ef9eea39ac0bc8d44a1bf437c41247e7901a1f9a3f7c7ef0bf543b61b490a68f831fa43fe87c0a1d70abc12850e98be617e4330825f089d439e24684b0a1cb185c871c6df0dc94386370836f0e091bf637086fca1bf209c40b47618ffa1d8286ec0c5018600ac03d8136a1b70cd436d50d98652019c3ba871f8fe61c7a86bc2c50d1e041c18b50d587460f6a13dc0570b2e09ec0f442ff808a08040dd81d285eb0bd434382fea1a7124428b50d1820203fc34750cf85760d32866c2b9062d432e02186ab024d432634684c8a18f15343394f8389721a3a7c0cf811f060f9c7c54f8187d20fcc7c050c58ace166c30850c380ae087410f81e89ef3080c10082509eef3ddc1f383e51ef13dde7c083ed1eed0e9e1d383d8a1830884308411f81fa047a85fc5130c2142f607e8159023d42ee10e86332173104c30850b787f6122285ac05907fe021a859cf9f0cb63e42858c3851ead42be05a863304a142b61a1816a8eab20543aa40018026001c000806707a21c643c5c8130f1542ae2398086a15319541bd870aa14f18a435686f2a14b0cfc1a08086a1470cd41bb8396a1431024043509f81f6049284ec07b09f9426e248851d082e0f6a243cbb10a6d1206240807f090d41e683c851ca133115c29e5097844242561ae834ea127135429b50918aca160a847c4130a35423631784130df21a1428d508988061b52840c2c10d1d2ec683e87cc94a30dc41a64349a1022ec45da8a5106922ecc35390858c621bca1a4cae70dc242348418349102e1c5c41287030c8e42221a4c6e1210a0d24374869d16c90d26848908f0d362e943168348a12308841a8508f8dc21b94309861b06922e92842c2bb150a1a7c37483571405420e1108b3f85820d32528cbb50dc20d5459f836d06de294457382c1044e0d7c1ad83531766280c5428165034a420c41087150e8e421259fcbb50dc22b9c59f8717102e0d7c5d9908386aa1ba434f836115092cfe4128bb50dc21c0c3228b3ea1032ed45739083210242361b6836f14a2422e1608227069942065da86b50dc24202841d08306be2eca844c37d14a1421e22b8536a1031c0441287170f9a4202841cbb50d6a1b84841881710421c5c38a88250e8e1bf4380864706da2944573822705820d341a9835506b605945428a03034a42160c0811516c9420e3498bb50dc21b9437486130c362e94573835504420d2484183508693088484283550692280c1ab8a850d620744128838505ed42161aa834d21070aec5018357150942065b28a0309be069429d47ef90361fba83fc3a307f21aa41e2507d904e209283dc715105d41e624b8499006d41de2b3865303ce16922f2c3a707c1178e2f180850bc9) (ReplayFast.packedGroup 6 0x111c6d2523b8eb60eda91cc49f1d0148de1ab91baa46b1a748fc5233876a1df4033523189b212c2917c6290d5a1bc2916c45707664102915c80d0d8a48a63dd88068bb71c4c3de45838bb6160a905c6292415489e04c80bea3bf1a9c8ef840b0db148963898808a44706c485252218d2a16ac363521f8ebe1c8290ec1590245486e04c80c4a4333e7c7cb86c31ecd0a5e390875f052d485e2d591738c3a45ca90ac1d105ed484e8749074a4230ecc824520f8d560be2906c12d0e7a1c62905c6ad2121482631786f0a40f026489b520581320302901c10302d5480635f882d240220aa151c2a3053e021a900c7e90f7e200425885a709a61b728ffc37b0caa1c3a8fec57123f712843dc87e0a3f3187c87151f78c5e148c37851f589b241ba8f9c0e3018547c626e906ea3df03b40d951ed8e2a14da8f5c54f0a2947a628f8514a3cf36940c68d82a3cb07ec86c51df8d4e1b5a8e6c2110bcd470615682a9010d46de34b84df0d894686390875f0531467e29484910a29462610891858d52179a8b9c3b30ae1456e26e86c4a263062c7ce510f81c2030a874cffb0d8641ba86ec5ab0d89006600c8718a1631364362446f80a211ba857c039234142b636f9188a1371924874501d80a6477a68cc5652399209e162901c8f83158c3e0481b88fa45ca40ac057221d204e02090ae8b0715942c1480d8d7e44c2405c05921351ea62b187a8900b05ec68c48018ac6456a3fec62723811fee31391b68fe7015c8c247eb8582467a3f1c05521b91f761c390b08fb7024c85645718ac215c208bc03b022d16462b18590839300f40e441c7807a071a1dbc03f076d0ed601f83b4877300fc1dc40ab807202aa053c039014d02a601c80a8815b00e4056412d809a04b208dc03b023502ee02580ba83b7013c0ed41d9809e076208ec03b02390eee01f83ba839700f40e54119807604621e9c05107a50f4602883d08e031b8438045938ac6164a3ccc81b0f311ece40d87b28faf206c3ed4681904e1a023ddc8270fc51e4641387ba8e93209c3a447878fe61e1a395c7f30e551dae3f9876a8f1f1fcc3c84785900a1e1239ac8050e691dfe402878e8edf1dfc3b747b98fae1ee23cfc7d70f3d1d2e3eb874a8e8f1f5c3a345fb8ffa17ea3e5c7fd0ff51ed6406880a8f5f20343da4789901a1f723bec77d0f111e563be87ae8f071df43ca477b8f961faa3b6c7cb0ef51d7e3e5876c8ebb1f2c3ae47598f961d623adc8150f05086e409821a8033204c00c472390261d6a340c8010d01086e3af821a80cf1c8c03347218e42019a38dc71b00cd1c6638c8066a3c70ecc30e86a1084a029412b81c50ae9441e31b8563220d1f5637087d48ae715842b945758ac215d28eac05323a946d62b491b4a26f014c89b519b8ace466a8a8c21d22a109ee101827aa223159488850d580b243528f0c64522010e9e02c83a6a17b010c85e411f8086047a0f4c05703d10f7602c83dc87c301641f043db80b20f6a1ecc05907b10f7e02c83de8bcb01642f2508d8a46423205ac0410169070e2b581c2875715a41d5412580860492090c0430241031602980c48b4b159c2d2509f8086427a09bc055026d030e02980c2817f014c05f40c180a60302091c0430245049e02181268b0b15942c245898aca16222d1c5670b4516862b385a08b3f159c2cf459d8ace16720e9c04503a50f0e02383c28783011c1e043c7808e0f1a1e2c04707890f2602383c88b0f15942c3458b8aca162a8ebc05323ad463e310918ea34f189c8d347ed80ae1fb283fc04720fd1c4605c83cf1bd90066388801888df036c1f3846ea3bf02fc04d809d0c213bf677e8f4d030e36da8eece01030e3cda7f5cfeb1fca1b0c7ea51db87ba15a41d4868ea0f71a3c086907a8927124c24a8036a3b33db48068535202141ee306907aa2fb051c01f917ca0f7182c05191028f5318fc2c947058dc21914227870520f61ea28ebc0e323ab027406051d380a6015c1444efb8ace079c77d51d18d52175436a51cf80b2133a8e6c56b0c1a074c12951cb881e115c2274b818d761af45c050899bbe098c7e545838d5242242c151c99cb605b478551c78d0a1b628e2d1830abd46d61fe84030755460e27b9182a32705b40bc8d1ca29b05540a986d8a27b13d4266501da2de00c408181e906390cde8b7831d062a45340998337010d21f66ed901d088e406a373cef31d4a06446d04069a34e463403488912326470c8da8069008e463c462861b0d3e1b7c020804500ee47141578253066a46ac30490c3073619cc18a819f08aa1a1c36c84d30aaa21f43738541103344f440c51c580d247148ce836f11b9471630d919d00d2237415791ab0d3e01a48e251b5a326470c8da51c58dca23228e1c041008a0d548e0c2af04b146fe0a290d8a36b01a48da889106da01a415791ab008e463c46288c90c361a7c88951b586f22372034c06900ee007c03c8021236946f634d861b23771b7c37351b98ace3bea8dbc2af0442094a8dac33505820dc48cf83170fda07a42e5864b0dba167426083d8a3673ebc73282d91fdd3b960b98c389c4f3b9c71481731a491ba636f86e89a473b9469181731c4d3bee2e5919a9c933bec724816d1e8d08c61188610a3630754148826aa35f38e48d6cd3102e63bda8d5c5cb1dd7192c33747a78ffa1e9a693cd191a4e)) (q (ReplayFast.packedGroup 6 0x4f868f69380a57b19d40e292bca7bf4f7c36e84f709f219de8a986758cee17f433a53df88fe152423e90a50db9203631284770cd9158e2b1880ca7bb054409b53dba1c64f6691286c4a7af14bc38753d58d4e47da915c63b0ac616bc91553d38f76205a9e8c81f0f961972164c51d08320b229e7c49109914f3687891baa7874f0c40b51778e3a45da9e5c5a70cb94f262db86c4a4cb185c9325239a09648e483745db8bb612ca9e3c379228d4f162e59194a78741f489c53c18d6207449dfc36505ed4ef629490d2a77707a418a5215a42a15ca9dcc52923d11d9e0698295014e1c9c3b353b7a42a1b129dac6c5245216429d9c369276318c437b53af8d8e4eb63da87f8a757192c33653a98d8612829d3c52d24b14e9697d90f2a7470e4436c53a18ae210843f0c79f0fc10b461688680a73f14ac384539d880a0f229cdc5c70db54e661e791e1105a1e9c225539786f21c2a9cac62f256d4e4e2d382910cbd4e461288257055a02d251eca3d10594e3e29484c8a71b074431682508faf1f5c3fb530da61a20aa9c5c5b70ae6485436353898b6e15c290ac7d71011286650c8617270228fc34990e29433286430b9381143d28f63e5865e9433185c9c086eb21c61a4434d869f147a286415d8355067a48529c3c12921994e1619790cca7072ec437e52938c5a4a4a87bd0f70cb94e0634e90e2a6ff0d245ca537da6f2055409b84bb061e124a9bdc5e100d2021a9bcc105020e124e366868e826300c4015813109254dde8688722a6eb0b640e35373820e041434753718ca60a1a9b7c49f26db03d408d536b8bfa181c21f44458b4a179a21ec4450c0210f221cc439085618429b4c117064a1ddc39c536787ca0e8408c934b07691c8e0ab812083b31c8c0ec825b017d4d9628280810b4a17aa9b1c031005a05aa9b0c17902314d7e07b816d02311f1e032806300be1f1c273535d8d62162a3a2c7830e894d6e24f83a107694d66328870ea6af14d48375355876a1cb63be872ca6a710cc245535181d212229a7c3ff07bd4d362fe860708814d2e3be873aa693196c83a50fb810a01f4244426f8b520eda135c6d30bd5086630b90fa842f0fac38e401987ea196c135826f042e08640678018a68f194c0f3859ea68b18c435786f8a68707dc01e804d027e449a9a0c1090d1d4cfe15c868ea67b06fc0e9533b8a9e13f299cc57d03a54cde2bf85eca66b045c00780a6a66712b427e533181fa0482997c3050d1d4cb6188868ea65715fc1e25329885a0f02993c0f702e60462992c4c707b14c8e04980b4a6431d6439c531f8c5a184411b8584a63b0b1401b531b8122037406053198d160c6298bc095262b03a405a53138412074a87dd0fb21c544b6023912c802f449c03387410f0604b400b83d0a62315fc1e4530f8922132a986c7b50d8d4c2e2f790f2a613461c2b85307819a032c7a8530581b2033c6cb5303807600fc01e8e3ea6030fcc66752ff997e32242c78cd6a4971d6439044938926132a882c69f2495200635d86ff220a200297ec3c5087d4bee3da882aa5f306d40e352f7878a10ea97ac69b0dc94bce38192f1976214f225bc3cb096d4bbe0ad8126a5db057c27e807f03654bae285912aa5d3123425252e781be030a972c64721e5366e0c88d9aa5c71a4c37452e1869e4b7e304870aa5bb135429d52db8c3a15d296cc72b0e6d4b5689392d4a5af1ad438052d58f9213a25aad2d516aa137c5c252d589ba13545b643638c620d8c37952d383ce0c72968c103026d483e197920ea59f1ad495052cd8c624ad2965c6b5258d4b2608a8a0ea58f0dbc38052c586de4b0e3238702a41f0ae4907435b86e20cb41ad8396a4db0d7493652c1866a0e5a95fc69d0dd14af62d38572869b0dd41af834d24fa1bca95dc3350d4e1b6295cc0eb03654ade35783670de54ad61b486f2a5670b0c0f452b1843a0952957c6b10d1d4ab610e8610a55702e41e784528aeb0ecc2ba52a983a20bf2953c3450d1d4a9634f91f8a5471ac490a52a1a1c64a7e86f8700a53b1ecc414529b89de4a52947c091006d0dce1b9928ea46f1a7c91b529989b212ca94bc4d909414a56355833d0db14a4e0e88584a52310d4308528f844e433a946c3570d3e1ba2760c18503123b023bcc7790e6a045a945c6930d3a2db2944c681102d472e05c8649239513fe24684fea50f1a4c8fc52858c1e0952941c0e5087d4a06578835714cd49fe03e8081036549f62fe870a869b1a1c3858609069917d62fa86fc90231c544085175a2ea0a6293dc07b09153b6676c818b1bed09261248610a4631234918526b8c8a1f5422b926b239549e6399871aa4ef074493ac62d0b1549ce1ba925ea4e318ac1e2526f891a1282936c221069949ae0c7853ca4d3206429d52678f5e1ed440184a505a21b22932c8290e26438a931c61b0d36438a930c09b0189497e11090cea3d3104c8f4418390421d1c0c1525d8d3a1af426a925ba4ae14ea867c35b219d49663288708a4af1f3c3e6871320fa495687185ef0df9494e1e584b08f6f0ecc30e86a1091a12843db87b10fbe1e442b884b124a3169c1e5859ca49f02e46ef524da1be46ea925c11506ae12a48dd87b98f722082924c3a307b1491e8fc845723db47b44105245830a12ca904c5252411490e32883fd2483102c2ce523f830a3b2291ecf911f12) (ReplayFast.packedGroup 6 0x5cca5f54d3880a0f12a68c3a903a5533e07294cd886e02d2a65c1610da653262058500a98f039405a52af85724abaa62c3a307f20f02a61c40309f9530606a841f015152fe04680a8a97b084c04354bb8baa188433754b9a6e604daa5bc30f0d1d52d61fe83d88e9b1d340d654b38122037405a54b181f604da180c3010d1d52be10690b4a95b02840b554ab880e155428154a98126204aa53c0fd2139085e0288216a94b00740128086a1a3006c0118086a197432c09042eda1a20482170c2ed05c21a3a99ac7272669528e03d807f0a0952869b9947ea93f101c0768482a93b1534a00549b874a0f0aa4cc1232197432c868549780a20e84919549585c2074aa49c2130bd10b8e09182e305de1a3aa48c2e724394d7e0a1935ea91f025404b8610a91b12fca43548b880e055425f84fca91315fc1e1532b880a4caaa1cc03b287150663139418a90f0554968534580820394043478d87ca0e841e883b50eb61e321b5c36b268909d613a827f0c21045e07b82d9022d521604080830b3217aa99bc405266d520e2a381b2a90315f417f547f82aa12fc09b547d809e51ee390875d8eee0c920edc75d03b551e603f807d078a00d40e95477823245fc27354758986041c09b547383ee0c92a38c02f017d42760ad81208f1f01fc84e40058f1e449c00283d0a8df026c13a80bea4930fe492450a181de4282a36c27903d200b405f532988024ca267ac2ef281120164028cf502e23402a35c6af0d5a074a5e7cbcf02fa05c45e25469895e30d27bccf790fe60c5aa33c099220551966248535188d517e306945ea8c714d4652546181962fca95ac6310d064ad2a2fc25726260952a25c32f17292d7e601814718bd2a0e2d78b5e95030b5c0a2811694ff15942b38a7f150616bc54051a3a896468c63b545d8296050c60a5439a24e1cdc08c4c4381ba50e25e7cc4302de2f3aa2dc0450082095aa28c60d0d1615942b5868304aa09448ed9450a8b3023405353138aca15ac989545782b61412a2ac0db019a2fcaa29c4030789513ea2782f8a8a30be40e9544f862e2a260a780fb02412a1e5448a86a89b10cc05a544b83f207cc634524ba496072aa24c1b522bd3036606817b02e23002606cc0d02da310aa23c0d101b22f5a99ac73326692d5e21b83c696a32d445ab5437a86e2f3c0bc8c0ca86f05eca1b5445835650aaa21c02300d602d2a20c251287f0bac5ca543d999e14d466b543b84a20cb45ca5439812202faa1bc17d178131ee63d8c9b03de322a63dc1fd03e631eaa0ac3fd28293356666853519a950d660a8535182550ce62e816d188d2ffe60784af17fd45f60b680f722f950c6673940d8aca159ca06542f8aa61bc25b3c157024d2d8e5b185a916cd508e07e8124a81b5034a11942d8b5e16dc4fc4a898b522a225cac5650ad64a4a5c8cb91171e16dc5ca4b918b5616bc5c8542b81ae4682615c051009a30aa5a9c0b50056048a5a8c5650ace2d4c2d58b50a8531a242b3856907b61332a13cce719b21b0c6555425881617a2a11c5650ace280e50185ab13f5500e3459402a84315942b5941f841a074aa0ec20d04a547f630e83b323f9506e65d849f19b150661588672a82f15942b483c4a82b159c2b484bd07b9504e1318296907320e441d8086a8233364668853518cd503e2168401078545963459164a3b7010c8ed540d8aca159ca05c9fd141616a4502540982b2049aa03c5650ace01c403785e697b72f6c0bc8c16a6a703a49a9521fa43e0a52a02c2ff050d500e09a8318a80303a424152938416074a62bcc5718a20b646014c33998633542578c3288df111c23751db81fa024c88151218aca159c4bec0830102179a4acc0ef0911248e31c86b521e522b6358929285e701341798d828e3f1c7c27348a18bfa180c145488985b21f260918d6c875318b4848431185b235b2179c04f1b6e01446f683110616372c1d486ab0d62226c6fc87c907fe0fe470082f31bcd1f2635886ab009e36dc0288ded0f0e379c4448e0105e71b0c3e489231b5a127c1798d6c9137055426084c587fa14021d4c04f1b6e0c2c6e5831100a237b484f8d6d098a37e40aa84c107fa140483f86a90d9a379c17f83a91c01131684f8d6d009e36dc1858dcb062201446f6889b093e379c1fc84c49137013c6db889b05b236b417f857d0d5238043618922898b427c6b6831100a237b483f83a30f0e15ec2628e009113081c89047c98d8615bc4ac478787460f122c0c7870f911316188804f1b6e0c2c6e586c3124622b424f82d91bce36b42c083c4875336b416c856f11410c460278db700a237b41d4815509820ff4280805506220c2c36b859923b50ea60278db700a237b45fe83a9098a4cb21d4cdf9009e36dc0288ded07521664a008e0106260c2c0f38ddf228e372c361888906de25f21d4c04f1b6e01446f68bfd07520c4c18590d7026d0ea604183dd07524cb2a00c5990da94ffe1608316a7fb162c1069090a7f718cc12b53898d2a4e229fcc0ed01de0e62941c0ed25054e0e26f86b5270614ea9fbc0df244d4fd6209851f0a310b2634682c8845b183c115822d20f14fce1b8839aa7e315740d781b127da177c9f7c67507221b729f6d0a5010e178436e53eb87664e829f4d3c321c520964128806a7cf104c28a53e58c8a43c21b1c6a706c54f8e32585cb0cd9))) (q (q (ReplayFast.packedGroup 6 0x1ebc3da86cb0d92169c33d9161212157160358036aaff1234abf55c3879e12c294cc48d253157060dd8252ab7f11dc312851f2753104c2204eff82da3bfa24ac135092a04329aed17307664ea2411d5b7094112a60e8935d09524aa23b7c76f104555d62209575088556f6305868ea72718ac220530f89de4c3a0f1c1e3272556ee1d99520ab73045445855b78b4e0eb484855b5828a1292ad9c6c509364e22ad8c5a7268d56be02b80590b4956b63078252ab5711a443f55a993764ee44f447ab8f5611b2ad3c1bb03d1569631b85af0d6e164a2fbc7df2b2511a63168586884711a406886610bee108aad1cadd115a2992ad0c5af0d6e1b1aacfc63b0cbd567622c9520ab374d040b54f93893e3e4aaccc4910d1d565e29493cea1631a5c858559586da553a780c6971e014a5e2469296ab1318ecac4559387664e22ac8c1e70629563e0f38318aaab4d1caaa907689530eb408784a8a1631ae4858558d810217b2ac5c6150b6e1972ac4c4590cb9561e31d85b70c2a0ecc22c93890faf1f5c32e558587961132ac1c4d9170d56060ea831f062955fe26c84a4aafb100c1e0557b8c02183c12b5579808a01041275577805e00cc0b552998d724a62abac47307894aa635892a8a173189485c4f639cbe34ec0bc8f689d7705fc7b442bf9ec60afc75d557382b24cc2ab8c22105760d841a842c9845a0b241a8538b8c2a4e2aab7d48f01694e469c8809304ad55b62fe860708750e961d283c6a1170df4845556b80660492780c6b909b21b22728cf531ca205b4780556980b20f5c01b5241840a07a2262c501098a4902ab3d205050955960aa8136a6e3079c9b855638b5e2eaa964c25529660a12546d2c91519558634683450a35557e1439137051d557601780c0a7fb4ff42f59090a22344440f4555b8d6e18dc2d7859324521b1a915c6972455556611682c906a5555e35792ccaaab084c1ff85ecaaa70abcaa8c6270ce546c632586712362466aaa7c1e7268e0c542d3831f0d8d4e4e32982872726167aaa6d21b018a026c1a8554b8a5a47faaa4c61b0d3615caaa3c419006d55160f281c2aa87125c20b8514a18318cc22150ab8826430223cc47921555506313953f8442094251ec6390c2a248c2db8a3ca27f194c9a381e70b4e44faa9ec21d0c4e1842a9dc3ff07b1066e32380b9033643ca9dcc49127714ebe9d7865eaa7300b410f9390a49b4934879517188fa45c2541c5b715054d962059364a6f7177c9bd400387d2000a8bfc14722fd525e1f2949685c7056417154518bfe51429b4c14526d14c7e2b2931e8b030fa42c0401787da005a937c69d24dd53763f694dca0bf1ad482f413180ea04c29ccc645273134662ff8d18a2c701548b153bf865a4efa08bc145022d541e06980aaa55f159495754db840e536aa4ec4172a0d109e213949ca8db0384a36536182864d829adc3e926b54dbe0a0936ea6eb07dc9ba426b842609aa910c6b7244102b610680acaa6f0ffca9b5533841a54ca99cc20d267152ae0af94aaa92b082ca4a54b1829e52c2a45c54929154cde1069336a9131014a44549f8aaa527a97cc1ed25f14e2630a9388a8bf17fca2f45638c82158a992c3fb26494c1e0679306a60b036c98247a98d761ea23f9c2030fe5260659f8980a8df055c998478781c251ba179c04b05e50fe61fc8786a4ef100ca0b50d58d6249da6e3c3f921a90afe0c58dc6857b0afc15e5477828e51daa78c29d2561536659f8ab4a7830ae419693c0a2ab175435491948bf310cc3394453817219241b790f3105a1d843d382710bf2114a67ac40b0a091dfe10791548b0305041d084af07721604274400582b20012396c3fb07bd02b620294d8802f035420f83bb0e5a02b2002ccf505d9000e02884af002e001400194f08e5f01340a0871c8e4b06d40e445858d52161205dc447019e1ca4392877f0e5e0f4400980baaa6f16641ed553581c64812988c405262154ce2bf81d2aa63053438e552f8c4e19c2006c03f0f0a1c7400683b4aa5b0384913552b805a09eca47552981d210cc99150a18bfa182412840a18422428204fc0a1013e1842a93c0ed091553ae07494ea857b0af401b55258c4a18428b1c15122c5548e13a80e1203954862078420aa3f43e433053bf85724efaa8ec6a724110a361fd83da850b0a343048284aa37171c9a348a1843a0a6c4508254aa33146428d84910a61545e2e586dcaa2b18cc21d551386f21c32a88c3792339543e93884408e970b041b894fe83371d2c0cd550d81be4812a85d47525a2146aa84c4910a5e14523a5c74b105d433619690ccaa0f00bc019849702d6146aa82c45f2a01540e3438316aa0302e46f9522b8d7e136491554ff866a0c5a82fc693279941566fb905f088e4152a7ec64b0b391f061e785ab0f8153eea3a868ea9f3131c09b54f7858a04329a0c10b268153ce04594f2a9eb1b0428254f3819202a211bc2370c2153c63a0812ca9df00fc1f69126a9db01448bb517f823245fc27454eb885e02d2a26c0e9289953a61fe815f097a152c27e54e78e5202a420d83c0a2f305cc04680d522f25302195c2d9065551ce16c9472a9cb154412cc15f0a09093e127860304b11d16096874507a5538e019932aa9c30b2c08d54df82be4d12a6ec2c50d1d536e2cb81e90c9e17aaa6cc57f0bd1535e1fd83d8a9ab) (ReplayFast.packedGroup 6 0x45143b1565fa44a46dab2ec3ad2417169c9054823904646dab2dc52d2215562e31d845f2b1559663139196acaf18e432e56558ace194c85d55d38c96574a957c809100e1c4c83e92aeaca70694232853ca7931a549e456518c8a4e0a98bc627055e093c8508251262e554ab27c21d0c9e0a74143564188ee590293cd279023559362d78562ac97117c29b56498c46465ab23c64521e55916aa9866f0b9e45c2b21c6010c0e19bab20c6250fe158fe117823f0c2158f60bb8d30ac770874abc86270c9e1fc48cb825123a608348b8563988ee19d22d0c64b0b4158de1e5844aac6b18bc29186f6abef57dcaea56338a4e1452b18c59509a158be08782f4ac37159cacc46f1ac361bc2b16d21b1bfa142c6ff562b8c9617142ce5629a1be498ab0fc0252c3d589e313866e8e2f192c38b56258d2e0ecc9c45623843e54cab10d5690b4955fe34b957eac3f01b409152898ac24a24931561d82ba06ca37cc4130a461be4b0dc6850a2958661fd8482a4a3103c32e9251089557fe248851d2bfe434a0f1c22503c557fe2098526abdf4c6ca9a84408e2f188438b55b78812120a9c4c5b7276e4e2290bc697242d568635a911aa1c32cfc4d1482582ae06ca0b3d0e12b4256dc0b395ef0c721ad42db8825216157be59f8ac282cf56dcad081672bfe0d34561848d09b20de48a3870b154a2b4c31a87c0ab6f4384ad095ef0d6a56dc167960d167e2a92adbc1672b6e2cfc531561386de2602afcc5670bc6339aaf7d5b32bfd573e25f8316ab6f4ad4af755a1967e568456855b386f2576aad0d0ed02cd556e04994c6aa9f1ed43d78697095656dc362524f86e2497a886c367214d43860b38697221a493c35a8631167e0da456a912f148e0abc34286af0a4657e454a8a230aea191c3ec907d21c11be631786f8a53f192cb03524f82ce493c5d0834d15a9493ea8895fea21b059c1b4910c8fe30a943f8511982da39ea886d10d167e2b42886c1670d5a44bc5cfcb3f15a92e66248908096ef027c0b542cf8b6e185435a8697105a20ac59c87df0f6a15cc16786c6967316dc2b086b50dc21a5c416882b0fbe1ed4ad988028aeb18742ba9173038a169c850866e948f188c37b494985720cb418a494783aa556a38bc5c50cdd12ce324840f0e2d059e94f961302cd05a6152828482cf493c94f95cf14fa12cc5d186970d820dbc56c8a472266508c4fa811502ce13ec5bb84d91cf5059e4a4913302ce251c0b49103044e0b0435a86c1092242043598b392c1a20b441587e90f6a553c5cc910d2abe0c54327831f2b422e7a886c9492266059c4a38169220607540f095a5221a2e7c3109118a49f4a7c56c95cf14fa27d408a961b2c32291c84a8b3924c2493ab0dd1332c33508c73556178c5a0bfaae7d29f2b9e584e1b88ad8ab9f4a7c92f8ad8a53f4a7c1b8929f0966573c56d86b515b60db41bb9613102e268c9468a62ac2b182412a55cf89664a7c56d86b506da0ddcb0988172b9d584e83e90f30c8e288a985c1152615582e3138252abd31a3498e84170a394c2e40e87af09494abe98590e2a53f2cfc957960b0d6a4a7c561848d09b2584c1b789a314c6288caf4928cac274abc56184d90d8213ec812529fac164abc35a929f06de2b0c511848d09b257a4ae7529fac161ad494f95cfa782573aaf4c81d102e1efc83e95e8877b0ef41d556118d2e138c19186c8ac1f18ccaa3c29b04a5550eaa195470a294abe59f84912c161ad434b89a3255e298c946881720fa583455252af8d6a0ae419692af062a2b44ae781d50c36207c40e87e90f6a1ea49508ad306de553c511560d8c8a1bf23d4c5ab0f51582e25995ff967e2b6a97ec62704a912ce59f837915b21a5c2598a6313460d5c08a919d0dd22b5440f881d0fd21ebc3da92fd2afe2b0a97ecaa50c7614bc9ac8ad30d6e56942d795a103aa1644362831f062a0f2c26990c889671a5c97e8ac3091a1ae48ce960b096620725c7c5b7171d4bf615c84910a5e57fc9eb92af26b2467419690cd0bfa181c18a81352a1257cc293957702d600b404981e9010a43ec97e560ba1c6185c56a560988265422b03c6b909b212343df87b5096249448585605849e18b40e95371843a0a6c9b85603903a498aa36c20328d9580606f80c0abff14bc8ff531d85864c72afcc631043a193c14e92ad23a6094412a95f905fe4c6c14455f9a56a18c435681cd0d1e0b14afc55fdaa12181caea55fba022405c3618feeabf3183c20b841928b600daafbc6072be557d63d7881d23f157ce248852f0a3957be24895eeabe3011402182fcabdf1abc99f55ed9cfe41b424f9048abd73ccc0b68e7e8df3148c37c55e9a27212c456983cb20ed3b6e7cb8edb030a3cb2af3c1152bcb02e46ac55e38c9e42ea88cc64f223157868089009093e3992aefc08b019202aaa9ec64f2a79577604f959aabb714bc38655d98caa42eaaebcf9b1cfe05e46a755d58a5e1c221a3c3470c21574e2e28670a70f02e46fb44b38f6a1efc26c8f01063e4e1c2594f719bb23b0c0c58f70aba310041e455cf95b2498c56855c389b2570a688c17f1a21564eac98540ab1b33d4205958cab9b19442ce52ad8c624ad495655cb88060f22ac9c7cb0fa547ee26f86972b2616dc8fd87df0cf6203c36255c9808e01142c551fb8d2e0ecc8fd9592ab8f037c80e51618d2e)) (q (ReplayFast.packedGroup 6 0x433c304870e9497489491a4a438172380251cc64d273d254628e921b1c010e4e358839302ce254459d8a4b149e1ac451c83792a221c34526852d2456290a59dd0a906ee254455c86b10d561a445d5894903aa2cec5638bac9677193cb278627053a07743378673081217a24a8c95106ee2cea5b2d3b9158a123426c84b1079e2a9a5b1c51f211d2cee4a88b3b12a20e4c0b38b6306e61ad455c86b10d2225240ea8ac72c1a2b7c41496410e2648d454b4b6392a21ac41b98aa692a31ac455c839302ce292c35a9139105620a43df8713246a28d49dc8a4314721234ae1439387261ac459f8a24872725443588b3b07260dcc57243938d222ae426f8ad30d620dcc56f8ab906ee0cb453282a51572067c1c9835527864afa59dc6b106e62b72576c61721c62ba640b907d2235254626f8ab90d621a444a89511174a185c87188210e2a14dc22f8b3a95cf12fc27d4ad38d6e185c2d793da92a32ae435886910d0e0cb41bc9511062a07545638a4d0d6254443488ab90d0e0de4196831503aa2b1c4a889530d6e137c1658ad30f9e202429d8537236e1b240a480d90b6616d4a3d4ad38d061c4c91a95d916352b1e30b95a527a6438a55cc6af0d62493c5714aa98d6a4c34ad04a3b8c7618f451d4a9996c22db42d58b6495072a0c5b145838d52160a513c2af1193175433a45838c9a160a37bc1e115d62324569852103c22bac513862306d21bda167c2cf2b41289e5738a271532232456981e115d62ae4290949d245e2b741e39210944f1c2457688c915a607845758ab92a3a2ba435a95a110564ee4563848d09b2482a464d69f1191269ead08465090d23260f08aeb1572232455c870915da0784575853b0fa21f343da907d258a289c4d38ae90d2e1ad4ad086c52c922b9a4d3c1e115d6232e35392cc8e131c245638ab911962b4c26a81e115d62aa427d89a71532148c83649a78e122b1c55c88cb134e2b4a554c8cb15a61c2456381e115d62ae49ea8a99134f2aa4b4d87d30f4e472c8548a26919707843788aea8e13078457586f103c22bac297938d22162a64240870915cd232626984df25762ba20f0c4a915a65614b39836d03c25a2c57641e1ace60db44d38ab909522b4caa58a990d3a2324465925d14ca0dbc5638ae9144e0cd4ad1881f10421f7c38a853b09a64a5436c86dd0d061a1c35485a7062a0c5c56e81e1040e04d484f861b0ae244241d6953d2d0e44542f35673934e56142548ad3157259ccb458aed14ca2ba4ad1881720fa1f54554568ba33a2aa422f8ae6ace756142548ad32ce62bb4554845f15ce1934ac284552aa559ce4d38ab909522b4c5328ae92b46205c83e92c506ee289aac2c4a915a65a7c55c84a915a61a7429e87cf0e26438cad185ef0c2e2ba457393832a222bb292dc1290331299634e84df0d6a496a4d3c4a92d3e2b4a254c9a729762bb4ac28ac715721af455491e110521c4c41587af2a962a6428f848d0d3a1b7c94686e919be498c53283550c66200c56e82b7095157ce28f9070ab0b5a2caa5d69d2d462ae491a881f0f4e205c83e8aa90a52124420d8ab92a962bb4b0686b515d213bc987929b0992427ca629238aa97103c29484912cb65754aa5967315ce18d451395f308b202e4ac284c8ad475a7455c9235102e41f45638aa923c252ec57656a187fa0f72b4ecad3157248d441087152d3a5a7e0d289a6ad3b2b4c84c8aa8a97714aca8952fd813205aa87bc63921ee446a8a1c2af25f9160e31085d5297647442c1866d22861b5aa5ec40929795a6e22b9092ad331af488d569788be185c29b881921c55a56354916aad271c4c93156918d6a1bf2b47c3b31ce144be1b4912eab474e04931861715ba2b9c2ea95a3251a269ab46d0df2469482e34b87af0f6a12849e486c5075a482c56e55f3abe65a2e9dc8a98abe713bc57495f32cb62bb42a78551157213b427884d30a425a2aaf9c4ef15d22ae42a785510a8613b427884d327722a6457385210e125a2c57647098e1247fc5548607144e02e422c95f3243637cab45c6b50d2e23244658aeb246a207440b87b520fa1b24362831f0b4e19dc573892306da0dbc1cd82a3144d5a2620995f2a89307b4a244fdf9fca394c24f8fdead0f3dfc7cb849f1c715a160ab811ea4f3051c07b9278ad071cdc08d56818b4e161ab3fc02b00f6048ab3ed5492cdf461c931512989ba14dc89486c4ac8f1894b3755f98aca57e275dc1791d7502ee1f380ba826301b409855d38c42574aaa2c6bd2c8d4dc61bb9370a5b71a8496d530f8a524c3a8b9c6a122e55256161954484d7102c13552b78c464ada0dfc1bf2929006631e8018a4cf1a64933547d807a51f2b3dc5a70b5616745dc56798c4a19bab3bc143287159d630e96668de314ac29096750de2181c9cf56758bfa4e7ab39d5d50c0e467a9a6c4070905203623b8441087a4d3420894d3101959c6209862f0a461bc2b37c4770ce559b629591e8acd7169cb3056638106598ab2fc0b91bf9108e06b8422a4a7494cae6560990d245da25ac051009a12d2ae4d65f24c553ae05c8da28c5318a4ae4538d8a4658220e8c2af06ca43540e8938d21421ff411194eb2aa5599e1d99666acd301ec241565f8b56597ab33c4572a4159963e59660a75b18542db93c9275a5982b31c07b090959262d39648acc318ec22f865c8ec7) (ReplayFast.packedGroup 6 0x2c06574832495d7461c91a4ae98b7a07dcaa4475d8eba1d0a33fc61b10521c4c9c044a989be059a170c6910d5e0e4c3cd82e11602059c2548ae9249e2bc4ad085b7163e2ce4554882d1056136433f87df0f5e2b349ae93b9153d2ba6254879b0d6a1abc59f8aeb05c20e4c35784a916822a7c3488ae910591f0626c848d0f812bae89c92c7162e2baa5a0c4a90d5e1e6c58082e102ce1ad41c993b9155e2b34322960d09b212343e0882b253e2baa3d4d629227112a63cd8b0105c2059c5a087a9167e12a23d4c79b0726186c35a86910f520db495047a9a2721ea44154b478c96466c2ce845383aa114a5a0cadd167e1e6c1c986b524c6205c83e86fd166f19143238a1c965f1a149c747a98f6a1f9c3cd83930d0e1ea4ac09220958f05240d6912506491c0632586272af25912170c79b164a0e4c927870105c22aea380d6292b410b869278b2516022ad438083550f360e4c30d86b50d220abc17081b1035e2a8cb1d960d143e030c41680b90fbe37fc2a68ac68e031e6c1c9861b0d6a1a4434391bd279a207440b863f0c8e1ed483e84a90e02287a592c6af249e2afa58fc6b52b424bec9e44b01a49e2c02229c3cb08a52c061c98b0110521c4c9318b1f0d5e2afa58fc6af0f362c04415839310521c4c57b86b50f6a137c9e491b70b4e16ac35a86f715e2192c2cf859d268e07541e58a2d08a62aba580c79b0d6a44e437e92c52c1a17bc37b879b162e2c0456e8a1e96032c0440e9380962f1abc56e8a2c96031bdc3da91b70b4e4d1c50e4aa78b7a2cea3cdd24f0d561e6c55e4a378d7a27aa3cdcaa70726186c9c0881720fa28dc3cd4a4da1be1c0a3cdc79b14992bde30d93808fc31f84b33433b89aa4ba219cc51d0a8e146a170c6b10d561a143418627055e55e41ce82e106720cec52790a122e211f433795af0bd12ba63ef85758c4e0abc1b28574958f0abc95e8a4e8f3754443cd4a55905a4b12527c627214219ca51fc52720cd1e6e35586af147e0e4c931879b102e41f459f8a37a2721aac37b92c515ba28aa138c615076628dc91a40198172006484d8270941718e4381479b8f3629343558a4f24be2ab23cdc6ab158e2bbc3cd8a4d0d0a59b41b98b9d141629540d280b90d562db45538a4d0f361a14b368b9d0726498c40b88210e921c5496e853b170a134c29796890996059492d4ac787262a9c30d879b149a1aac342924f157a59b456b845f2702208438a914913552ae622f93811032424a553c6ab0d5e28fe59f8af48f37293435586af0f3628fc8548a58947f1abc355879b177618f435786ab16e60e4c59483b30c2a2d3422c8a3f0f461e64ace4a3f8172103c227479b949a1e6c3558b09147e2cba521c0ef090928fe20786ab16da116431d8393215228fc05c844f2d261e8a51bd0ff2b391e6e55c8a4d07261ac4355879b24c6208438a881f0f3a1f7c299861b090228dc580845f20d2424c2978b10946f0ecc23291732cce41042d385a907f257345a0479b95720e4c30d8a4d0d5628dc58b83b3166e567431d8459081e1e6c3cb87890f4245cc2d385a9172e58dcae64a37949a2ae41c986b10d561a44342852b273e49642fe86090c0e19542f1851d24362a9c5638b1f146e16a45214ac78c360eccace879b0f3a1e2440f92db237607141aa9390954f1aac5534ab98726186c52686ab164a2ae440f87df0f3a2d1c2079667173a4e7c2fe860923c60d845774ab9a4c60e4a553c70d149f0dd45564a4d8d562cfc57b4a35a2e6461c8dd43938d560e4c3588b3f15c10e4e1c986b1167e2ada440c81d0f6a207c3f486b70d221a1c2c995810d8d0dee1bd919c87272ae452786b5072617ce30b8ae927010e4e2f98a4f15722a9c0b383930d621a0c526864b110248d49128a3521562892440c691149e1ad4553816709be20743da86c9236e1ebc38488210e2a17cc35882cb158e22040ff84df0a6e0fd459d4ac7949e1ad45538167103a1ed48db85a7268e0e4a526c6b5149a2b1c40e87b52b6246da563d2352caa2c6a2f9ca4f0d6a2ae4553816709be0e4c35886910c8e2b1c95790f3236e20b4414882f0b4e1d843898715270217cc309861714ca14dc0d28455236227ea563c36f149d2a9e91286b1154e493c5124aa7954e205c83e92cb149d2a9e92786b115720e4c5279235152e4ee43488aa7158a48ac3258ac6a4e70df484582e916c91c06aca8700a4574784b03882aa44b0e4c56ec32d06ee2d92527cadd0726293c92c521187fe08342f64a4f95ba293c2958166a23720748714ba58c2e4e02527d11b0d620e4c56e8ba509be19442978ac52c0e1f44527853aa417104c28e511b95ba49641c950cf887e149a5d2d27315b92d96343959095bb1ac459f8ae4958f438c30b8ade8e1300ec01f84aa87272cfc3588add0e120e4c55c86b10d221adc5728ac702ce137c569836f255e1b2418f836516c92b1e38486b115ca2b1c1c98ab90d621a441b790290dca147c30f8a96958f1c243588ae5158e059c26f8ab906da0e4c35886910d6a191c87992af10521b24389831f27024afc30b835516cb2b7c157839d154e067cb284ac786da1c2455c86b115ca1bdc35a86ff105620a43df8713246a2d9454b4709a72e1824a898707219e193455c86b10d2225240ea8adf158e1c2259dc53b0a6e052406c947a949f06944d2470f86ea)))) (q (q (q (ReplayFast.packedGroup 6 0x51ea0d0c79b037212a40b382e90d5e0e4c170819d177a18540d081a5169e598422f959286e70694858881125b906e60dc83930d5e0ba4170819d177a18540d0879b0d224ee45c68b4f09b21ae4858863b2712203c1d687cb09c506e61c986af05d20b840ce8bbd0f362cacac38b4e833b0e4c93183930c360ba40d082e10f360b2c348881f103a20843ef87b50e2a55242b890b1007a0ec41b9819d12ea11445d084a90d962ba459d419d833a06e431d82e11476164c5a241b98f36207c3e581a10726186c0dc966102ce1f7c1b986910ae20eb41c9861b0342138e32e8455093718cc1d241b98f3606e433d81a1103a1ed43d7881f0f961f7c170839305961a4427189110c36197c32e80db2a9207d42b883b1007a085438e87ad08da137c24d86ca89c7138cada86ca8937186c32f865d01b655240fa87910ae106e61b983930c360684348881f0fbe15c41d895490f3620743da87cb0dbe0b8416586c50d8e126c5749289037218dc2fc82190d8a138c25490b10ec64ee449d4791a9de1dd458047638cba036c01e915e8c6f1e6c40e87b50d22068436284a906e642c417484508bf30ba40d08691033a1e6c40e87b50d8a12a41b990b108a218f417093b917062b745224593a4e62ac2228c2e108a106761b9839303421e6c40e87b521620ba4170857502ce067431b8450833b1a441c9879b103a1ed40d0881f0fbe186c35b85710d8a138c2ba816706e60ec485887cb05d20b840ce865d08a34ee45c4419d8f361adc0d0881f0fd216441e58593103a1ed434886c509a60e4c3ef922115d2552440b874905c20b2c342947d019e036c06c821917121334440812906da06721b9c3930c360684348881f0fbe15c41d89549103a1ed43e587e9042a0ba4170879b05962c9c5c28b230d6e18dc88392210d8a197c32e81ed09c6036ca3e42e983420e4c1b9821507260dcc17482e10f362e14591857502ce114440b92628aeb1adcae444518f761e6c17082e9170a2c8c35b839306e606843488451162a498c40e87b50d8a134c59783cb0b2219045824451901242c21b9c6af05c21e6c348839303420ba4595842502ce45cc3ef880f21622e3434384510aea0dcc52d83b3169e02e46f383612a9915d635782e115f1114635883f92b962cba212d1730fbe203c26f91b70cf647f2174c42508a21e6c2fc83ad079212a40b38393084a183c31281a10d22186c2ba938110421c5417484550a6d17e60d083930d2217e430d9309270117e6212845185c21abc1108af885d310ec174843e884b0d9434181a105c21e6c1c986af0d2242e431a864b0c9e11440b38575169e2ee452d832d084915d625481670c364e0440f881d0fbe1ebc3da9549236e1b2c0e2867b063e58bc252445183420b843cd83930d5e1a449dc83c9075a114430d966f0ae111465a78bb90f822e32212c2e10d5e02e43cd86b703421a1c8db880f100e1fa43a4859303aa0c6418a812906da06740d28a148793189423b83a58826147c21d42e98c12189412085f8842b2bac8b941a18f360e4c2db82e1074a08540d08b2716e2186c91a881f0f3a2d2cb3382e902cd0e960d08393042a186c3cd85ab05c20e945918b6b07922e6c9c0881f0f3a599c5a243c987261e6c2d582e1074a2d1410a83930f3616ac17081a1074a2c8c1748b6a874b192c2d3826d8c4e46420d1c233087d06863cd83930b7a16ac2db85bb05c21a14209826d176a2dac31281a3074a47a49dc8b630a3e57bc5c18b4509b228244b5896d176a106c0d080b92c82294a1d2c1a307261e6c2d582e104da2e6c0d28a0883471e6c1c982e10b5609b45b582150c36068c1d28b9a83471e6c1c985b705c216ac1368bb50c4a2dac20982150d224ee423b851f170610ec26c848d075a12843d79602834314cc0d081a31bea1c742a487ad08e237ba1d2c4a924d24e02136c79b072616dc170826d05df2cfc579426d8b4e18949d5821505c20e4c22a847704da2d744f18b73229109b61c9861b0f36059c25493e0842b0b843578b4f0f360b843578b75074a12a40b386b107260bbc1fc83cb0b6e2ef42d385ab1772466c32583c907aa08543368625245a2caa10ac2e10d5e1a0cb13845503aa0a440778483217208541398a5b0c9202e4228876304d90f261e5864b05c21abc5ba879b07261a445c686b9091a12c41e487bf0f222e143e888070c4a44a21e4c4d90d721eda1d2c6af0f360e4c2db82e1177a16ac5dc83a50c96554a1d2c2e10d5e1e6c1c985b7177a11dc5958b4f16ea187422a85a72cb256ec35782e114b61924207879b07260bbc1e587970f4202e422642ef8b5616dc5de8bb90c9659ea174c40f07260ecc20d861b0f36498cac38b39103e20743ef879d0f5e45cc90b84252b76169c1d280d507264b6c01e879b22e616f42dd95870766106c17086b10d221a145cb83c9208e1b0c7fa82e905de4024738817f0aea283a1e4c53309a615442558f7f02f2050cb0443a585c21ac434283f9074a0f1c1e491b5165e2e24a7e8b82972f41241fc83a50792416428d807f088e48146fe4809ad2620225c2c2e1278e493c550400989be2bdc40e87af0e12208438a87b5103e1f7c30d91b70ae25524365867b076207dc2528b3b00124da25b9c81924c52db69a386f696830dbc5164b3989b21ee61d992350f7249ba58bc5ab2769) (ReplayFast.packedGroup 6 0x12965288af2891f159c2b480b9079e0f845f743b78f6a1ebc25284ab0cf6123c1db86c90eb60c8438d4a3ba94625d6203848892db56e4433496b951a2dc24b4c4090b7525965098a010b5628224a8c6030c1219ba49dc40722ad24de0b3859292673e6c836853520cd079601a81e507b5235e3688f8291a712a436448c7a63a1a3a461c61f0d2616bc9e891f89177177c2f08086916b41946fd844720ad201e02a87f79bfa3b7c0c58f9a8b471a4c56942678b46099c0298059116e1fbe834905b088e37fa2d1c2670b46230c2a790708fcb12449f3463780b2015431b45a384ce016402a85a30c6f124426845a38a6611222d0d1390ded1126038806d09f9099e45b826711b6112434e88ba8a73103c9cc4267a1da099a224c44904ce201c461806d00b2015c03884d310865a5c46985d5231e16841d684fd11761bdc29c87b10f9a205c255853b02f61ba229cd07d227214bc4704449900e24ca1bdcd4b1e5205cc73b426786f6236c038806b100e099c241806d27aa14121bdc8c70d36016402b84d306f6238422488d70d6a1ea441587b50d8a169c2d585a30ded1126035880700e2099c24488c700ae46e422486f686f701ac403807104ce122402c805311021bdc29788bf079e37b405c837b10e1099e46384d30a72236c34d826711ae18dc40e88170f6a41f43d488e111021bdc35b90dc8f531914b484637a4c6231a133c8c70a72236c133805723721bdc224869b100e230c2699247116a18dc2d396930fca158c29788be88931ea44704267918e14e446d861b0dbe158440388c300b2015c02988d30c76117c49b88e112761bdc2d185a50b4e194cb308df320a63f3443887f70892099c3f7493b8c3644e42d49665105924de40388c311a6117c463806f00e2220437b85e70b5241aa499c06d00e2141229cc8c7100e230c014805300aa01c4269893311ae1a9c8fb88bb078a22d422b9675076637843ce8ecb03161f4c29c4933900e2446036807129e9220632895ae902301b40388500901347747cf4807916e15242a188090a96016402b8053101e37a429488bf079e1bdc40385a4901f062c7c284471f19202602c805300aa3b3c76984471afd201e02986532cbe21c23b7c5cb0b390b7e1ab928d0ede0b7a3f0c045295d1f0602a805909a11eee8c286dc8f730ecc88246af87661aba3dbc2c30d1d066e1b7819a8f5b12bc770479b816a189ca47479186de40aa3b1d4750a351c3e7fe8d4102fe399a384c15325a113ae8b684ea8d970da487e46b1967e2bba357c1151cd914b6296870c8d57061c6ed464387f60f72320d5bd0a3917e6123858a8b77159c2b285e88b272cfc56b4591a28e07a21a9c61723750b1e35e90f284570b1c11583528aeb3afc0c58dd2896b1aec9e643b1840e0c6a1b0c61f246d0aee1b0957105764aa4ab992a28727024c01b43738c364bd2170c009008a010c17d419d8b4a48442cf400985c21e6c2c88009033a0e4c3488685059615d4b368167076206741b986510f36164434285752cda059c00486af09690dce004819d0d0a15d4b36879b0b22059c1c986af0d220b2c1d883728aeb1e6c2c8800909b20e4c2fc85930f7215d22c9c5f90f36164400484d90d720e4c35786910b7515d657e85750b26059a2ddcb43160616ac9db9216896b581c3e884b486e72d0c2d5837313a1164e3cd85910012136435c819d07261abc3488a390b7658943dc85928b77067451c879b0b22002426c86af0d222bf45818ad315fd12d62dd89d089630de486642e18f36164400484d9091a1ae40ce83930d221a1416584b50762059c17087b90c821efc3da84b10d8a4f241e585a72b9a28e4b368b1c8c830e4c25a86910c36446a2fcd3c7033912d60ce95110d220e4c3cd859100121364170819d0d5e1a142fc81670c82561cb3684b48c8313642c9852b24b117e634883930f36164400484d90d72067435793ad0b261944b0387d1141a16ee0d292dc896b1abc5c28b208763123435c84d90c362bdc40f881d10421f7c3d787bf0f6a1c541d88709096a42c45538f008b272ecc1708b48838f07d414a87690eae1c7400581c68ae3013ca244009833a0de40ce879b0b2200240b381b98a561c32004c19d2a22164c2b8879b0b22137c1c982cb0d2206e457b88210e2a14ec0d28b3f001216dc56441b98b221e6c1c986af05961a4449b8933170e06e459945718b7615c40ce879b0b22137c1c986af05961a442fc852f12921c3c0ea864116862d2435b95a524524f22320c4df0c8225a44b281b91765190635b93ad15e116ee0ce865127ad15c60ce879b0b22137c1c982cb0d222bdc41087150ae24d6429d81a50012169cae684c7219915c61c9879b0b2215d40ce852f0e1e07821d8c3b10b7615c231bc64d223d06e626f85b7037116462c8924f033a544455d45f9aa2206722c9c37903391646592879b072616dc2c8861b249e2ad42c996611545164eb4987f68b230674a88819d215216449278a1e8b23493c55180b9033a42a4927879b07261ac43558685157616dc295939f24b2181c2f1895085c31ae41e78641162d06760ce82e1167e2b0229fc6b922b5138e1ff83da88a3190c2c842e98c3a1f848b941a18c4e53c20cec6af05c206740d08a1483731854b30845f0ff21ffc3c487b50e2a15c42b986cb0a7e0ec40fb81a70352)) (q (ReplayFast.packedGroup 6 0x419465d817902de306c7e68c4c90b7419465d885b177205e40b78c0b1f9a31025dcccbb19c22eb442d8c7320ca034401c9185175e4374a768c9e90b731cc83280d100721a0c36d9185197633842b2856910b6329460a9417078e0fe4041841b197e4cc410b8c490e5205bc5dc4ca599761b0c2c985650ad2147c1e34ca398264cc4623485b98e6419406880390d061b6c8c28cbb19c22eb45d7817921ba328c361885b22ed328e8e68cbe98e741948c28cbb19c22eb45d78565287a31cca1a8ca3194a47341fc8cbea39b07fc832817901a232ec02885650ad20f1c20d90ae9947419465d8ce1175a50f4639943519aa461429a8ca303fe44b6285912ca373437465d512da0ca05e465d8ce1175a0344a32912d21ba32f2896c08d007215942b482170e52456c0544c73a0ca034401c9185197633845d685650ad2505c1e383f90106106c9989465011a05bc054872918e6085c65f8535197931ce63981ff28c52fd623d8ad68427084c8964bb9815253cc0468bf5177231228dacbc9287e2f32639c1ff03f2328ca1f8c72a36327544ed83cf1385312e625816d182d46466258171195937a602a8de8a30f052c09e8c2e990701440278c82a30b052c0a48ca4a2db0364a30515f989a061461a4a8799ae51a46624a858aca15ac93f81d294ff159c53f8a87177a16dc542515b88360f1a8accc810d160c72178c2f12841455e1c18314950f159c5438a7e97232e442c951298cda50c2892cb971259446e2b285672235447e1f49530a23719ac8e6511399a612bc61851078c361a6c88950ff8aca15a45ab50ed8c0a1c2a875d4270d62296e6738a5b19a143762b283f895df18142b285ff0ace178c5778672a0cb41946724cc3999a111c66150cd82a24b421c9c05502060e4a856c549215703b4849c15f0365419665d8c67282e01fc041948319c13fd607281b29f9b03f4a0b808302413e7e3448ee580aa01642664ecf80a64a3a765c1f1064d39b620785a72741399e21985269beb101ca2b4b918aca159c5c84de981f6440a6f0c0fb28fd350601587229773014c5dc46438ace15a43214c9181be06ca1c9c56b0ad201041c94c81840609e43f640a7811a034c0534c65828a51ca62bc2d9064930861b2942097cb18749d04b2784fa489a56ec68b0d0608ec17c9312855718142ff82ab164e2b743374b27964e17fc8cb87f117a7081c4b44b27854a1814306868b0bfe1a0c19a87f106ee0c5c145839b229a038c593942f036529463418a510dad2ef62d585a90d612eee5dd8185030e2f9252bc5650ace1a0c52b86d69777308c0c88be89773010c2b58569013203f401b4bb782f22f225daca6d176726bc1ab8af897432e8462d4baf975e0fdc1fa8cc8975f4c0466b4bad8aca15a4a074ba198a6163c6324b97972e339a5cecc75093e30125cdcbd317b2127c5e04b97991a163c6634b8d85ce50225c4cce7197615bc63c4b4b8d422d2a575caeb192d2e1e0a59176891f4ad42474b2b96562dc60bc816f18012bbe10885ba891f2bbc5b88213091e0cd41968969172a2dd45c2c6050bfe0e2c3394b7195de123c5b88b838c0a17fc1c5866e96e32bbc2478b71172a2dd630685ff21d52dce30685ff04ad2dc61968aee96bb18142ff86729697186c51a4b49a836307a5a2c56b0ad201ccae24b4385ca095259dcc2117ce062c61c4b39840e07a2595cee518052c9e8b28b3895df4594247868b15de2cec593838316552c9e2478aef164e2cee34582ab07120c5259cc68b16570c5c18a81510c0a15942ff85670ce619bc20480ed040e4dec2f44b1783ee07ec6354aef962e2bbc34193bf167e29b2577cb3f15de2be257ec2af07352bbe24786052aa618342ff8b17091e0abc1298b2b0d3e0d5457e856515ca186c577843316712bbe2b28ae50c3626bc34f82cb091e3374577909f18ae069456d847716732a8451a8ac096670ddc152839a9657123c1578b278c1a2c5c2ff8250962f123c30285ff162e4c4ca10866e962f123c157848f0c0a17fc58b866e964b07ec06b8298964701141049158963b31a42b78c8096030bfc18a4afd95fa169c2ff848f0c0a19ba57ec2af091d1fce34585670ad60c5c3f99318954f18342ff825305570a7415587ec891f1a0c2478afd0b4e46545534afd99ce2bf42b285670bc62c043f592b515f12c065808a50962f1a2c577868306ca2a2417c47e185b24da2222c20d0fc2102c2224afd963a2c0458b8aef0b4e2bf42b285670d061b64528840b0fd6179c106868b0d0632ac63c8a89215a307c16c8a6c963b159458b8afd160229443f58ae4962f2bf4582c68323292bf657e848e9603123c19a8afd954e57e2563c0d7158d2bbe345831726320ddc56e4aeb9812127c6484ae998f232ac16c8c1e95bb081c3f64ad78aca159c03f807d0bcd2a9e2b38aa70b6e16a45db4aa78aca159cab18bae94b7196c64e44a58d1609f413c8314801f003c9b0448f8c1a123c2524a578db2102c8e6448f8ace2ed434585650d06296c2f18335154e0ddc52b8a510db20c6420585e700fa030c56b81351712123c5a54ad7a8fe2d2c05c8bf8954f159c2b28a5b0bc60cd43458a510629296e3458a5b06fe49b45794a8d8206519a52dc565175a159c5da86830dae1ac42d58ce694a7080c1cd4a518aca159c34185e3040e1b64522c40b0bcd) (ReplayFast.packedGroup 6 0x26844ce960d0c8a20b441587610f4e1f2c3df87b524624a64780961121620f3c1e6812902560c7c19086f7062e0c64ac7929f06da07544c080191351190e36080090ada190c35947458c8626b2377c3790a59190e9d984258a42268c37786a71356267c35689a50d22148c4cd84250b4e16ac2db86f71352192c2ce866f0cda03bcb0c41dba0fa58344ce41d98c3a4faa030d20b0a4d017e81e84472069005602f8061175a017c00a80c7212500560ed81d900c2017c00a868b0d062534321874519a633048898793047a1c9c17b86db19ba2d9c5be8b508f27017c3a281d9018e17fc30682510d161a0c41282f915091d160ed801504823264066931b17ed076e95a80151cce01820ecc05f00c22eb4063961c80c3017c00a80c700c2076400083ad0bfe52cc1d2961c80c31fcc00a931b00c107661c88061a8aa2fb40678c9480bf11b4063805f00c2317406780db17d23154593915880c3005402f846d2a52318202fc01508da017c02e8bbb1871017e02f846d002a00aca268c6080bf11b400a86890d16317406780db17d23154048805d047a0434030846d18a2320462981b500be031c16581d925f10186a0487f280bb01042b585691d9d00565f080d3151a2d5c5d7894d0c8600546498c2901a6325c257846d18aa031c41280d301922fb40638001075a302457589d502e6481461f40158fe62f84064846d002a32041c88be8802b1fcc5d7872716ae2534321846d00ba018402f8001173a0e4462f8c531742316c1d084af07a61d143c9801503b52e763f9846d0722308a4a6c689129a13325bec0010aca2e7424f84a918362ffc2b78b7c975f2f8406980d508da31743a98c9496af2a34063909316ad2de630285ff117619ba5abc46d18cd2a365f0846d151a2d5c2aa854f18c12d5e06a8cd0951b2f8406a8689151a13341468cd0951b2f842368a8d16ae2ebc5db8b791846154c6184bb798be154c6694baf80020eb430585ff0886154c6334b798a66034c064846d00ba018400085650ace2eb45f48c5518b61c9c64083a1095e2e841e98b0d16f21e2c1d987c309cd2eb62a98ce096af2f8406a846d18ba332c2a38ccc951b159c2b483e0929b0feca14485b82ae520a3a9c3910fe511b606880cb10b6511c5df846d178654d40c28bc488db034442d846d288e1c9c5ef80cb177e32045e5828d17aa163c4a68053151a1d4a4a6c0010aca159c022894d0ade2f223a9c0d110b611b40658bbf288e2f140c48bd104fa47ca0ecc1d90ea5216e0658bfd012244dc236428d8ace15a4146474d84fa02fa393c409223511b606b8c9c801f1c9c399800f0151068606b81ac82b30f9c893411d87d6449a031c11d0e661d32000ccbb24ee32ec2b2856929a641942b3856b10b600040f5815900c6335c23681fd03f207cc64b8c89047a2edc0d081e880c732ec67085650ad22d5c0314b4398f608f48d1406380022ebc0f9815910b632ec6708bad20ca2d0c643853500c52d0e832815900022ebc0fc885b03d607f45a18bb706162f325dbd43704762edc6024b438c1a17fc6358b4317292f362b3856b03d20c1c83281a118de063461241a18476512c0d0940c80c7018c63d8c27030a30f40c5818d17d62ee463f406380c6017c1858c071796468c5ca82cb02f22f5a5d7c1590002018c02f885b197633845d69065287a306c5d78b9505960b94657817b179a2f7c5ebd3350e992ee60708b26975f41948d18307061632e40c68c3482b3000442d9065287e05648d193310616457ca1f91a3061607e46128185187511b666b81f918e9000642d9065000211b40ac9331189206145448c2e88db00048dc8cbf175e419465d8ce1175a332406c8cd70aca15a4a2e8c150076085c3a783c7086e11b45ec4baf997633845d69065033e5042000ccbb19c22eb48328bfb000232ec5dc85650ad22ebc1e38cbb19c22eb4832853519aa052c21b912d17ad2ebe83280010a6a216c65d8ce1175a2ebc8dc8c4102960c7c2b28569286a2d5c0ac83c7194631345eb841b0e361c9c6394001997615942b4915b197633845d6906517f6338465d8bad175e216c5dc91b900023104832814b063e2fcc6168c4d17c21c6c03387270f2a31cc6008c0f2ae63112600cbad180205649988c4e9803304c6008471088e196c5f19207181130b687f8cba97e7338465d8bad175e216c8dc8c4120ca052c2b2856900761c743a7846d16ae2f82236d06502f206b2000cc4120ca052c18f8cbb175a011c2b28569282e0f1c0388083086e511c626871b00ce1c9c3ca846d197a2f5c6398ca3188e05e405494f300022fcc2578a8d185931ce0b794be989b00ec01e8039236a2f02620cc83061630aa605c16d18812fee063916d288e0244a664bb9997615941fc9065197633845d68ccf01b2052c5d785650ad233140288bcd17be00e45dc871b0e4e505c1e3807f083602a4a79808901822fea5e6ccbb21fe338242dccbb19c215942b48c0b10b62f345ab8bde988303dca1c4bcd99763384605885b0d061b6c8328bad0aca15a41e3843717b22f5c5e686c30a6a147c2c94c0b8c1a1a2c2ff85670ad6302c0fe81ff03f207cc6478c6d18fa08ec56e8a891ef1302e65481fb03ee326c63b8add15121fca42dcc7320ca461465d8ce1175a2ebc42d8bb920ca034401c8cbb0aca0fe4a768cc49773))) (q (q (ReplayFast.packedGroup 6 0x3ecc3ec849d05a101a62c485b300d1078608a883480d3162420980690b121d8431c887506aa0d4c40f87cb1016185c3b28855118a22e4319801d00e601040228047087e115432e86610b4e16a414881e104a6159c304883f0b3e167408a83cd11320994926867b0cfa44142b782de9133010c02280471ab615bc6b148758c66185c0208045008e093cabd8291087e1154a8f90e490ab0b84448480b8b12249435488d50b1201a435a86170eca1d8431c880b06aa0dbc926480b808e18ac02285870b4e0104127829104311ee6ad6843e8ecb007443747618d221a7434d8925122d16ce020804504420d749fd4589967e007443788b30b1223041b78069117248d440b907d0d3a185c372892321ea078446a86bd117a13bc19a86dd0b4e171c10a88c48b1301a431c85b30c2e0114023882d10521f2c3898ba511ca11948fc85f70cba1a442c445b3803a4b144398879246a207c41087a70e2a00749358874883b0d74127406980d22cfc45c421b8442516a034c6e3043610743138068883b16cc20e86b5167e23522d9c8290e2648d42d98b3f116516ce41487130c4a470c95f441da58e007444387a910e9086e59f88ce811f0cd436e401d8b66226434e8a8d003a439440b907d0ec20d749b885a0803b00740478899234e215200ed18d003906de24687b8811f202c0208045043a469c3b0835d2a8e233c31988b3151a16cc31c88990d3a1b8412d80430082011c30f90e5103e1f2c6858e71183a107420f85fb0cc2023c0db821b03ea034c3b28294915f1aa449245b3913200740218041008a011c03b80790b664634457885f022a08748d3891f26e2551c4b8895b0bce18cc48d88f7076639ba49ac009067a1b5a492c045008e18ac2c54855914e045442a491f808a011c563491b8b4e16a44b348998b6624944ab801d231a226434f8a8d043a469c48f86390c2e46ec9e6881f102e1aec3e5907d123624d4381495786aa422c45c45f78d3647e200ec957003a2a342fb91a70ec2247c1aa86390c2e417a2fbcb57149600744ab86930082011410e91a70536233c12983530c6618b440f88b30bee23124b1c6390c2e4f324abc01d00820114490869d043a469c3b0829b0d620d5412986170c6618b447a8957146a16a49b88962926b0db489f401d8b660074020804511ee0874b07480b80860114722401d8b662eb44bb8925163e136449a852909a64f3c03c801d00362d5c9b8816b10152c7e49289770d2e2a3435a8045008e469c4b895a1163e20ac4ad87b50c5a5a043624bad951a25dc49289370952269c8d38970974301349064b9d8082011c6a9904d083e41aa5bed08717621ea24b3d34712cd2d8e7198d2b02e63bc25abc35d0ec12d4630b86ea968f06447534b279e760b6c7ac4aeb9dda366c74e4ab98c2e2ae2569cf7b1f2638d2563c6a924e92a3659f90a911b92a166808e2d02de3862532c1491cb1292e1aa876094730f3c873494d918a18a446c45898b4e162448b48c3949642c23d5c4a915a51e4e00482b92b311dbe1be816a8ec30a6cabc47458c2e1b92314c6ad0c510b8615c832d05c116ce1b485b28c87002415c95f08b670874318945a8b3753cc22387aa87a30e84033878326660f42212c20707fe16642f343cd879a02fc2cd8415013618421e6c0e307f651c41ed43b7a6ea4c8408b42978cb60fd414b4323a5de002417641d584060e2418d41a383f62b1a00cc99d0032268c3488683079a0c8c37b81d513561a9c35489ad133e2694923969715ee266c4d488210826192c2e5876f0c4a1c54308907f0a6e11540d1867083ab0f3419186f70032268c0ea89af0d221ad43d4882b105e1ed438a86c50b4e4d1c4c08b472c9626a2191c019134607544d78009131220f442086910d76190c4d587a9105620a441787b50e261c5436486c5064616ac2d989a50d5a26b44cf8a65248e4afc29b80d905ae0eda1e6c019084a1bdc32183cd1355190e0ea89af0d4e1aa44d6899f134a19fc89c442583aa26bc21289ab0d4e1aa44d6899f134a2bdc40b907d0faa0db49628981066a2d92212c019079b12a44cf42d385b2398a0eac99f133a00640ea89ab095254444d489a30d225a5c4d686ad084a2694afe93ad0d7226820ead511135200644d186a70d5242a44d6899f134a260430b899d04e202e455c899b2c5a5a244d040198e8a00644d7899d21522604324868503aa269435489ab2cda14ac51c899b24b226a437b8459118507560ea899e859b54444d441d58c3600644d7899d0d221a14b36939f1472266c32889a90766103c22c86f70b524e8200cc00913121a4434286e1003226ac35386a9135a267c4d2861b0ac207544d48639133a09c44cd93b916c62684a1186bd091a47849e6882b10060b3416983351cb5075600c89ab133a1aa44d2899f0d4e26b434886850c4e0abc1e686750cde0754303854923d50f36348801913561a9c4d6899f0d5226941e689a1133a0abc31391ab0dee0f3c24686bd0d9e1b3490081d50fe24b1c4c043cd933a13bc421883f03aa14a49f841d58c36210c41f845508ee11f423f899b214a1b741d98e6c8033267c4ce8643134a1ab44d6801913421ad434893b9133604ae9f291f88033006432189a48033006434886850d5a26b48f4899b23f2205c83e91e11339006635a8009131220f442086870a52) (ReplayFast.packedGroup 6 0x116e0a581490d9102de207845b016e113a33ec4910cf20164014805500e224dc26686a30cfa423c3889417078a1aa47c1802500460b040b547118826545233ec02900a6015403888e9078219f41d9893f231e251422c8def03163b4a351c06d00d601640298055036636844078ea48cfb0164029903b1bc6111c819467980b2014c3f746499da2111c76a464380b2014c7c78da3088e3e1a314c05900a622d22d9c05300aa167e6ff91311dc116265d283b7a1be5a620dac1b5076d14960ba8a8085f7002417d44b382a651d499744aba28a1ffa251c01b21ae445a24ec5cf1dd5029e0bb80a6889b475c06180c10912120c04d864f2a49072600d94bc8023541c00881c887734454281435f87420f941dc432382061f6a170c07f00fa17aa169c31b25660c5a168d2f11415097e01d803919ed09760ad832283c318ec3e587a708b2494208bc40f0c76112a03cc26504c63f2203bcdbb1b6609846ec40759cca05e469f40738c66088c058825280d34ee4991405f88ca11645524047895619e425140458c62093c12a81bd03a5010e00d80870efe084436b404182e6045a010c03f083e0fb4919401b85c2006a00fc5fd0c12095a00ecd5f1c8e09a4726401b804201a400e81e100be007c021801b008221ca00fc045008e49f42c3401b80be007c03b801d00d207848a381e900e6006a02fc06903c2451c168807700f2017c2f34073a05a09a47e8404380d207848a380750042010c020c1e100d20b44020404391da16a4475401b83c2006c039801d017e377400f8077003a01a40f0914703d2006c03980bf05a6010c0228db51b5635ac13082db05b236fc6e8838b1b9107861bc8068808301cc020804700f21c3438585fd0c0e4dac2218545091101d601082d111e216cc467402180d24f1c01082d100d24f1c02fc045008e01dc03c891f0c5a17ac2c3402180422414168890900e601e420d848500ee179c48085a91739008600e82d10042221422c863b03c2222c30f840f00e601e420d848500d20b4c00f804500ee01d4952881f0f4e1f2c225865d0796169c02f95cd03d2220c2c78fa080eb011c820405f803a011402385a70ade56aa010c06905a201d412e84571286097c1b680b90a5601cc03c82d108361214034801b003a02fc0208021008e4d641ed805f083e33c212fc07505a2097446780b900d2006c039801d017e0dd402080471baa107c675425d85a201cc03c841b090a006c00e80bf2a0101d6039807905a2106c242801b003a02fc022845900ea097405c8da884bb010c73b82d305b23fdc16982db201a0784020838d10be352c0bc8f9080eb186416986df0d3e438c22c86190c92103c039807905a2106c24280690036007405f82d3003e01dc40f88170f4e1f2c330865d0b4e01d42268bf1079612ccae6825d03d236c203ac4590c32010c022826504be098c2598c85196a3044638830705b23282034c2d305a20784034801d00e601e4446897f12e6243c31e869f0c2e01d44a5848908be127447c91f9103e1f2c1af8660893b0784034897f0c2e0074446863d0082011402390e5103e1f2c33082910c661ee220ec60f087d01d603482d305a225cc4878927083a12744bd80750a4a147c47c452583c201a44bf8271123e257203ac06905a225cc487807300f201d447c848508b2419a03ac06905a225cc169841d093a25ec03a8073008a011c03b8079115e257c824856f1f6912760348045008e169c2db846912b910760f0806912fe1a7c00e888d0c7a08641afc35f11b90d8e34f90e486bf0a44020804508390b7e16c8f3885a70b4c00d801d00e602fc44f82d1114e21ac03c84892a0a2252169c06911621bbc44e801d10d601a445880730036008403c80bf112a4f1c1ec871111450b46168835d2a2201a446e42d1808201143fe41e186d207841bc870b0bfa1824a2d421b82f205b468a41e1843601a4465897b03c2252c03a804300f2249c28284df12da39ea10dc069119625ec0f0862912ba01cc03b8079256e4e542f6848b12e623e42db8b9c80bf017c6f241e180d21bc40f0836311b907860f0806900ee01d403980790c52257c318836928b60de496f41e183c2216402180471242555c45581150d965a3c47a41e180d2078449381e1069a22e20f0c6f103c201a4433862900860104023807700f217b44b985b705a2086c7378d4712da05fc1b3900685a301a402193950a4a25b473e421b80d223e41d9892683c30abc16f4069893a232c03483690c62516c11088d480d31274034835f0c62086a034c49d03c201a414882de83c30b444674069893a0b840348369129a01dc1688079093a18a436085ed0d6a078432380430d2a18542db865f275e1fe4448878905a615ca2b0c1731e0912760348b3f11b10b46020804505a21ff21e6c6a70de50b461b48069008201143fd88d883c3078400e806911160d9c32181e180d2007444582d1110a188c1e6801d10d6010c24e887903c2399224ec01d00d20da444542d1803a0b4443c43cd803a0d54a2d822110dd0b7e1b4957885a30074435801d00d2222c314887f0c2a18e432c86a300860104022807700f20da412782911196221c2f682d10d6a16dc9d782d385aa0b4a168c01d00d2222c314887f0c2a196435185610dc2010c022804700ee01e444385ed0d6a16dc9c585731c86)) (q (ReplayFast.packedGroup 6 0x41225d7cd4d083e411a003c3ed000d15862b08d3489171004245491b92361ea2469c8d308fa11fc40d885905660e6a210c6190f961e74210965d0cb92eb60048567267d2e760ae80ed03912de610e8b658aca18b43084b578c124e7a455c05311552d1e887853104fe09f43854b1f828e052c0a68e2a958f037caae83d8954b10dc991486d81de19ac20484848aff06ec13d8057080a15fcb1f886d29352a369b993dc9503057c27e48238d2e208a525c187168d28d66c38ee703163a1a4f9c3790735271eb4c929d0675121e26a84872d3126de09486e7030a062c6c8497f81c2021a4bdce391c460614707497981be03841cd497780aa015c18d497380ae081c04349719d0205b47ce496da0125744806496782fe05f471b470581721c124afd35720d1257623284571399256e4f989b708b2271a17ac33d05ea097494a49579a7a39840bc8f6a929b4014730849f201d252e22f898c80bf017c54a845f151d25167828f290cb63cda4a1c33511d524ee0a2814d1cf124e677a8e930316364a493c085010213f2492c28123ae1842490c36f142d247e35e92a0923720bc38a9098922f3eb47f682d91cb9245608a8e7f25de41b2488c1a52705243e4148713251924360d881af121a22a427b85550ced24360d881af112222a423e93ee91a711fc23e88590dba19ac1cd43119b960c446d6481983f645da3c4c53d10321baa363c56907c232ca197c2b9065e0bea1bec69711a50a3e34a87890f6a15cc36381c5063e0bda113c653044e0df40f391332abe02641474909810649ea483d18f15c9241693296989207146c08081228fc303dc3f0490181ea2a0247cc03901a6449a47bc0d529a923d683e95a088571804303842b291e531a479d4c1083e4d52478c5650d521a3a2c2c62d0b0923be15c82f6852f07f414b48eda68e0cd41bb90a30ba617445b28875072923ae2e386a90dad23a635e92e491cb043c18f82f89047137c41148dd8402569a2e7c1df0b9e466a46cc4090915235601c803d007e00ec7208cf9086e38fa467c039007e34fc80984372011231e0748484918b024c0b548c1879e37aa45ec57f1e8522ee2d391949173499489c48b789de5a52445c341067e222c23c855e916b1b4c1ce48b38a424eca458d2872276472a291c523148d006e00d8b78915f006c6f448ab803624ea454c01b1175229e00d88c6914b006caac45838036160a33bc01b0ced228e00d96208593006c164489f80364c7244ec01b2a85226600d95e8912f006cab44479803611e244ac01b22e1224e00d9162857b006c15e477f80361dfa116c01b0459028600d80a09123006c9f6488d80364f7a151c01b0545222e00d9222910f006c68c4885803641ea441c01b238121fe00d91c490f3006c8c148758036459a40dc01b10350cde00d833690e7006c8a5486f8036454a436c01b221121ae00d910290cf006c83c485f803642d201bc01b006d021e00d808690b3006c852485786e205aa1e8c3e507a1215612a8223044205aa423c49709220f8241fca4d06a520e632a865103d116468548590906b51ac37948318036101c8a0480fa3ce065c0c78ea88157022c064872901551c06157870088471864211471180121c420acc05102b100460fa80108773057c1dc400f81a2003a406c051223d15c601e85708c3b1874add411788b2045a405c15103651fee0a894828f6f15ac3db47d98d2e4a5a292c0f70a491d3607180c0892b03843a642c5858a125217bc00905ed0bf600482fc85f3002417c46b380121aca3dcc00926710b8e341868505c507761bb829f03ba0a123b2c2af06ba55023b0c21d25911c4615c944e8cfb18944064679853a58ea317c6bd248902a634a938a800705040014021807e525a009c6192b39003600d840b042245a2003c41f001a1ca4054800700260082314d47526591186004948082b303640ac445d9f3a40ac0c78dfe87874204acd41d7830e35fa0d3c1851dbd060e32787f1054a180c8e940498092244c088c0530eca37f2024c0490222104c0d34111830619e4088806d00d6014c0d98845034a1d946d041a7805201c41e29514830719e43ec8111809219e401480711206044448681830786238c036806b0366211ca2181a51a5a3e3420f8f7a830700a403884130c5e4bda088d6290221012633e87610092225c08888290e2623ec4238357257d044602c92c52272241c83b887680931c4433c87610cfa014c31485310f7212442b2806d00d60164037807108be012444988a9211e58ac0b288a50d76578c41c886d034a066a024c45f00b20124479962b11de44e44148713251a2112024c49100da009431593a9211e048c052816500920d5c0d2818325190126248908f02ca117422f8461095a159402c80570092014c02a8831109a215cb1595e310a620dc35d80b9033635fc6d98d69034e075c088920c8fb3014c22b87b98eca37ba3b0c761116e016402987b90a621fba3dcc5650f251d9602c9067088e41623b0c56500a601543c985311bf63b740cb8371204d1c4633c806d00d60164029805508ae3b4c6f781b3101d1a8e02c80550d4519f633e922f12f2015c3f588da8d471244266467d8cfa48bc486467d8cf2016402a922f0cfa124448884cc8cfb1b04036805900a601c429889390a06137482a467991fe19e4298867d1229) (q (ReplayFast.packedGroup 6 0x33c466a8d2d191207cc7e74d8789f6152c67c81d728fe055401881050a0242a492181e9070244726c2c38115d5220632c8991121213ec2a58d0319f219646b7840b110205540d34909880e152448485029af33a0c32d8e769ae7061c6ef4d5f816a0934a474991932235cc6af4d758716295a6b9c15b0a862e3427e91df0a4d357e6af89909ae3002417386d69adf419c6b1cfe70cb641ca6afcce104b926464c884f909ee150c2a58d5f1ac6075c6b5c0551105358e4bf829f221d356e6268d279a4e356a6afc9910a86152c6af81a721521f8a6afc9910a92152c1bc870b07361814a6586d11aae25145428d269abb57ac7cd4bbf979a06145df8e0f1a1e2fdc766499193222d1e4658526932335744c88b4707021d8e3858aeb0c0e05543b149919aba44d43c790a90186264432c84811abe1b345428c309abf355c4a281871be526464c88d5f0d9a2a126afc95b17a24c6c0eb49919322256a6aeca8108160e0c1c686d70e161a14303851a9ab736540c58e969a4f061c0c28d82946b28d46938187030a35d2693cd9703223a620d3c1a71f3533de7508d9d03223bba635ce530cb63a0a609cc6b1e09069e0d38f32936f50cc60946e79f2239dc0b68f2883af33dc4db81d70dcd2f465e88f9a8ba725146ab816d1ced01e62e9808680ef01e403b8d271fb13566729816d1e09352673a8d4902e63c926abd0b31ead33c65e68bd919e135562cc83189a8f1a3418c4d339d4a065c6d04d2d9e4a06147694cd599aa3c5c0c28ec6883b180c20e4d2ba4ee4a4267ed2771a51105621e802f082a543a675c41501452dc65b88d3b02de3c325b8c17119d5086e5b8821b02de33f2694c5ff0c1610ea5efc5ff0c16110a4c8ce510cb62f7a4a5c94b1321349e1348fbc9a4b0ae417c4d1988060e92650c68b0d12328268ac1751de50af615e82f89a2305e44ad4c25809a309267cc08519f1341e028804d1d3d340e03f807b0a01340620585eb19f302042804cf7936e3a4241cc1bb107108c6121823099e338d46968f611f1a3bcc7bd8f85028a01445fb4bd1a326387c0b78d06836b05cc0da4a8582aa52e2402c805150a2f446888e1096e3086c70a402183f60082595cb2b178e2dc45e0816d178933ae0be8d1c99d334b40bb8ef299bb2f3c6304cd58312063474a407980f201da669c02d03a5333e907933d2315025e04b80b4999b17fc30682549997545405a4cc58c024a1265dc5fd2c2932e665d8cb91c6932ee7b1817d02f6341a65ccebb1a59311e32c8cb897bf3e64798816d1cf925766238bde92b719644ad895d08be26c265cd42d281509261fe83de846b08d41244cb585b215c2659c633088132be07890d0813b027406246958c2a1a5490a93c8846f092c11b4ca98c0256b2593cb271c4a38ac16a8e2c85bf38a416f8f4e9817050c6054ca58d3e0d4a64ac051009e012c6d74bcd807600fc01c8d028b73534499e8c9486070c0c347860d0b712e9e5e68ba6984b01446124c5383f607d471d4bdf97be381409f8e2a979b035c6294ba798a6036c0698d288fdb00ec01e803919f116e614587ec8b6316e42df85b1174d2bae5e68aea994707ec0f78f46994304344354c85809a3212644c0d907ea45da643c03f01b23222622c04d190d2f2e06b8c4495d72bac5e58d85032e3a12614cc291889327e0c2818d1e29311e0a18c46993707d40fd8f3a9853036c6144c978096022c01c917a992b15ac3474c9383ee07fc7d34c8987da45da643c051009e3ac2642c04f009635ca63bc04d18ed31fe02b8203010d31f663e8eab05b63ada593cb2705ae0b6479e4c7d85ae0b647564c7b9b823c140c88eb498d73d5c0c28eb4901f203c6ef8f7503163b22616cc6b185931de0258d7098eb03540648df294cb2c7c5324c739d1e06347894b8f971e164a638d0a9221d2f7e0a2814302763a6a5eccbdf17b131be39b872b29a925fe029897e98d731ac0c381851aa931ae70281911ab12f365e58bcd031e06346b74bf19ece3dfc5f88ef71f2205145fb4c5b98b641ac1f5905298b70fd41f3905c98a7314c06880d91a65314e69280d51ea131466288c5301aa033c6744c539a5203246ce4c5181a203640658cec989b3bdc6d281911d5131260c58dbc988f052409e8e0681bb014c06e8086988b4c1c9828db8971f16bc5c740638286018a61ec40b0a0530ee7188e0b0316359a61ac13f1c1d30c67948f91030a3b5a617d21b01e130560a18c14985b355c708818b1c0530a60668d9c910317ac4408086885f10bca444c2783163a32612c04b1af5307607a812c982b051c09d8ea2982304f40a58e0c823b014408e4c0f84c209946ae4c078c5a1aa48484c0582aa140a600c03f24652ffe257892c97fb057ca614bfb872208f417b4bf787da45e2479c3ed074223ca5f9c5ff0c1610fa391c0fb0e452fc6028804f1e912fb65f68bf103fa07bc7e14bf197da3eec0f98fd297db07c40ff81fb1f7d2fae7e281ef1fa92f7e0f981ff1e8d2f667a581f11ec92f5e16b82db1f512f569a5835e865707dc1954805950a05f44024bd182ea05dc67b4a859a4e2a125e6ce8b1dda062c6c54bcb979606540c481931ae12f2e5758187030a35e25e4c4bb296d2f0e0b7816d1a15292e5e18a4b030a3602140c28124c12f0e77a8a4b1b452efe0f781fb1d5d2ede8338d4f083e) (ReplayFast.packedGroup 6 0x9be1d0826f07a51b4625d8c870da24cba626c8d70fcb1f940d38659189a142c4ba859e989b1f940d3850b0fad1f9632c87e51aae2f7e4ba8c4c8fcb196470a87e5030a062c4ba8d948fcb196474b818712ea360a25ccd7125dd069e67081a6888700041d6935117be120212cc4bd198d069e2218e29034e102c12c41a78886382c0d384b929461f9499144b9888638a40d38cf502aa37220d3c4b91c1638a420584430cb24d440d38e0729465634991857b0a265452705d0711c1638a4221865919ea56340ad81a70a264e4c3b141a7897e069a705d0710cb225d47054e2d81ca424a715c5c12059343e6908d0f03263512707ce6b1c46064c7074e299ade110c713c65914753846248908e8e631cc439ec73d1839110e22184bf0976015470886cd26f21edc44e444388863844369839b09ea06cc06f8e19a0523b7c0cb8dfc9c2b242446bc4bf0fad110e1c1844309e6124412e8e110d9a4df470a8e0711ae1d8a70ad08f1ab64c6c3b14e11888635ba675c97526a233ac24049d7913e0c5a49bc93713ad001e06a8006907f18e441f459b87ce166a532c14314c9292e0b28a4a8657051419546c78ace1b1a706c6172cc1003e0bc800e83ab0cc40ea4e0382764db2542c1091509307609d8c1c992707ec6494c1182ae3fd2392c143182110460f68724877b10441de483989de565a0e7c5dd039d08061008838894725dc2514de9843a551a0e3c03d038d344601d927898d7056c86547ab8d2e1eaa2cdc0d50b350a5e06d829691af31ac20a8e0288873384279865909024d442488de90826423c22195610686235c68844438826527470683350922423c9a0816b293a104c36b863300e64cac2214e0d8d52514c8604e0b897e1fda614cc29203d341e6788d069c0f1a3c9a08a849c074d04953816a914f015425d88a69bdf1a3418b478d9f121e347bf4de98fca12026f2cf4f028a38a26f1c4071bbb03b42444dd59d0237547fd497581c625d2683c95d1c723d9c7c88d071f1200ec0fd80db07ce43626eac2d91f6d36ae76f902903263cca637c0d518dd1f5e83493491fd115ce3eb85729937326c79c81f71e9d0a1e2fe8603050d34560788daa8b0b161468a8e3502e2387a68ac58502f634522c2ce5f1ed205b478641cf839e16126e8c03b237d33be6b48cef02e63642409c02d0382204a6e4cf9d1e6a06147704dbf9f36353c0b78f329b7b102c9fe85e29b770cf41ce4d599ab23d5a6dcc687063136d606780db1b8111262249512924b249480e4cf781a603547f1407580ea3db25e1d1af178633dc7114cb59ff23ed473f8fcf028a32d2624cc491ea936ce0be817b1a1536c62a78480989331247594ca387e20fac81b4c878286052472d497b92ba25ec6518bbf1e163c6c0fd8c869a1b3ccc73f81731a9d30ee61d8f8f02f234326d5d41d010d15d62ba8f6c9a1b34340c58cec889314ac27d852b089132f60009177190e0f9465e4d6b8d06448436b4d11a15a0e6a67cc62d19a50ec68a383b11a0126460bc8d348893249c9e38449291a2642542c093068a05aa3b1cf9b1a9e419c6888e7e889335ac3b184490a9615242a18a851a0633e498d837915d651fc0aa94a5080636aa6b5c449150a152c6d784f909ee152c19a83791ad60e6a6d7d31b1ab52a163b184490a92150c21e8403150a105468180c10a020554224854b1ab52a163b184490a92150c21e83ad0002100c6d7947f150a00cc35483c49b5f11243b185490a8610f4201854b082a42a40628d5a8893112432c878f12e936aeab6870a98fb196c700444989f60cd42244b2782da05ec7884449a5da1d8c209844909f619646d78a570c6609041198dab072d252e31982390c21220609d81451d79112627d892711021e3c224876325da252ca65885908064dac38583851211252e97684fb124e220485487630cb236bc52b825d221e104c5758c27185a1c1c1c0963f100a0bd44a58b2718fa062c0c28d949b5f4bb44f9421b8436389a635d08f087a4ea424b840324e1174e6ab89450ba605b46354ca39efe34c47ab8ef719462fda5ddc6830d161a244424b3b97762cea6bec97b1afa46b26d4c17302ea34fa6c6d1471a01362e31982549afb25ec0b68cf782f2348266acee31d6a196c76b4c298cb640b25e5cbcb1851309e67b8cd5030e309a66acd8d030a35f24c8c33506f23402440d47f0062041419a837919a91d8e3b18da911020de497083971a5a00644c847638ec6150c6d4888116e252cc6c58d03016a00acab281d69b1722046d487630a862dc42a484f709f2362c1ce94cb1add1d8e27d8b470f1e36a41bc87630e1619540614dab8e0e18426d4c54b25d9366e6f98f2903223b5a6cbc45913a1362ea2188829b0b0cd41ce4ce984fa443a5b8cb7119d23da24c8ca85061243b2021c0e7008524266ab8945030a30c4609865b1dc522064c8888102b6242427d854b2962048401591371b0934b66788ef71d52064c7ba49099102056c32c8991121234b42a194c91add361e6ad802b018135e669a8d530cb6352a696c99109f5340685482d299e333c478c818d1d2d33c60c4923e99ab164418a450380e201b42814881910226442a184fa991335e47294881932213ec2a5853311021964484824117a2361c89b910f04fa09e4017802b228e55f4b5095651a022f34622838b12ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5426984b9096a19d422a8ab5232a1a448f686e8896b18948d585d50b6223ec48c891d0c8a186c34d84b48973232c55f426786ca12e4137804706aa099c33a967908f618d419a909307360db452692be84cf09bc27a82670b6112e6137825d09ea13cc1b282670b6219d4b2c847b10b21b5c00c88cb06ca424c8f98a2d15b22abc53581a52bcd011e1ae8046882b1b3420a44038cea47bc201404786ca12e413789af0b8e2b0426980468bbb189c33a895123de4d34a00807d17a2094cabb83c1231e4d8c0e94047954229b41b08115103a1ebc02383ad0766241a2e3cac109e613d4137825d135e189c4708adb14da2ac42d88115034a19d48cb847b23de1134af28a2e8b63189c2ea88a908f602ccaa9936b0c121586a3c82528973232c57c44158e9612ec840427f8082134c9778355082a09fa222c04111962dbc506852709a62454545426f86ba09ba201c33527e509be3c9804106aa134c1378403082b2aec0cf8ad524d24afa201d2ef008209fe55d8ad514ce26a408a81a51c7109be02088cb15e109661b78a2883f32e5c4a74041808209fc11d85650ace19641c5838f14ae57e42d88403000200fc2b285670cb212b463c8cab18ce57e466881f9029211b45c7846504de096467244038cb2295c203850502aa1fca13fc36904fd0ef68ea827484ff010413f8241071e0ef4293825d0ec509fe0208381071e0e2c1de844512f209fc1fe840b0806105425f9205226e443c98d802b04f2427425c44158082481caff427f80820ef41c5838f070211143c3897900a6196489b9207221e4c6c8ea827f04f20a8c0ad84f502aa1054aff84bd1a564d9425ccbcd19e2383c25c8d0e8983062481544b997b22fc2222c445097e01041c0838f101d11160208381071e11721dec6590082101c4ac42618d0e0c520d3c4070c1a12246758b448083069c02082610a163392135c5650ace196462395f884c309ac32c804104c2296c4ba8de3167509ae02086890d161a0c25f864084c319640d3804124ee1a0c2ff85671b7a44842058ad712e615943028445280e09ac465852700e6500c435425f80ba2cea055d08904c209946db4041834e0104055815f19ea0ef436688cb0a4e124420992a72126097cabb863300e64cac94143bd815601040af8cf511960ef21e9ce6b1a8a05cc78c43d18ac2394a1dec0ab0082057c67a95ff0f0612fc1c1834386860ef40c981951b050ef66ca81971d2d0d0e6ef8ec903223c62020c3bd008202ac0d386590686102ca518cf52b1a4c8c552824701020554315858b047217ac34284390a1658c21a1c1a707a60ef4055804119ea05841cd83430cb2102c04085eb02aa56340d3862b0a16124420984d11476165421f857b2bb90ef605583bd008233d40aa8dae877b02ac020840b19ea0554a5183bd07a20f0401784a38182356a1e8c0ab034e01041de8cf502c20e6c0aa94a31ab610a414080c3050634aa1dec3bd0156010467a865902aa5634a5181a707a20f4e1b4852687a318ac21f91d51ab50ef60208e26861b0e841f283d2836b264472940bd8a3a106444c404180822d1c0d3404181561b34369840b034e196402080bd08620ef42f383d10a16097c04f85970b2a0c340da43d1834e12e432c80bd09ea0ef445584a2877b02f432c90fa861b2f241cd41b59a8e1342078c187030a35ea06eca4b127102f605586cd09ea102c07880bd034e12e402080ab0cb2102c07885e70d9a31ac36984f50d8237246098d5b097a0374683961b061a16949b5865329a600bc06240f181561b3410680f100e6097a078c1b5097e12ec07881a6836b02ac36681b51b5e024c12f41b5834e06d46ad83458a16167a0dac0ab0d9a31ac02083bd174e081c10686d309ea30c46e484bd068a38e47b38d311dee3d340da8f42868b35f41a243bd8132097a1a2c20d11aa081c0f5807d08160d14aae94d2868b3114609895d177e25ec7908f1b08be0f4205ec25f01260d12020c0ab0d9a010431581a7086e17e2020c62b0156171c2ee86cd0da613d420581a70cb2010425d84c101760ef405e88ab0972097c5e4809f265a0a1432b44b9897e12ec078c8cb00c102f627a8055010e02f407840418156177427a81a70cb20104455859f0a16128e6938bde808302ac20585c718d618ac2ee841b0d9a1b4c27a8659068a01046788d5b0502104cb4486110506195a1a2c25f013232ba12fd34102d60d14acc40bd89762f2445387b7017a026c32b84a2817712fc05d404192ba097c7c88f571c723d9c6988ef71d5223dc0fd804d0e522fdc39a8f7f008222f205dcbc90e1902ae05d8659015628ea10bc173128902ee3eb81a70156528c849850b1c2902ae27a86d123de069c5a388d70da202ac7168d7881571b446268c7d034e1e0c055850b18f502ae67b86d1189a31f462d84b91912335409d804d0f06106c01d84ad0fca085c835905d01561c7414980bb2bbd085e67b81a70972322409d803b0cb607f482982170e525354285894498fb1344342838d0dad313625e87d68fcb31f46f9478389ea3242368c7e5097e1b447ce426f80a21c6c033875b0f0609ba5f6c1f903fe2fb417f8fa487a301441e846d18cb23134240865909e6069c62693530fca130425f84b9095a106c216905b0da241d47f48ca303fa035c0288bcd0e321c6c3c5875b2096) (ReplayFast.packedGroup 6 0x40ba693d3751b4d17461f783f7207d01e62e880789a3f0fcc1f690029a1f2f3c62c4d079a0e49b2684cbd71c7a0b5472b41bf837e0d42409c1bb1025341e0df953e99e3165432b4ceb99d605c40bd8e1a99d73bbc0ba8e3099ab01440258dc2995f0fcc38f4131824e0494977813099573c3c73081731a7910e61198438994705cc72f4c9f9cb63c2c0b98d38992332447884c9382ae5262648cda91cc905860b084fc990f3e5c5b38c7c94731afc51c4c7da0da41bc73d8d4d0a1605cc796448788be121a639d423024a126484741ab835651ea62dc6b50d262bb2626cf2d22323e5a625ca2d06ae285a622c86f072918560b68d688ae718542b94c29a6461d8c681855c981f14042ae43dd806a0f725fac2b724d92fce85e87b697e30a442d3959e8b3b194c2ce428b8ca60a2a34ac5b70d292fb626c962497bf1ebc3ec4bdd9eda34fc0b78f1097b32a245e14bc99a9e404c0bf8e7e8d8b1a4c3624bbf86ca220c6dd44b7a0ee12dc9694b218ac62c825c9d68d23c12df65be87a8971f169c5a54b838d6a4b925bec8290e264b8a5bcc0b319652d1e441839a94bf0d5c52f420184020bea49bc8cb126d12de09484b6968b490418e46a18d420762592c65303c318640f045cd8c961734a9783fb29f92c66030851696131aa49cd4ae39896318256acc0d18b12b46327829d2aa12afe7328f6d02da3c424b8cc63183205e45ee496792e23cd24abc96712ad1ede3db901292cf259c697817b1a112ade30086070cd92ad634286d6956321ac28d4aa59a6e39540b98f0694ef324c53b8fab03ea3f4a4a5cc291fb924764a58d5e842f322410b8d7890d7180430384132add1d9e435891d1ee5022e04582630ecd2a2e3928c151c6529f60f881fb1f8129ee1ff948512e529de0fe8bec94e300041d68bf2929f253c5384a75810601ec2444a73957a13745594a71960e137c5884a6b94d6137c26a8a7a94d729c426e8a74923324647788f6f03263a8a530ccc519764ad4956901c94a72de410e94048ecf07ec3b3495f92be3e722ebc5d90bae021a48ac91514a63dba260c4c11f39294e48a8ef1032a367a053c0a71e6919a68eb86690cca548a526cf950312408a053cfe91aa23a0480a8ffb0a4a4b640534a4ba2220bfa435c91d10d528ee7978edd0326409a4d1c5cb1671264665d955292ff36e436c497b880a25ca4bcc141028e38223a6c74d005e535a4accdf7030e3caa355c95903121aaa4accf15031e364a48ec91d12b125d6152952c92b3327c74948d981de19ac46c4951997654ba4a7c4dd09aa2c2249ccef71b4a06547ba491d8312061476249199d8231ca48ac9151e26061c6eb49158312063c6c74907a056063477048fb8442450a47bcddb1d8a062c7b948e1865a0be246bc2af1b09099e1338d331ee1235656c89a306ae298a45ec6dd0db21aa49ce48ab89aa27aa453c9df09ba275244cd06d1dbe12bc82c486b9dea064c75347e59f3605f46a747b79f3605ec73f4787ab425a644f54783882612023b5d28113511d8e07493228e6b1a7453b470d83ce0c6a368c25915e51abe004933e8d371a7434d869f14e519c65d989988c8319ac1ce462b86660cc404345f98d264b3a2eec6030511171e26f8b7c88f7187c82f447588f611d404345b1810659a210fc21f006d15062c98167156912e630086070ce512d67408d5102f23e72226cf351aa205cc7404445816611ec023444386f2451c6808a5306350ec61d88e371a5e05cc77a441583fa07d40f78fa28807303c72582631ac10ec61d88e2102de34221d8c17902da347a195c6050bfe2bbc33642a781c61132150ce891b12062c774427f8816101c338426784ce06340c58dd884cf3b0c0c78d7e834f102c2038674808f1894133401b9196069c023868304fe1b5c15586050c161a2c2ff84f509e60a8433991650632006c25f8bf5065509fe3698b82834f2cfc02386052baa011c27994170c1617fc0d3844308760d9413f8444834f13cc02394170d121a2c293836525de0a9c25f850b021a069c5f98e2d26362cea153c4f3008e35d429383650c6e0ec4aff856700824dfc24786830dae0a9c56b909287630cfc42c80b3110d0a9e6ba86890c1a17fc34186d70736169c610836d04a60c8c26883cb10010a8e297910a85430e2c1c0897710dd0a7e15082a7010d011e02384f509e60e3c1c083b1053e0a8c4bf8055101d0ec6023838f07020ec425f910f101d0ec627984f5008e18dc441432b892258ca137c607083232a4a26867284cf4dac33940bb8eee0caa023c04701760cd41bc91950e1a1a1cae740bb8d9a1b4c05d83790761011e137804709ea100c20a804786ca011c137825d04ce12e48aa88cb0a4e12d42a0899e896b232c29385a70da639fc7fc8a61156e0b64b3e4267808e13cc13791552b96232c31391ab0a4e097402082670cea25449a69401293e01f406380e304a60bfc0e98bcd006a0f6c64a84b48a8313d427985dc896b3f9c8248e7f20e637f47cd8fcf03fa0fc40a1941284cf09bc46580470a4e097402083550b4e175413384b5152a2d2c56844b58da61b041aa84d3257e3f9c73f8ff9104205140fd871506521dd43b58299164a036c2a042678baa572c465852704ba099c4fa8b1914fa1abc5c94267919617542d38a9f15c60ba4557404784de011c133836509ea)) (q (ReplayFast.packedGroup 6 0x29ec2ca85ed042e18b411b8095299e0c64343858a84a31074644894502ea196a10bc5eb0bda369c2ca8b64839b34cc88a927f1922093c94082170bda15e499b8d130a4d027e699845526a632445da88d505a24a02008c369058a02b41c1801101ca202c98d8342802336f41628047015a0e0c04f8aa5222a49fc1bd8c9f07a20f4c44380db03f6073420d84130c6610fc63e83f3029a071c2f585ed266e59542b687ed04a61824ae382f3243e1c7439082650e521d6467980111b5907360568dbd0a4e34320e3c2170d621b0c6a98f3702e63a0a056c047058a36f4289850b0a22094407280931016424c0e3931b015a332c9d9911524fe404c8338e7f20da3fe412a88d507e636d416b85eb266e32d40e68a6a883b1ac494095fa84ab404c6b79280838f0b141288ff502720394849850b008e44546de8383048e4c6c6ee9067205239fc6fe906d1fce3ed47fc83f31b6a099416c81c684a30b146de80ad0a162f24289850b196655dc88a950d04a24334a4684c707822edc83395ed1bfa41642238afa84a30e0c2858e18815b011c162809fa22a3772023c2c5013e011c12a841d015a42348538d3c815b027c02382c501ca06cc21385071b7a107412a813910164c6c849911524fe02b429841cd8b321332056c627072a180c33a9551149e1fc41b685a70c9602b42f4857d039a133412883cb1aa2149c642839f083620046cd8fef119e347c80495e11b6a29f49194427a26a21aca8c441d84aa0394405931b222a49fc1c184b9065645446a7891c84ab44542139519037b10cca0040479b1e011c04f82c524fe33143138cbb049e450c0de81d304aa2544ae9841d0a4e01244394255858a49fc0238cbb0c4e331404f91151b7a224c8f7806d10e6141c12a83948b632d041ab892084ab49fc1279143037a074c1118cbb0c4e33141b6826d0e2e53dc2d38255006e0eac1e588011921011e04f82c524fe0e0c44385b10a122ac43c682350c96011c88a927f11260b4a3c6c509156249fc4438627222a094c3048603112603b480e83428b6314c4a8c8e11097211062d891ee813f027c4628025058a0394849880b0a22144cabb911524fe1104a28878d046e192c6d7478d858a027c462844102120394849880b0a2255dc88a90a104da14c46d78d5509991106462802501ca202c04995770706275a04fc5132aee0b1493f88872a7a027c4c8850b0c4e144c22093f7222a49fc1c195510c0619d43258253015a35442f481cd29b601dc5db906720b258b42238a30813f142c6de8bc9058a445493f88930a26221ca9e83831a9e0e0c8f7806d222a49fc44988870c4e55dc04f89d6858b36f4162850b2bae0b14285839b073a0c8c98d87f6858b36f45e18d270a6212441628783090210cc28d42c5873a0da46de839d0736349c98d8531048e08e46ae8a7f0a12149c5ad8437016235ec6ae852708361b9c2568377058a150432b8d2f292a225cb43923d0f19349e6de8d271785011e29380472aa5349e1ce85310922349c1b487569a4f14c424884b90a3619d498d839b073a0da4aa985270c0a02cc6ad8055296e04cc6a64cd5897203a443544398dce10e43924ab18c4e193c5298de88eaf03a473391351561002e14c91a10ed21d5c028804b001633546938d6498a7326c0fd8c5303ea05b477c4dc39dfe393a6ded42316ce36f46c78dc31b7a149c6df4dc3a84636f484f8b67024a049c1cd802b010201ec4438dc321760a0c6ad4dc3817e356a6decdb31822427c1cd8dbb86ee36e66218d5a96a701f40408b529b6703f44624daf87b6369e26685309b3f01042244d2199761c2a2c8c3310b220c725eecd2117b90956127962304a9363e1b48c3524fe0e726c4c4b315d535fe072961c9afb427c6ad4d7b897e356a67cc02b024930fea2f824f14a602fc67c901c9813302462a816d187d35d609b8031020a4eea552d4a32125292e5258aa490032ed440086f69ae33584a63465b8cb640326b4c6b5274a1b226b0d2b50c624284a47465b8cb63f5a6afc37f197130d685380449027204c0f4465b8cb6405a440c88118691a9e01d803f1ce10f3635383cd00361b62690cd212c7a3bda690c17102fa34826a8c6750ce60ffc32583da9a9f192c1694d4d8bae1aca69ec675298e00b4a0f8a4e9a7747247b34ae9aa5234c253fd5f915d229fa593cb2702ea3bda698c0751b6634c40bf8e389a7305c47114d3788be297a699ce7f1e6605d48094d05827e2e825b1cd0516c534be29a91191e59348e0558fdd1f8209a46e04d17a38e1332023c64b008e180e30191a499ff12e4adb964285bf379416f40478cea189c02380ad04a510e61f483ef206d039e07384389497292c0bb817f1c2d292e67f81751a2d10e621c956e83830704ae042518c4e292c1284d1b8b322ce2689ccc5087d10763fe9143015a107267dc1fb1a5d1c961f683e72061174639285d09947182c4354a5f94be2aba1eac3d50cad305667d8d2296b708e41268610963f34ec6518f0c9517059c5ad403d807600f471245d1982a2a2c0a08e0487e32c7c2e8906107e240e253dca7b0b320b82682cd131a0a05bc70e4d1382f205b468d4cfb9a2633ec0b78e129a2705e40b68d129a5f07bc72442df9e8a3ce416f8570963f0fcc6974a6594ca2c7c7af8145029238ca697c3ed07ea4112695c3e907de) (ReplayFast.packedGroup 6 0x13e4422886e90d7233c30285650bfe159c3398a4510d6006c493486b919e0cd430285ff0ce62944426893910d6225a49cc6050aca17fc2b38add041a19cc5224935919e23be2a18ce4912f010c2b385690a6613bc2a196a11906000401f8c63194e30640a28cbc8e2f18342ff82528b73319c60f8c4f01ee59da172c7171902320a105c001075a1a242b2868304160b942dc446d88da000401f83ad1882027c38d90af0e662e6c5e0935f1789221e2368c5501a62f1a426c46d18ba036c62a484590a221341d98844813f027c00041ed98f207b4646457198f215c46464303860e0c0a435c939162e07d46364727a30e23ba38bc05100962fba1e6c00107da0fbc664416180ae32041858bba812751745af4043910e233c021815f23de233c021815f110e4ae430285ff0ce6010c46788870aca159c341927f148a4652021c8cf02c20f3404983cd02c2010c46788871282529c4a243cd919e05840ad8043080e221c17dc01b09f90586021816104da2284a948cad18c205ec60b42518e4e1b5a0b0c8cf110e010c203801b05f6058412882470e2e326400085670ad25a8466083e509fa055461580150272000401f8d6b0cb20aac44b91a085f70bec4b8895105f7221c4a080428127529c43940438126010c49a89f28127339446788870126006c05688a08127275c34180430dae233c4438001075a182c17d80930a161e3c66542fb91421814298837f0e15010e67282fb119e1b4c4438001075a182c2ff8043087e28c41e6801b0a4e21ac66e4a31919e0bec0ad840b110e13f2021c8cf02b6102c36988870c0a1a2c2b285ff0ace1a0c4f9880109fa010c00d867305ee083452249f3a5de233a17dc2fb13af09444a8c50b16550bee46786d30d160bec4679415110e1a244a884bf003644f445089d70a1633f24ebc8cf081618142ff8683288652cc021867315ae4c8c05a802b28fe2cea4a8d421119e221c00083ad0c0a18342b285ff0ace249c522867312a234a457187172721254630285310a161c2c1c088a0912f225c49c4945a322318217dc2fb048e0be24a0d2b51ccd24fe5f38be902da2f8a49ccb17191d2486a5980dc923b330c5fc4887910e3392477cc5f0282308a467c68322d5228656a8c0d187205d4601489783ea07bc63448878d0633842a1916a90e72f3c6878bc702ee30e2435c683294e55cc36c4835820623122a0d5110a812006012806d024115062a080108fef03a4219879a8fdb12a4539478d865a23ba3abc593127e16ac4a0471d915e182c30682b1053a142c06180a284ff18142ff827e8e2f090412846c380e201bc2dd465b98ce307c0bc824117c118b663395f9034a2e422f6c41319fd17a69b7934b26b505be78c8f7502de35122e6cd89073516461f98d2a8b1711d4301427f897e09fa2bcc365002115063c9853088f718145ba82af2842589a213ca7d17d510767c58f2302da39ca199c939031e06246ca42d19c2214c204ec09d0c2109fe13f8c0485430a841688d9903223a6a168c187030a35da136d437178e31640bf8c0284ab2d1418b425197b63182008cb3f0021072607690b68123224c70c40118122427c008829b055a20940e48db90122094400882ad104a07245ee4251802202441c0838f03920a6c156909f024a00ac05f8aea8393508c048c01104a20244075880b03924c6c1c4834284a30044048839101d6202c1c4927f1b1a004404880eb10160e441c482512a064b32128c01101220e3c14d81c90712443c16841c981220044075880b07220e2493f8d8d00220a6c048838f0a164ecc1c49029058a404a048c0910392073655f8b271a7238e20e4c091015b142c3db4095900a142c65c4091802209040238bc2802300440568d7f28120244056931b2a2214bc12a8011066609441cc83691aba02540e485d309f607320e4cc3d039107360e68c4c8123024412a801106660944056839906d2357404a837b04da174c368841506164c6c5754415a6360a12136cd5d0a0e33d4136931b050a14c41858a7b09990dee7ba8e6b02da3c62136cc431aba02540e4c6e70a8234bc49c40958a0e1d5a048c011015a094412a837b0122141c1998331073219d41b48b850a6233d404a80b30a4d025633a885f099a01546a6932e81230ccc19880e9289a10cc0168023012a024486881c9229e0f8c1fd84010b9a490464a8659073209b41aa824706d218d49818d590156105420e9445127110762c98a3315b211ec524437ba26a3354a8c425584a200441848dbb0159094628587b7002202b41bf80ff918a040c98d880e815b004412880ad213e487401880ff04aa0e1c2c840ad84a200440568bc3070e0dea056c2510022142c056804706f70e3469042518022094412a927f2c3a0e1c1c680df281230d4168cc9107a62284162c5b11769095600894091786094600890bd0a1609441c68bc884a3004485e8046815b0e1c6af4011802202b4297927f06f2451c38586551a0208de0a88d74842f10cc24041cd8d622d5454541c7818a59fc06140ad93e6004204fc3e507de32fa023c50b2bad00461628dbd008e02b4008809f222a4234a938aa524fe067c85385ed038e531c6b88631005a20d20e3ca4b038e321a04fc011015a011c162911524fe067c6de83951a660db42848507013e0734072880b2126094457785eb1b4e))) (q (q (ReplayFast.packedGroup 6 0x543e0805d0a9e30cc892405d8002005434487c100da01c40218c0e802b010c00086c300b2015c03885430a8a0cac00a8a5b00ba07e46738cb1047a05f4a06405d8a8a010c00086c30a8601c4195801514b6016402b823b03f100567cf80430d86016402a85650ace24bc4aa8961177a2a1a000cce500ba000407587fb0ea50006051805d021a024c00a809f0002010c6fa81ed047a010c13594270d621c743f940018146027c02e8093287e010c00083ad0aca09ac157889682c3142c439410d813e0a74051c0a30a1605c2049c0a30bfe1a0c379820b01461a2c128809305f2517a049c05d01460054058820b04a20a3404f810d0126149c285841b02c23234633846d03e6339a086c0ef0219094600a89408417005402e80a30162027c14e40b180861a2c008826d047a0bf2051c05d071e017400a80430af2027c051838b016237d411d81ed808600041d68565284e2e244fe40a38a16028a086c4070efd028e04f80b1051a01741208015008615e4051838b05660a94155810d106205548f98bba821b010c0008567284e28144ef8c1f093e4bfa058c015008615e4144809f8ace159402e8043055e178a02ec05d013e055c00a91ef0162017404f80150086043488a9456821b17fc302866f0086296c3589427287e304438b40b180ba027c00a80430ace15942f181570c0a17fc8f78672813f027c02e860d0bfe51041ce409f802a017404f80430af218142ff80b10ce60bc44b4860d0bfe0d94129843316a5027e021857903d90176086805d013e057c66680e5290507b62b285670bc602c204fc09f002a056e02186050bfe19bc31680b0821b027c00a80430af202c602186050bfe19bca18409f8086017420585bb040e00542b385650bc609fca49931880bb17fc302805d002a17fc02186050aca159c2f1867312d20a344a0927f013d0176337805c813f221c02185670aca178c04986050bfe19cc4b481eb17a61964000803f013e320c8d08c9c802b00542a28ce48147010c32d9430802b23bc00a405d808600041d68b492bf2010c2b28567150607b200ac0151512028a00ac01500ba028c345810d04bd028e02e8015014602c2086c38907220c5a058c68b199a517c1c882f880bb005434580b100ba043484f8bfb04a9043605880150c0a010c345810d2aa62fec1c8823d14fd043630685ff2876082a02ec01500ba147caad405d802a151c34484cb016201740ab804300020eb430285650ace15a4aa985e304aa220c1f0840c81630054051c38d071e082a02ec68909961a2c2b38569021a01741f08c33123a00041d68b49165900562ae80b102b600541288ccd16e650fc28580a284a31a2c470945e8163157428580b082fb319c0be8be0816300540ad80b1199a1fcca1f8b728163056c345801510e61a24341888504a23204674831c802b02c454480b102b609543f9815b0162476c02186050bfe0054336943102e3319c6588171189d00560ad80b104aa502416585650ad608f439380150c1a0f3402185670bc620542b842558c1a17fca20820a8163056c058868b07262284128823d05fa095414ec043051318142ff912884ab1594021856708f6178a128c043000218142b285ff0ace19cc2f1940d14b6335c60d849f13b902c6058850b0ab907b602185650ace2a62058c15b1142328402186050bfe02c43f991290086159c2b285e30d1617fc2b583850fe20952058c0b104a1056e2ae850b02b607b412f838b0fe6028e305860d115e028c07084a50185097e30685ff041650fc12941ed94e2157402186050bfe159c2b4850b0a520f84595825105ca44a45388b2b04a208ec1e6804300020eb42b2856715de178c03f829d154e030c6288b4903da16e2128c0430c0a15942ff85670ce6178c435415b82b62e3454487f30417010c30285650bfe159c33985e321d5056e2ae815b0a16090420d8093079a14cc0218001075a18142b285ff0ace19cc2f18a5b0d62509c105825106162d0c12f804f12a62c74645425f8086159c2b286050bfe19cc2f18a5b109a000401f80670f2a11c466842518d121a2c086825e82b7024c2ae85330086000401f86050c1a15942ff8567048252cc339852b0a1614a42f1848f14b61ac421f9427127e26dc6048b3b167e0c2c18482891686096423786c6808709448b2825100da00940ad8043071a0cf45ca883b024624d2128c25102b60bdc2aa90aa85ef09440ad86830daa2e7436c4251919e056c34182f71272233c45a825105ee21140ad48b5919e056c34182f7116a24e600686d6916b233c0ad855105ee21160af86050bfe1a0c36b867315ae06ca17bc15b072222d2128c15b0a96336a0adc33522ca211434183350dae233c2058a5704a224e434582f905ee056c5914939908a0cd452b825126262dd20fcc001075a15942b38b8903f124d66588c1f05b631e245ac0430da62d7452d944b00020eb42b28897971227ea435ca5b087d21165828251116a233a128c25119c110fe000856513ba27ec1d989ba84a3233c00d868304a2056c5c68935087d006e277801a887f13f420586d684a31a0c19a843f04a21a0c19a86d71842233c21f88cb0a9e18342ff8e6704a510fe19a86830dae233c19a840b10d600041d6860b0bfe090421f8845119600041d6860b0bfe0904867484594ae233c02180010aca) (ReplayFast.packedGroup 6 0x26c44dc85f12c1a123426c90d51056499c4c5421b903a205c3df907d0f52271424684d91f2e18bc796412b936604ac4e141c7838e082e59f89aa838f08ac19a820a836f27bc2ae89c113c6142c0db8a1309b23e5c7969063030e2ebca598df8837f0dc484a913324c224520dbd18f1402270450a89e3037e4a5419a8671171e1b72002c2f5036e07b42ae850b0a0e1424000953d055e19d4aa9864b269e18243138659000a071c144837f14ca086ca59824717964c0c16385911ab60c4c16f8d58858f4c0c5e5837f083a356c189872514ca0b1c16fccfb00150b1e6e182de843729945b18bcd04a62e9c10d859111ba33ec60a804f2341071e00082af262e0e741cc83010afa1aca002c001055e2a24002839d06ca071a0dbc55d0a5207b48c781b7058e189c9f182af2aa619d431a85a7066a0e6c1b68af9170243cc41687df0fd20bdc5898b2116050bde17b8acd0ac62aba17bcb6922e62ea2163c32b03d906de00081ed0aba463c284832b252a189ca9e93e305ee06dc15795530c6a2a8419a839b06da2a5c8de881720fa1bfc1638b0c85ef0d5446b41b78c3e463c34d91bb103e205c3d387e920fa189c9f182af036e0cd41cd836d0dfe1bda0dbc1b7081e0abcaa986750c6a169c18e82f686571574285822a863b2d2c5bf856317550bde5ac8b6b255629020dbc61f16622cd459e81b714dd06fe3b282af06ba08840df839c84571fac19a837122661b7411589a2838f071c6ad4255a21e038600080e1077907b612a832b03da0bdc2ae852b05dd0bde04e855c85032a240938125284601ec01580c101b90276544850b0a0e14a417b809d16de0c7476d409d80021bec3588d2d1ab60ddc5d6836d0502195c2fc8613013907b612a81ed053a15721a7ced91f290a76544850b05390c0e544829d8606242212ac2550aba141c199425586560a7417e82550d62283c4dd8a0d25161ad48fc881720fa58344e6425586560a7417e81ed07e214cc2ae852904aa0d3c35382f10c721bf4416882b10521e9c3da8713061e28444df89e1132e21844e885c12d0e584405b9176869f284c4f789c113c6274c26c845920c50cce00086ae853b0ccc2ae850b0a0e00045e194b300120ac41968241053a0e6a199c32b066607b42ae850b17860a2435883f1296607341bf8241048e299490c8feb260611a453b82f3285507060e081e8866707b4146c55d0a160a32195c1ed011d0c0e6ad8ce91a590a362e981cd04822f0a0f6c1ed06061574283850b05190c76ac186b0851b0bdc5448d2d1ab60ddc14680c2860707b42ae850b252a0bde5448127024a01ec6c341ed83da0bd6294855c84c743e4ac441ed83da169c13182fd03e60bd418182b10c720bc41aa86fd105620a43da871316a20bda187d0e50d3a1a4c4ef43038b4e07b413182fd04ab07cc17a82f10432095437e42fd8a56157217bca1113c242c44f642f58d6226ec50689dd118627a2178c6b5146d0b965be8aaa85c30b843558ef5032a368a170c6ab1ee5098e0f6855d0a56098a158c32d1a490aae0008bc3051252cc14ed4b71ab50a365d682e084c7142c0e6850b04c60ddc14442638a16098c144cbc306f652cc0b842638a161424283837f0702000453286a717861b9c69d8d5929662d6c12381fb01b60bcc6ad8cf1296e0c4c21c86b31dfa1c8490f856d04c61d642088dac850f0004a5b81030d6615dc5bb41f3942628544f789c11186278a0f6c1ed03e6157213fc9b513aa27b410a89e484db0004a5b425f80022e62128c25f04aa283434f899483e7142c299852b03e6201436085a704a24bac94a876b0ce2086412a8a0b06da4b0212ac8290e260954135d0e506c61a744c742519cca40447b68f1122fa40220f9c50b1786000419a82050a1209441cd8231053607cc32b425186e2082a10cc6390c8a2732105c0190db1081634386d883db07b42ae94b3048a142c102839d02fa356a102c0010bfa18045ad41eda9661574285852b0a521424105825104d6000431a85a7039a0cd41cb839d06da0a4411e82f503da1b643b58691043228544df82050e0509ae304850b069e0d441878d5a84a31424105850b04820cd41cd83550d82169c12881ed86da18d41bb86570db223ac348825f0e0628544e081ed13c5097e41487130dd2095610289be84a352cc1798a6507362f2c6ac8d3b0d4e0ddc8f28cf10871082e00080e716b63612102c9e1141a07e630c882d10521f2c389865d246a365a0f9c597062907b634e861f042a280448f89e482fb000436784b282e30db4199416189be269a0adc90d11a5043618f888081630ac422240a3827e3b2a04fc35d11f5024e102830280bb00ec5fb4043850e1d8200ac1f70fc10006670800100da005403580430aa206ca00ad2b50002005402e8092808700047cf80430d86016402b80550ace336461b8b9717fe331a049c0430d86016402a86890aca159c3e08503186624c4495892d0b56338a02ec0930002008c02e944d013d024e00080430aca159c431885d10a2214c049869324c61adc2d584d327b1027e00a80430af20582049cf9f00861b0c02c80550aca159c427885d10a2214c2d58a8680bb005402180010d8601c414e857900ba515c058815a80bb010c361805900aa15942b38f9f282224a43ab8a86802b010c00086c300b2015c02a86890ace)) (q (ReplayFast.packedGroup 6 0x94c05985610161094e369812b04d60bdc18c850d05fe2484129426b913e4cf4057825284a3408c80c849f1cd10866568837b23ae45420ecc5a703b107e615d8a7883e72a4454e84d9152507b6290812483a32ba40e64125800a025c2a29512812f04940028545012e147c4df89d1081e28544f0845503da284435a81d108fe11f43158b3304de26120e8ca1514221ad44e88645137e278450681d12b420eb40fc923921d20cb414041ed881e4a5419a8997040a1b748e386a511e2169c0ec89fe812f147c0f9851f012e07b409280050a8a086423f847d0c562ccc8f9845504a2484c2cf886d0cc60e6c1e68371053a1434143425196522e2c5a68a590d7a103c1374219acc6086414084a312cd0866b31835b065a04ac57a92130812121446383d901c60a74115859e812f4a5404b8005066a1b7420492950a3e1514b3188c7024e12d20f6c12503d904aeabb809c824b0014092812b0a8a094404e821884a30014092812b0a8a0a24abb8219892211f49e784cb07b604cc146412f93d626f44ef8b93139d04ae0028545024a04bc10c847708fa11fc128809d078209ac178827f0d2637240958a89247109fe0df89aa84d727bc4f18a13138213647958f95208629344ac83b323e60a0c2348621140109460028545024a04bc10c850d2a6a0944a9a826b0b3e484c22e866306e20a1a135d53504d60bc423b8455137a273c2078b33130609be1b7870484d727bc4f189d3142613649c3834f130e1c2459942518e12167a10cc005024a11f423f85450c562ccc10c91f30a0e037210cc0050a8a54a4a9a85030b3d071e0fd9175065106fe1169094825f04bc092800508ee11f423f845510b2474436e85a7038e172c2ea85a708ee11f423f885902b606fc320412fa52a049404bc00508fa11fc42c86dd115211dc33186670cd6471c10286d90a8a056c1b8812f0a3a09bc230897f1512025a097d42308de04bc25941bf86da0d5410c81bf13ce441c4f24219938626c45a589c8838f278c4e98a0113821a741d9840f17c906feaa2882d10521fa43898563237a27e2092c51f024906de42c86dc824b071c002854504d604940db81bf102e41f41f88131279e0feca62848501c6094410c870306da1172128d23913c506de0e3826b000a115441c83fb07e2290c0db8219066a0e6c1ce83710dba0db41aa85a7133a09443ea41b7824a270450789e313a606dc138863b103e28043e586a90cba169c8cc426b838e07ce002854509220fc409880972a5204c425a4097978614740748096838f147c2528125000a151429981c7037e207c40e88170f3a1f2c3d787b520fa07cc3c389e913ba47d435841f390ca270443489ef141e278c0f98a1309b23c042e085bf2afe3e5c0a2842322ed071e25280050a8a150494a8335038e0a0410286dd238e23c42d3827f04d648e44ee45419382278c94a83350db21b7435485a714022cfc3388b4a894b129400245079512259a281ca8909691296b318545094912ce18c816312e512962518dc9151204dc5e1802b2629128ea9a92d10b3d003e00787c48003000485f449380021fda247c0010a810d1e000834681cf0004073447b8002324a238c0010cd111be0008b7688db0004a5c446980022492118c001046108d60008234888b0004546443f800215fa215c001085510e6000862888670004259441d800231aa20bc0012c7d0a9e00082a6878700041e14411800253ea1f8c0010f250976000825c879b00043cd43bd800256621c9c0012bc50e1600090b886f70004a9e4363800254aa13ac00104e90d46000949886570004a50431d80024d02176c00105d90c0e00090ca860300049bb42fd80024df217bc00109250bd6000901c85bf000486b42c780021842155c0010d1d0a9630b9656853b2f0c5448dc8851b173c44a428988fe11f416083710c560e6c18a8317026631fa135c3b704d5086e2858ef683db2cfc57c40058a3e00120dbd0e506c61cd2002c2fd0009002e207801308b21e5c3d0844e800b0014a629597000a002c59f81ed036e0bc41d681d10436584c14489ed142227844e887d9253a5512144c2f113561a4c2fc92d70256187c4158bdf1369074610c86fd105a20a43ce871303a20a244df89d100262832144c125270107464d989dd0026270a0dbd4c5036e565c4f741b7942a278c34e89c1075a071c0db8a12837f438c187928a836f57d43ec41258c2e187c4dd400b85fa002a078c001036e0e62005c00b0ab902760178035082e219a005c09d000a142c29494c50cb2189caa982af0c1219d4202939d262215ec1e081d1262e094c0178033024a52cc05a8bcb037e01ec09b837f0ba230b46138a350076314c00583f307ce3e040788f1c84370a943f886750c424e720dfc0010b9906de180839c824b04940938033043502762ae8005013a2cfc578850b036e2a240df8302836f142c28381b6813b02742ae422b82064f3c09b421b81060f0204ecb3f000a142c28381ed013a06dc3588af3039a0d54172409d84360274579421b9512142c0df829c836f06dc14641ed800a071e19a88bc837f10141e0802f0066048403d84a2836f4e742bd82aa800b0014a8881ec800b0bd400281ed0aba06dc28581c713da278410d8a1109b206fc4d6421b845626b20e3c6e1038e1ad4349812b043648d493190e3136a) (ReplayFast.packedGroup 6 0x37e42568df3102201646f683e700aa015c18f831b1b0636dc0f8813f05e61b0405183190eea0ae44198159224d00fe6f9805500ae0c7c18d8d8300b237b46db81f1027e0bcc01f82d501461dd4a77815982b236d41c48da485ab00fc02c8ded1be60f9c02a8d83063e015c18c82b91b6e07c409f82f306660b546d690d918ea36d411e8cf2866701646f683a1007e0f9c02b8db703e201546c1813f00de0bcc6e983251b5a4cf411d82470ada36d4679871b083e48ea192c06d004a22220c9c0591bda01546c184af1bf201c403684ad1bfe152427e415387e605343904143a946006c3c7404f864a013c7ab81531d6a050c2ae8c7b1e0a064c7ee83871faa037c88a8383104a4c6c1538fd71ca634d467b89010e6e1caca2c4325809e3d5c0a9855d18f6037c0a1882526360f42190c595269d0bee17d8504860b0ffc68d859907b90b8e00d850482a705440a181b302a60e0c7ee855d1e0a037c0ca8dc082a7157478287231ca6067c7eb82e30fba3f5429287390eee054a171c55d1e0a3f5c1ca87231ca605d4895830502a200642088fe882a705141aa831f05ae0e540a98324836b093c65d8cc514a506a63a7832109d5050e283804f1ead038e04281eb07b20e7c600404f9fce013c0cf8c130a163fa206cc4bd2491013e7f4819f009e2a247f3850b1ab1013e0718143009e131c7f084c3095a06247ee830902a60364729813d8666427a06cc1871b823f941f48051021e3f9c06c81a90a6a06d460540d99fca0fa47f380f7021e04f4a3b80d9036b3f7c03f8fe282a70c4c21340d981b200ec1f494ec80ff151420082a6809f01fc09b8083009e3f8c0a982a70a8a3f9a0a9cdc1030e038e2a08f04818301ec060404f80fe04dc03d804f1fba06240c78f05240a3702027c1431fca0fcc29a807f026e054ca58813d06263f04213804f0ac20364729803b036a45da03fc1031e0a061c6e0819f01f635647298107020a03cc015803302863f9402a80c1018a01fc0718fe30a6a0fcc17184ad28ee3f9c7ef81ed078a23c40b342e380aa42a41d8853082873fa4a46947f097e3c1401581871b82031485485310a863f9a09ec14b029204f40a18fe51faa3ad472980fb29620c1417184bb055515862b0931b1b8115860c38f050abb3fa42a0c50b1fcd141e7f485471fcd140e07a934305b25a0a27cc51f036513de3248d80853f193c44a829f0ce512960d881af010d108e23f9418841f13bc27b91990d0a3b9436e84f9084613bc27b86dd041e46643428ee5068207b444a84a4884713bc27b86dd072213bc27b86dd0cea11f423f854d0846216227cc67508fa11fc42c44f7919613bc27b85df0bc2172c486929b000a11fc44a88590266345c0b1956b07b513de27786a2898b01546ad44b1898a12c42ea851f0cf9131626284c1098a00a425885d528a60f22262c4b108ee13142f080b309ed0016002855e89ef547443f88790009131648684c52c8e12c42ea8477005213042a894d32ad9130619a84c0898b12c42ef85e1098a21d427b84ef29960e244bb44f7a746131625886cd0d9e2434260c05500ae25fa258c2af2c71129636e83910abd128e32a870a893b194c6e3449389de1122236c1ed0ab1059e0b3859281cf0914073416782ce5362234d14d08d904962a385430249108e02a91ce883b113c3d38a548773006c94a421986ee0862100c4b106f24e5c4a482b9065a52c410043b183da157a1b0c71522910d6e59f8a92869f0d3c58a88cb162226d4585835b161e18e44888b0686b7232c58589b5256e00440d28f9d0772253c837434f936a0d3646595570022544a194d13926fd0bc61b789ae8577192c1b490a705750afe1a6801925990aee95b862306d24ecc1579551093a124c022429d89e6006c27a8c4482ef35140bb8f18851b0abc3fe90a107990a260558fdc843f088c10f428789da13c443742838d264f6a13fc54303d9094e2608f34834306dc0f685430342521c2cf8d03240906860db81ed0342147c681854f0a8637240aa889b296204dc28080310056102c43380b50c0e475426287ef10122f0c4e689cf0b5e272a0d0c1ed0a9e150c0db8d030a3e094c0d081bf04fe167a129c15525a204dc28080310056102c55b8866834304acabe825d1a0614cc1298c2904fe52d41578c2518a22f3432c86751892532c4ae82bf03f6468414c8f770ebe1d440d08c3b07ce0fb481a427fa44e25d459994cb0ce9094e06e876706ee030a0dbc1ed0a86544c27b84f909de094c0db84d30a3e0a0c13f8ac08507544c4d7427faa2609fc2468ace84ff544c550827f177e29b2129c3710e964b4445241b7836e18e40f684f709f20cd427784d30a3e094c1b68283050e205c83e90f30d7a2aca143c6170dd60d54441839c850718e434e90e5103a205c3d7907d0e8a43cc33d86bd09422a4c37b83b311d62b12129c335168d06de59f81b7157606dc0f684f909de150c26986e30a3e097456486bd091a0a0c094846d00121aa43b585db04a50a0e4d48a9b091a09fc141850d0666299a141c0dd29660ec213fc69d26160d82129c69b2376187c30d8b1a836f07b427c82530b9606dc27b8676836f153c23f847d036d094e0f6854f09ee13e443786770da60e6c20e91a906e20bf412982b9065e09be46e831884a713e445485e10a9e232430185430c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac2a983e120a105a650e82a3145214bcaed81691446124c41c930f24b20c2436e812b09c505a650f82a31452117c4c088cb145a2e941b08820804b0a7400d84f309ea1b4c01293f902d10ec60089670864b059c19288a686eb18c498d8a6084af430c46e8256861f06842af42b59be64b9c3f1921b18610ace356912e853f13ec00891f0841b2cfc54841e7856a0acc02a40f1868e172c2e78335011e0164029855a80ef1bbc1004049967e22cc4d684ef135603c435a804926e2260403b84ef088e12b496388290e2648d418795a881e301249d389ae80ef01242e784f109da012432584230051012622784f109da01240f385292772124410686210bb20ec41ee829f00ee180c25c851d01e20dd441383db918a30ba1bac49124360dd419184d102560f6a078d3170afa03c2106c44f09224ee429481e709e213b402484ef284a01f410684750a9e180c25c851d2646582a23ac491277214a427884ed0092434c28a93231951113e27789ab1352113c236c019259a26b2227c4d30b461bda223cb3f133d1076263853084ff107494a4003800609fa0f3c00303cd02ae00180aa82db000c0b64411800611b21eec00309490a7e001829e824b000c092429d80060a7210fc003043d09ae001826a8257000c09540978006025a0dbc003036d06fe00181be8343000c0d041ed800607b205ec00301790276001809c87af000c2c543d180062e7203cc00300f10ec600185d6870b000c31543758006345215ec0030579056e001815a868f000c48642c9800623b2109c00304250b06001888a845b000ca6f400d800600320e8c0031151060e00188a482d7000c3804169800619da09fc0030b05044600182c88143000c44f409f80062272043c00308f101de001889480e3000c9a2406f800608b2036c003014101ae001889080b3000c4464057800621fa02ac00310f1014e001881a8093000c437403f8006219a01bc003006d00a60018086804b000c42c402383a21eda001c02905820094001806b00e21224036806b004a06cc011805300aa01242858d5a805301b4035802503660ec2012c375004615342a3854b0a520f5c08888fc804701ac0388003004a1224036813f0366016402a8029099e0e140d28929004623fa012c03f00ad008e0148059004a008c029805520aa13dc2578deb0322065c78f885707b9015e038800300d657cc242805900aa00a426780250046014c47388fd125e13dc22c8df1017206440cb887b1e4e1dbc43e403f882200a6014806d00e218dc27e4029805201c403693b90a02009401193f500de05aa014c5b300da01ac0d985550aa200fc01180b5005201c41e08bb6807f0154029859f00da01ac02c8053036615543f788e28007113c1ba8003004f152c2a8907080071304227837500b2015c029805500ee0e1c1c480270a96151c2a6803f009e109c066906720da416476f84470005009e03b83750712113c04f85550cea169c0c184d300b2014c1b69511004e1fbc489890b10ee1ad436292fb1705027e1ba806b089e01640118055099e05a423b8553016a0f5c04f88be82d3016402a84cf00a61fbc20888fc80ef113c1ba80770a8e014c02a8e1880ef01dc23a837502d20164029879110ee21ec20894ab0fdd01de23a81692a22223c49e8077122602e41e8834712dd01dea88837502d2223c227805700a6151c157807688eb113c294837500b2014c02a8071099e539470c444f86ea01b403581b2883b097417c438580b201547c38ea71f2a190c8c043758b660e141ba4027967e009a037c0570fd5009e46d92b70046009c03792cd27660da4157946b149e513461a43298df65a64194441180b2015483787ad20b50f7602c805520363b14257902287af016402a889887a3016402988c082d3015c029816887630094011805300aa05ac6ad43858a16014c403437580a613121a3c05900ae192c2d242c186ea0b048b741179c1a12ac08b4333892223c2197c5a90d410c9625488aa85d719341c242e78c76103c22c844e85ab191405c841c850f2cfc534427f8a8e09fa11dc14901ae20620f3c28709e213b433b96430a9e467a0f1cf1507063bd20e7c3fb26a1064e0fd81ff0cbd05ee7ba8d731e3105e61a3846e82db073c51391d109ea11d20acc32f04ba4a52091c8cb02cd04762d384d30db502ae89f81e720ee194c0f1822907ae228c44f813525a5028e5ea8118807f04fc0518dd3007e36940bd88011ad900fe01f8dcb00ae0e441c3804f050a02ac59f8870814704fc01f8dcb071a3694051803f1b9601546c18025292235b40c6816d1bbe1f6c6ca40a381463694679806d004a04740918d6d02f204fe59f8842823b00fc1968dca814733cc01f8dcb004a028c6b6921d05d60b9c1c8824e814700fc6e58057071a0e441c38dd3009e0a140bf80ab106d00fe02b8db700aa360c09f81f1007e028c4008d6d0eba3072051c06d004a0b2c0ac8dad0146091c6e982d70f91028e165802702b236b401f805700aa36dc0f88d83027e01646f682f319e600e40518d6d183a0b5c3a08dd30476013c06988f9023a0f9470095331bcd0566165832481470b2cb0f403f80aa360c02c8ded095e37e425688110326028c1658055063e015c01486c10632587c3438d6d0dae0b6401f8dad2656379a051c19300aa360c02c8ded095e) (ReplayFast.packedGroup 6 0x103c3d380130922012429496370991004e32c836b083621a443282fb042a27bc18780b680170afc17d840f042a002c009811713c2212442582d51302035c89c89db044e267a06bc4ad081e18ec416907d0f4e035c22594d9079620e208bc11703b20bec00982bf081e08540ad81e113fe0cbc50341e18d3a09c445c89f882b7004c36082fb042a18642b6815b246a098c40f88171042169c3ce87a720fa1c54a90926b075a0d820adc2bf03b20bec00982150c320ab4503815b2272169c416879d059e54820ecc01300160bec10a8117081e18ec30c82d51302194c0f0881f105a48d438182ad06da0a0c055411785f6002c10a84ef08361964187830280270dac15f82fb142a278c0098a09128609c45004013857e0dac50a89e30d3a085417d800b081e0cbc50086a9116e27dc1318013248e169c1e584d30699002e1b582bf05f618ec10a83b7022e28544f189ef157227dc0ec898101720b9c00587a507661f9c50086a91286282435f83cf117611420ecc9e30d3a27bc152881f0dda0d540ec83e1059209249a7808e87c3415c827854d2145076620783cb079e2824a8d859d03b22802152c40f0f3a1e9c30e844b14020f3ca8d8a08816f1b7c207863b0c3248d4131907119be419c40f85fb0a9a15243d387cb21363e6c83680b70cc2052c26b81fd243d045e17d82bf081e085408b82d513020a94b4c8b3f13410a9617d840f0c7608541524117822e27b2152c82d10521e9c3e5871308960a9491a83cb0b4e16748d843b7857e085420d8659061e149a08bc40f23c214e416a882d140e2c944c04013881e18ec22581170f46169c3cc8713002617dc1d68c0714010dae15f836b0836149c001951284c718641319234860718ec30c841b0cb2419cb3183032bda0eb4ae895210d521e7c36a87ff27950dae17d821520ce42a44c091f32cbd0d862c98c0713e10afe15f825f86d2232c37182fb0c760d84509836b055a277c12f89fd2cea0ecc3cb879d001641f43e98703031e426212fc6e3055a277c24389eb0d5a097c4d5436b8a424ec21b0c215083619641b093b3061f0c3c001906886c31b8c17d840f0c760854156836108421f4c41687a913c612a429b43618dc60ab417d836113b2171c5004361a3f6562c3fa907d0f52278a1a6c6db09224f3c21984cc861f12046d8820085f72cfc4ce42cf875a301a10ac41b12b6116410a89d30a56116410a951313a5085622c8215139e0b3c47a8816859f0b3c22c82fa842b1164167830f138a106c4ad84ef011e0cd44e185a70db2085435489c8859f11644e882cf1196273a167c45913a2116420d895b0a420b3c1b5898c859f116420d89c312b61bc44e98521245e0b3c4e4430f88b20edc17dd23513850ab649b89f4853f057c2a582fa853b0cd415682a900aa081404782af053a015c20481ed0db21aa48e39295167e527424284130c6631cc8479575106a12ca14ec2ad0552015404783350db20a6c0d7838900f2217ca818839046d015e02a81ed00ad035e62d84650c3218e43e687f5102e14dc29e86610cba48d41fb814b01ae07f496a42838fea1ffc83e87a10e2a49aa100c55303d9056e22f86bb21ed03c61a682be804b26040f380252aae28b2012c20102b6288c01280f11442137429d815b034a288a100c15b1446009434981e701e228843e887cf0f6a1c4c29f92630b4e22b451241e782b6288c0788a21004a1b0414f898082d34a7c37b415b804a05a4516869301e228840f38a2902b628bc50e91e1105620a43d7871323f2286c1e483ad0fb2287a0adc0f10402056a0f3c169145a287c30b80250d2603c451086b9091a13642d190e305061bdc40e88170b4e1efc83e92532d3228ba0b4c15b001200940788a210d724adc88692091452287c5128bed1435056e50b815b0a5628bc50e8025116628b43d488290e264a344c0415b916628b40788a21004a41c40d0855123ea287a078c0f1145a056c51781690de2288a0b4c9810a66056c51780f1069a28b20adca1d02b6288c14e80250c8a4e0c50f415b81e228b429080f1276628b2078c02501e228a450f815b1446137c34996971439056e50f8169004a1ad49dc8a1b02b648d20b4c6ef145d03c60788a23004a596c51786b50d264ee450d91f902b7205c83e960d143903c60789511145d03c601286b501e220ac41487b50e26287c01286e315ee46dc95f8a250b4e22b41b040f1804a1ea450e40259456009450f830f1452083c510848d02d228bc4658a2d068e068450e833501e21bdc1e792012a8a0db40ad81e707350c3e4658a2d143a0f840b48a2f0cb21f548f0913906da288437b833509de20e447586dd040a109418a415b841e0d1c0ad830e804b009450f43e190521c4c50c436198962602012ca2b119628b40128a290c2e288c9c088210e2a287422f91491301009651588cb145a05a45178a23004a4554512861b143e4e0440b907d05472cdc3814025919628b41b6833522aa289430d8a1f004a0a760d28980804b232c5168169145e49749c08a21102e009483e95170b4105a61bc829d143a14ac511919d145205a451088cb145a2ae450f429da21628a40b48a21143a287c14e8a2311962ae4516429d82d2288450e910b14524e7c37892590c0e28b437b83cf053a211c82d429d9442287437b83cf23d2145450d81b708b2)) (q (ReplayFast.packedGroup 6 0x404c03f90e10a8e405203fc00d044d01b6036901703fa0e447eb406d800e3afc1ff8ac7011a374a028c00d2022001c75f84af201612b4024807e801b01b40068f6d019614cc0038ebf0092399409d803b009a15d40c2818d016e3c448008bb9009e03448bb800d1eda001c75f81851e220144806901507ce0fb480580d920110036006806c81a307bc0fd8fc7060e3fba05bc04900eb4c6c03a40ad807650e489380110e6e5382036c0071d7e02b47b69015030a01b2056c0071d7e424c06f8dd3202a02360c8806d84e2404a02ecd3f2a52404a028c00700a1012602480071d7e0174788806d01be06446e9406da026012442d901480d3154c8f7405da8de012202dd24920110146a9a857480930124034901480933c447b68007030a3afa019c1851e21001e0039014802b36a4788400d8aa2404a003c007002a3fbc0348f110066152c25f8de128fe39940a294e920160144a45900d001a012469f80e5101500367f781f103f607fc0fb808b1f8e3f5c80b8faf001a4022024c05d17fa4022019c069000e0544a3a8033009234fc06480d501a6374c8068fd723ae153405b851a806700cc69f8049800e01248094033802a3fbc808814d00d2016c788800702a201b480584c703c253e4a58803301e63994992900d00fe056c20f900901f6022ca1c407fa4925782036c0691e2200e400a8fef2022016c036880d0e525162036c0691e22023402d80151fde001c0a881fb03fe053c0458fd7202e003c036900c80d3142c809406381ca01a47fa4015800e0054544805b219a018c2858bc880c703940348d7e80b7001c5448e651e2234cc6d4804981ca1fea00ac0151ba6001c184900106163f1c134898107220a1200ac00701be1fec809400fa012578447940079eda003c03f90130a163db40038533002a47648098f11030e374c05b839c802b001c299800f1eda032c0568155291a3c4402d8de100923994a3f9475201600c40158051025e3fbc0c4801520023ebc189826d092a1ee4213901707d637443608ae680b73db4a468f11030e374a003cf6d001e01fc068900b001e3db406580ad1fde0524077901103c20414924874d263652c480495e1201a34fc031805b000d0416068900b01de40440f08f6d001e032c05682f32962018a077c0d101de402a024c3fd009103be1fe800f00930124a3f40d1815a3db402880d102aa523478880ef1cca00ec09e8fef030e0624a3f94751ba64004018802b020a0aac24a804f0476068c1f591b30f72405a09ec0d1025f523410a40ef801e52c2068c00f296240441f48f6d00a2003c06580ad00c601fe3848f11031209da031ce652022018caf0807f01173fbc0fb808a80ff4044732803b170e3db2031cf6d0076052c8bb8fef1eda052c0d681a900c5003e7b680cb015a12b425f84c72022402c0a5805107d204f4732803b04c63fbc13d8d3f00fe08ec7eb9013001e034414195e0811707647d7400f9cca40441f4841b001e57842168435085240342cd8dd304ea443a007c14b001e139a03fd01107d201447b6814b0a664764809807f016e03bc6e9841b085a53cc80495e10e521e14097407f9eda404480991d91fde39940a5804f011607ec47c807f2a6a1cdcaf093271e2103be7f78e650076404446c80ef202e57ec0ff872125aa1decaf095d1091615b432c85c284f7098c09e84bf098e402c7b680ad04f6476498d90131ba654a40c38f1084f7399480883e9095a404c13d95e1086e0a0e45e81ed02cd09eea3b80f704e3142c7884263897e098c8ec8271042b085413bc309200109c67b683092a6a40040c78dd284c702b425f8227a02607b487042159eda062478840d18f8e1c7a065c0d1019634fc98d8dd2827b130c09e414f829e07c40ff81f71f8e405c7d78461087102b654480ad039907861f98017264a4032045cdd31fde013c2ba81e101163f1a0f0cf6d031e0c4c8004141a14e149a033c141095e402480b83eb007201340f08fd7044e0d7c2c087810efa1e2c186858d0b1e16d47e3821500cd089e0269017201212bc0a081e11fae134c1f58039044e1e2c3e184e92bf616f438c80d107223db2113c1e11fae0fac01c830d0b1a163c2d585ad1f8e4b5410ad46d0192374a0f0c3eb0072034c0fe871b0e324b543ad878b06be16ac18641d99fde07c40fd81ff1f8e3f5c80b94e3087d03ee02892492015005e1f483ef20160e8c804400d802e00341c88fee802f118410480fb01fa0404a6e827904ee0d0a006c00d2022053418f83ef005600cc0dd827b075a082415e95e103a608f420b856d1a7e005c80681d9083623642a9901283b30eec3c287292bbe475c6e940179a7e06ec0e9856d1cca107c00b815b1792143c788415b98de4c9a097c3a107ca0ed208bc1170aaa057c1714117880e155454040e1880e4cea06bc8f72636350a05bc471090247cc21880e0809300cc1ec40138e1e33bc58f81951a3a05fc70f400b857e004c1b5800b0c32085417d840f142a284435a960d142a284431d882d0f9619742d78a0726e20b544c0401385f6004c02487a910521c4c91a84468093004c15f865900160bec20782150c32106c4ef812f246a09c413180b7103e27f42d3879d0f4e54841d680490c760ea4b1b8b2e80270dac4f182bf0cb2085420d8013016f120451f4013842a0bec91a863b103e) (ReplayFast.packedGroup 6 0x40a202dc50d0a16132c192906e80a3005c1c783910712540c842801301d6424c1c880170712540c8b5838f104a349400893ff001e0a6c162902a803f0054536401782a2004c95c401586de079a009c05b053a007c028829b035e0e3c1c883890522049c009801513020bc400b90a700ce01742908a4680cf342448b405d932a0a1c4cc8a3d1325005e00a801f0536260402d82f1002606bc0288127053a0e3c1c8838905220abc0078ff31cd63ec44d586710ed62f5c63281f7147a005c3b8405b853606bc1c883890a5a016c10181d504c2111200ac2af07120e441c781af0536014400f8013002a0aa41ee805d00b603ac1228233024e003c0369503106a34cc03385530aa210ac16290a721fa02d4a9c802f06c607a41e390c5081901b68428bb50b62019c16f88c480cf3c640ba8e6a80bb016c093831b106a34cc001826106360c5422284ed01ce0f54864401f871e0e2484140158026014414d838f071200549d98389071e0a6c02880130a4200560d7812700ca007c9cb4013835e0144093829b071e0e441c4820907ba0f8c157823d053a2cfc02e805b002654b400a8065800e0b146a2817f1cd500564c082f1001e3fcc6a28e6b1bbe0bcc4d5876b0ce200e416b81450192248c31e899728f620b430b87cb0325004e1c48391035e0a6c1048051024e016c1c7805d167e0a7411e82af07ba004c4c0801505e2003c7f98f191cd6237417f89ab0ed60b5c07b85c91c564da2009c389072206bc14d8051024e0e3c02e8b3f047a4b9c009405b8a5a451c6ba8d8c8027004c001951300b5017696690a70d0e2c0200ac98105e2003c7f98fcb1e32351473581f105ae005202dc05b13020bc4815405b87a60b146554051871e0e441c48710809300a478681951b9900a698d8028806709e488740299b7e00a468680df06ee350405f40299a1a2a246d5402380361b6200bc7550395005607b817326d1001e003800f01963db2007c007001e374c06780c9019a403469f8fd7202a153480980e70cca085a007d31b000e34fc06a900d202a00362a69115054d001e00a800d002e47640038fef001e02346e940078092003401195e1002a404426a8017201a0fcc0038ebf1cca03d401d831f01163412011c00d2022005400b900d202a0fcc29980071d7e012473280f50276013401184ad095e137480580290232046c165801100a23fbc0198dd080a30054006801723b214cc0038ebf0092399407a813b0052046480a80d1202500ce006831f03e207ec36e8fc71fae0a6c1824029801a40440038ebf004612bc80584ad002e40341f980491cca04ec01d804d0e6e449c0148fef0a0607c40fd81ff1f5e3f1c7eb90170376166468d8321047e179413982c68053001c75f804d0092399401d813b001a404400b900d07e61cdc8938023095e402c2568015202a01b48ec4023800e3afc0248e650e62001c75f80491cca04ec07a800d202200542998017201a0fcc80a811902360b2c00886c1004613a200bd015001e001c2ba80150a66016c019900b07f6003480880071d7e012473280f50276013407681c90906189420d8017095a136c92483d90e5a0e9c804839f0c96038c60083b5058e00a43be815d0e763fbc08d81fb236608bc7eb40178066402c1fd80150a6603b4241841b00b6003c6e980071d7e012473280f50276005c08c81910e6e3c4439594f300b9005e00a85330066402c0e480ed00b6003480880071d7e012473280f50276013400b80512c3a3fbc0fd81ff1fae19ac80b4033801e0054299800d2022001c75f80491cca03d409d804d07d212bc80a805b00a202dc076803320120194220841b26b617a43ad82cb0f8a004436084e880cb003480880071d7e12bc1f480491cca03d409d917f26ce028c20d85bd2b6e405a02dc455001a40440248e652bc2127c809842d028225b2028c03b25aa1b04056400f801e4052019c40100cd003e00a8533001a404400783e307e60a9c806400f802a0034019900b00a240348ec90130a163c4406f800d2022001c75f84af00923994b0092e7263600bc0448d3f1b52003c02d806500cf07ac045815d0051019601d872f29cd016e12d80071d7e012473280f5027600ec0268405202e0a5c7eb839101162e82028c00d2022001c75f853300924c6c1538d3f08021024af080668067005400680071d7e01447b691d92a6a00ca028c0150a66037c98d950d2c02475469f92e71e22026c02883fb054d0146806901300a2127416384352989014600680071d7e0124732813b2012578420f815a802b012403f806500b6014403a80491cca4c6ca86801480b7003480880071d7e12bc80584ad07de016a028c07f00ca12b40068007202a02dc6e990111d7e12bc80580510092399409d803b009a02347f785031f5e0644788850b1792556c11e841b009e07ec924915d201257ec600839f2a7502de0038574811b001c75f819701190196032807f000e036405b857481b301247329013202a151c068cd7f0a160052032c07f002e001c75f80491cca03d401d8fef1a0a003480880071d7e0124732813b0116578427380238e7a1f0a00bc00d2022001c75f80491cca03d409d806507e60fbc1fb8017201a402480b802307a23fbc09687430e7e1ddc39980d12366380c270832681a35224217842d179102361c3900080ff))) (q (q (ReplayFast.packedGroup 6 0x11400886f9041a2aec31c86fd1762594a042c051012e00b4091804509521ad40d289110a7618fc3e887cd0f6a41f48db92d70b4e2db400a405186ce0ac45448045005a232c0b392b7012e4e541f887ed00a208344d38aba80a30fc49ca832d012e00b495b82cb0d6a021454d88cd11a22b2402886fd25ae0ca4323836d0e1a0092042c0970d2e0fc49ca83670562043c95b802d138e00b404b834f02c22b22028c4a9105620bc3da8715236e0df429b853b07ea07fc23381aa808b4b3459f8018805b02cc056802d04be00b40568a0f005a02b405988cb13c60acc50088b321c20aec4b282e913a500b645981230166106c4658533017a4adc15780112766011401684b900a2257caad851d0d0a44ba028d4a309f64c8c2488050805b51340de80e906d20a34897802d010a51aa022c369008902fe07695b6808b02f495b82af0a66429c022927f06620e7205ec0ad167e2bcc05980ad167e025c1b490a7158247ec57240b796ce0a02059cb3f015a2a843658b3f272a232c1d889ae816302e455540ad8de203c2051c029213e2d9c0eb4097814622cc465859306d2555c853809700222cfc55e8a9d02562b840d283c707662a742c98aad08ae40f42208f7c81470da4b1a40979196082a036c33500b501462f6851c8087003c027401780860cb41c381b1071a003c0038b3f00da2ed400b8a89243a5a141a1802b263606d405f4017865a0e341c38053167e001c19a800f03620cc403689ab009e0e141f1831f1cd60b7416d8fb1012e06d40568d45197626043b580511a46191c1498ddf061635a44bc8016812f06c41c28331065a0e1c007815d2636092c05193632ab6328c949851f010e0efc21d406d866243f41ba806d2646028a021c387071a003c0ae8b3f000e0cb40298335063e0bc44c0867900861dac4d581b526e21a6420a89470ded010e003832d00a60cd487e90a7024e55542f180971d060b6c7dc82ff0085028e1a1830b050a348c4c040a182e205ea035d5ed087a01aa031d0cd02a2018a009c15d0025024e3d887af20fa207492a406587e632bc08a947a809317f42ee4013866a003c1c6804900ca556c1988071070e3fd407284f90166126c1df863300264d8c0e990a1016e144487e80a30d66024c05880a0816f18cc68c8556816701240328ff52ab60cc40434065866a0192057cc891af205fc003406580925a141c680650022000c5e440658662544c0249685071a0e1c00781b500da2cfc03240a380920e341c3800f263606d49fb404981464c6c1c3804906160d0a024c0b3071a0e1c84b800f0092001c14282c50512312a024c00f070e0a140599097015e0e1c0518d7f01660e34a89812500923ff2059c331071a429c0518d7f01ca0e3487e80b319a602d2059c38d001e028c87e8d61016902c6007955b29524c6c87e8221043a02be6918c4a81470e340518006815b0e3465d962707a2554a051c387071a44ac0518331001e32ec0369397058a05da051c00f036902861c680068137484c3eb86b0812f311c50186b0811b2a246ad408b8a1e05e2044c003091d01fe3bc835880fb0b5c029407581fa36cc42a406b976e083202cc1ed0abd015606d80d31a95014e59f8988806f25ec1098318806b0ecc1d7924a800b08640028b3f004900160448335055e096c31391ab00b200141a3838305a605446ba81b3004603940e08260800b01fc0448059055e189c8d58b3f066a455432c86c104b60e6c01a820f0962001412e805300aa572c1248603097219d4063807504d60bf417b895d063212640f483db005a031415081c71469001631382af006a12c403f808900b20cd48d58b3f22aa5444465916b0dba471c00280970ab2198c23f949d079a00dc000960b05fe25fc84f808c806f183c04d806a806b01fc0448059055e096c19a839b0c4e46ac59f9155119601f48e3803502562c649b181d303d225fc1918103043e582a01ac33500fa022402c82af04b654440458035083a00dc298409b8a36040c10f40378c1e471c099813507ae087c45e83aa806b0cd403e808900fe096ca8882af00b2022c84f839b06261b742ef91c7040a45ac59f9155119614c409984c7026a074401a81d32c1603a405980af097222f41d58036806b00d40e19363078a091c0588527011b2f4400c408b8dba177c31391ab12fe07a4046853080fb0224a88801b0a620cd403f808900b20abc12d8b3f0c4e46ac00d81a709fa05548aa812b00d601f418c81e926c6050c06180dc80fb4cf40338a852c1501ae861822301420c6202cc335055e021403e80810bc201ac33a9643156a006c27e80e100b21452044c089011502360f28d16811701fc12d83350dba545c157839d068e49fc88a808b0cce03b4449897f1026095a045c335055e0e741a3847b24fe4554301808b02a2333c527408ba4fe4454038914281130cd4157839d068e49fc88a815f045a47bc4c8407f867a01fc00491950772096c2e5833d00120ae40ac846904dd01fe15c827e80eb125c1d5406daaae30d2033c68d017901762a7820080b70e54007839680a3331461f4017819a325a009c35d1a0d003e1c4800f002603ac1c881b324fe05446c6400f81d60e441c480170636003c1a182790185003e1c8838f01d6004c4128d25002e0e24a81909322d601449ff800f00b61bd4338829b002a) (ReplayFast.packedGroup 6 0xcc007825312ea1172019c07f012600cc0078083290e4b4453a895e81070e04007825280cf019c18b4033806601fc1c0800f015a4b4412940338702003c0198155015900ce0b3838b040a00cc1c582050dba003c1c08afd00f6020c59f833722d60c5c354810312fa165ca5682308067003c1c0838b05c200cc18a40938702003c056407f87160e0403f8491001e117404c803304c20f0a03fc4910702003c28e8419226e0b8203ec079004e006c5524079804e4bb203bc7ef020901460cf81a080630de419a80e3073500663e580aa802f014c002800b80a6015c4d7805121c200c42368017036e00644d4800b089202d436c805908e60b0202bc0571336002c4d4800500a5015e02890e100a6267401889a10d7a19142368017036e006425889a90c2e5a6441687cb133e1a749e683550826015c36b8bf10739015e19f8341010e2de402b403188da01448708053002e06dc00c8030802f01448708017297626ba00bc05300a243840d881af00321bec00b807700f21b5a03bc6f7227220ac3df899d00a6014487080190db2267c26984ef14722682029c99d00a243842368077135226ac349805306a6205c83e807d134247844d7881f0fd2593437b86510266207203ec07713520144870800b277202d203bc05121c201dc4d5807d135e1ad44ce960d10521c4c236899b246a267a03ec07d00a301fc4d7846d00a226ac04b80930d3a267a04bc46d0c2e186c4d4813f1349024e03f89af059a267402889ab003211b44cf8ba52d2e207c26987cb2cd6436a028c99d00fe26bc2368051133622c404b4051933a11b402889a1012604d44d4409380fe54444d74051882611b4349807f135e14cc00c95090a5e5a24015899f09525a5c4d4864d0c4a01449eb407f812601fc0ed881680ff024c4cf846d246a01fc05a4093933e11b400c86b51356024c4d48617174a207c41087cb0e2a0cd44ce964b023a5982049c6bb0dee1ad44d58019278901fe236899f0d3a01fc4d580a91342241424684d5012626a42508393075a26048c78647134a19fc88040a981520e4c03f89ab0c6611b415791ab02da584c37b8373134902a64cf846d0d3a2bb44d4407f88da01fc4d2861b015101fe236899f0c6600644ce853309521ad434987a916fa594441580930f6a4584aa7882308b603e416b807e8153267c2369381102e41f43d4899c80fb52ec870407780ee03544d74077933a4ee44d095bf082611b425889ab0032478441588290f7e1ed43898077237a26944cf84d9216228e42d386f70c964c7a03bd3b91342267c23684b113561a4c35e835509b212341e483ad133a478441587af0f6a129c03b807d0d9101de15c846d0d260f241d6899f09b23c0424688e5094d014e079805300ee2674079805327820d543c681c505721a4c30b863b107a21044d789a506b21ad42db85730eda1a54054828f08c6054c3fc81928013002417640f388da04bc37b93c701e61ad42f9899e826b2ae44cf4133ac0e267a097c12f027604cc0dc8134826704ec34c835501e604cc18f805a82771a641b683790e8a03ca09ac7ab133d04ce2d78aa8825f2cfc2364117967e2b2a014c0291bf9044e36e86d908124622071c335011e45ac102831704c2081c11b40cb9fe6372c0cb8ebc816b032c08b8aa101c602d454d8005153a1a4c35a81130dee2a3c322812f279a171430d8a968227045c550863f0196038c05a8a9b000a2a7435a90f125c5032e5478113016a2a6c00280ca825f4d1c8cd94fd08a60092065c35b022e2a8454e91e110561efc05a8a9b041a07cc065411381c60fc40898a5c816b083408b8aa101c602d42c4835a816b038c34e81171542439440b907d103e1f2c31c861714164b141b69139016a009208bd5111536045ca5d8a94822f2a3c32c853308be12048548025017237cc15a921b2bed044e1ab899a816b02ac37b4035a6362f62017cd0d1aba039405a802f29660bcc69982470482013c7998e7f1bfa3ed401d80cd03ea04bc08b803520da051c68887212bda1d641e3856d039500d66ae8e7f1a6634341238fb5025e090402781f5296637f4066803b01ca02d401782f3049a55f48248133080e069c20590671ac641cc2c3856f16c22c6c089803482673574699829f20e1045e1f183c120920fbc1f68116825f0b2c16c80131ff1045e833811720d904b65448266824b498c8728b7a805b00b4aff4123805a0b1208dc02d189504660168e66820b00b452f40fb805a2ed207bc02d0ed503d601688d480c300b403040f3805a2eca078c02d174503be0168ad881db00b457c40eb805a2d3a074c02d15e1039e016852681c700b454f40e1805a34dc3b540cf9bbe033c80f40dd8fc6486c3b340d985c223144ab40d596ae0baa069cda103ae3644544861481a30cd48b583772a0500e601d80391a1500b6459802c819728e40b4403f80560b1c2378229044a00fa064c6cd0655031e00483f108d24e12062c383000d02ce370907d0bea1a02018d3bd0a5202cc1de402b806200ac18e803e81874d3c1ef847d0ce900a690d8028817b0cb415c83772b2102ce34682c30212027a056c9071f39025e8548024810b017410b405188de0d2c28782c6808b004c02d402d967e0da404b802d024602140288523008a08340d2891b154501460428051012e00b409186b51196)) (q (ReplayFast.packedGroup 6 0x14ca5d8105002203d422f806106820d4404a8585010a33aa029c355002e2f740218355002e4c6c02980031afa1612029c09301f618e400b80f5034a014c061819525e5024e98d8043002e024c07a800301a5024e98d8017034a030c6ce808501a501e698d8d7c80a7010c00b81a50a6614c406184911dde0214055851a803300640774043802e02dc4b3400b80160d5404980428017006400b8355001606940498ee6809b001c00580bf002e00640d280d500a6004c1c1968500fa0134008850b0d8201e47fc404d834a3fec740902b20e241bc49d81fb0076143c06e825b0132185c026878918b6139406d88df243d037601293f704ca37fa029c017003206947ce80170032069402940d580863d4c2858f54817f005c00c81a5000e002c04980431dcd024e00b8019034a3cd400886c100a6004c7858079800a01360fd81a50c2e2d443c488171042036c23587490e8e06046e8804d0096066200cc16700f2005c07a8a630d3e2b6c049861712c6329431c883f0d761af440f836d002a1bdc00c8ac28127059c48792c5012502c628b80a98856331204dc0b1013602fc0544093a272009404986f68037196400d40c38cb20382014c0c30051031e32c819c811302240144005800a00a205ec659039d02ce157802881632b4401440858cb20212056c6591bb902ae32c87828153596401440a782d600a2050d3170051027633c802881370e4c014409986f600a204bd5530051024e77d8028811f431c014408d8cb217aa03fc64b005101ee313802880ef196432b406f88ee00a2036c6590bc5015e33a8028803b100c00e405180ba0462014cb3f15762cfc014805100de2bcc02b84d5159201dc368802500da4b0a03bcaf3005201bc9b88349227201b64148713257e0fc407b405780a200a4579806f0d3a015c1b6825905364dc41a491390d7620a492b87130a764afc0cf83550731015e57980290a6601bc34e805727021b9440b937f20fa4dc4151405780de17bc30d870315be20a49e0871301ee4afa028c05100f21ac2028c051167e01bc014853309521b0434e8aab0a5e47fc0128533248e02e405a96892436005c6fb81a5154a368a028c6c1005214cc27d8b3f09520de402891ff004a2aac036938680a32cfc36080290a6613ec037869d159201443d9871306764b8c0878355056203da028c6b90a6612a43de87cf09fe14ec094819f031a2464285902080532cfc014802500fe0bbc037869d00a203dc05e93c10dee2b7c30d807680a301bc0148025257e01fc177807b15921af4246806f0d3a207440b87bf20fa0ddc0599139056e12dc37b402980fe0bbc03d802915924b14414871313d201bc34e8125251a07e2014c07f05de0dbc4748b9f00a2000c014882b0d7a123402b806f0d3a1b7c65b8bf51005015e5cf805100060dc4014c07f05de096c02b80b10051014603f82ef06de23a441487130d7a01bc046923504b6486c0b2807f05de01ec5cf806f00a257cc57f40518172066c0288dfa811b01fc177836f11d220a43898b9f27ea02340df8a9a811b48d4037407fa9762e7a03dc07b173e01fc29483f1026225ac740407f87e22e7c03f8b3f09de0cd407b93b90a52023445e813112990236277916b0d520cd4102808f0a5220e4208842522ad01fe59f806f0d620fc407b82e480c301841ce407b8dde2e7a03cc379005901de9f4806f967e03a2036d2e701b9019e7b58dcf031e3ffa030c03500b500fe6e28eb903163d7201ac371002e0e04007803f039a2f7401a808c807f2ee41c0800f007e34c43db850b00c20dc441a4061801e167a01fc371151203f45dc8381000e003c46283450fc900d613e8c4280630fe45848dc6805b00b4aed81b900f20cd402d800b073500b601695db0946451c018402d8372002c0364023a19a386200dc01b071a445493f87bb004500ae033802d02a206cc06f80350056409c6fd81951e5d00d60168309222a49fc0a880711512019c00780a6805b019c88a800f00f641c4030802d01ce1a14346809d09320c0401a803f037a01fa01fc03f002e0e1c17c8079013a003c019953b00ee001a01ad07100c2039c209807b001e037c319806f0069020e5b38d3280f7019c0158a3a80cf0e0c1c6806703660544041907080cf00b403d806700f60e0c0498121020201846d5409381ca0e341c1835d002e3434041cdef00c1019e09b810700c241c2015c0610d0a039c209802b013a003c03380e500fd019e01680610d0a1114b0e806680ff087c6c5406f8c124c6c1c18d8a807f04441c18182806b1a1416382f500de00fa019c6750dba026a005c35d001e0e04005807f006a00ca029c21b1f3500d656d89af034a3e6c2858d2d006a0282005c03307160e04007835d15fa002c029829b0486090400a90ef02de0954285812c80a70e04063835d006615e4029407faa22020c887800f006601fc36085790702024c04b90e081070e04251407f8702128ca88808300fe1ac46cf809780660e04007910f101e0284aed8103026e142c53a893280ff0e048a3838b001e1c2c03f801b0886451c0aa89271ae9024e407948d0141020e1c0838b001e164c3858c710106367c5cf4083a28e1b6408986dd0d5208442f3897d080a0904ad9936b1aea039c133407f8db2044c36e89330d5208442f3840504824dac07340338702) (q (ReplayFast.packedGroup 6 0xc9fb91230209002e00080c50015003e0038001001a026a003c00b06ee0034000800b0706001c07a8017222a020a006c00100160e0c003800b00020e0c0078003001a4fdcb4280170236004c28f805d2ab602d465d8097020a02e422c8d6702fe33b2009c00b00020e0c00b80032d0a2f240068017023600040d881af004e004c0cf800302ca556c03188c5194618cc9dc81090216041428a966d0a9a03ec1d2819b0d6a1af401b86dd022d0036000800b00064d8c006950d001e0e0c0d781b1043a027400a955b118a328ca548633021614542a683a52a6635ba00ad2b1049e585c024400d8002003c00180010a3e556c02e800b0a1e005cb429363070606bc10e809d003202ba005c00300025a1400b80132aee4d8c007800b00fa0034285850f004206c428f805d2ab60054ab3801b2a6e00ca00dc25b035e003c115950d184a07741ee83e3009e032c02a81fb021a00e490f40158372003cb428013003640ac00a801f1582045400e8b390b2e08d46ea401d9912015a00dd3f72ab606e40d881af0a6601f4007968500260c6c866822b095a53145e6801b002a007c5608115003a009200dc01b10be07ac1798ff3204a407c0678e6b028a0192010c003001a142ca8980030002543400680e70836445493f850d0a16002c03e8355001e5a1400b80132aee0594014806911264ca405681390996026c1ec804d0046376c7f8901b1fb6094480c80cd004100a600180010016003407386330a1601f4007801700264d8c0148103240620d4045807326d654cc01940298006000400680e7222a49fc285800b00fa0d5400780170026059402680330052026c011902a805340ac011965501a20232011c01501d9006e4a58056801b00040019363001a543400d852900450036000800b00064d8c00b800d0af2543400dce19219a040c248809e801b0004005807d002e004c0019363238e0814006809f020653fa006c001222a49fc00d800d0121006e00180010036018c98d8e188037002c0018513000201f488a96852aee32cc1e0806a80170114000c00b0002000c00b8029003600ac0dc80f5034a00b414d952d023653ac082402d8002002c1cc402b8002002c1cc801700060004005802900360a6ca968123284603644ab8103014a035a014c0010006005c2858bf300c1006e03392fd263603f44ab400b8002000c00b800b0036508c04a401b800636cc005850b00021edc00b400b8006002c41a931b0b3d002e01a8001002e002c69840199976093c5b2941e801700040019363023e0204b028074800300640058001096a005a00cc00b002e000402380028017508c00140018482013c00d80032aee20d498d8239049a36cc005837f0032167c00087070a16005c014802b0a52535ca5a8058805715e429880bd008224cca6c803115a500a600d8003106a4c6c11c824d00160dfc2cf80010e0e005c01485790a62010468b40298036000c41a931b047209041268db300160dfc00c859f00022a14383837700ee0c642cb81df1aae1d8c2a48163010d006e0018835263608e4120824d1b66002c1bf8019048e167c000801700fe001400885290052006c0378762803700f464d8c7712ba2f2c14c91a10ed21dcc00d83e71c6200fc6328f4080373d6c79f8c571c5d0066001931b106a167c00c818b000620d42858ede8033000c98d88350b3e142c6fe400b81fe000e005804300364c6c00b80190006002c6be8d5c8033006c00580790032006c005801700a2357200cc053002e15e40028053002e15e4360801b0482091c00585d326362f2c6ad817d019229940278d3b05e61b9c00c81fb08d6069471c803d1e8602ec390401b802e002c5e1909f0016356c0058017178633e40608126801700b400d800b002e004c0cf802b005e3c247878d930096003c03e81e31e063cac0cb826503f603347498295213e05443af8e2100d200ec0a98f26805f00ac003802d00160e0c81581951bfd00b698d800b002e2d9c226401ba0e2002e00b800b00a60e0c0d781b10006006c1a191d52636240c686401b802e002c0d78003213e51d4847802e8017014c00b8011000a005c009807d002208141c1802d0036445493f8531015a4b9c199834308f60544405807100b6039c2848633250651e41e9802d003e005402f800b01e203ac22f8f2880bf0654188405b85a2017c6a4401b802e0044029809b00b6037c8ea90a90a62546400d965501cd016e10e83832152003c145801b0a610116022801680a7001c015c01706aa014c02d8013005601b403d80b3035e023c0018529013a029c30390a12a16146c46e8d468057005c02d801300a602cc1aa802b035e027405393f501320284342868d092223742228318805700ac02d406d800a004202dc043002e0d540298005011201b2029c05b00a501b65b880790b09016e00b806d01ea445404280fb0c72004c0cf835500b60db406192f2810b42a4041c105015a4b9ca82811a80db005c0d8800f06aa024c041812b01321a1424c8491088a087c0368ca32636146404285531b3501b65b38cc5049e32ec28c8b650aa60bfc05780c700d9026605883388107005c013800f00260d548e3808301520ce2041c01706aa020a049c01706aa000c0518d32810b005c1aa8b67010a000c6994085802e4fd405a84590209014e1aa80170086) (ReplayFast.packedGroup 1 0x1000a000c158815700110016001832d00c1000659f800080070d941ae8001801e005c005811b001a000400380050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31043 : (runProg 6 (evenMask 217) (s31043,get4 s31043 0) p31043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h46 h47 h64 h78 h79 h86 h91 h96 h103 h106 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31043 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R (R Z7740 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R Z4893 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6106,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4231,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1169,Z5404,Z1169,Z1169⟩,⟨(R Z2077 u103 103),Z6418,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2929 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4530 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),(R Z5660 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2292 u106 106),Z6738,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7339 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4770 u29 29) u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1634 96),Z5809,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2606,(R Z6914 u47 47),Z2606,Z2606⟩,⟨Z3632,Z7468,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7787 u46 46),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5226 u29 29),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1945 u46 46),Z6170,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2780 117),(R Z7065 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4291,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1215,(R Z5531 u29 29),Z1215,Z1215⟩,⟨(R Z2157 u46 46),Z6509,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),Z7196,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4578 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1409,Z5700,Z1409,Z1409⟩,⟨(R u109 Z2377 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3357,(R (R Z7382 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4817 u29 29) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u1 Z1663 1),Z5849,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z6942 u46 46),Z2662,Z2662⟩,⟨Z3680,Z7495,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3995 u29 29) u78 78),(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5276 u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1974,Z6250,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z7091 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4394 u29 29),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5550 u29 29) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,(R Z6638 u46 46),Z2224,Z2224⟩,⟨Z3052,Z7260,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z555 4),Z4656,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),(R Z5744 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6852 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3427,Z7405,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4848 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u106 106),Z5958,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2684,(R (R Z6981 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3721,(R (R Z7577 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4043 u78 78),Z7835,(R u4 Z154 4)⟩,⟨Z1134,(R (R Z5330 u29 29) u106 106),Z1134,Z1134⟩,⟨Z2039,(R Z6334 u46 46),Z2039,Z2039⟩,⟨(R Z2883 u64 64),(R Z7134 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4420 u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R Z5574 u29 29),Z1316,Z1316⟩,⟨Z2256,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4696,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),(R Z5775 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6892,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R Z7440 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4866 u78 78) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1817 u103 103),(R (R Z6026 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2710,Z7010,Z2710,Z2710⟩,⟨Z3782,(R (R Z7672 u64 64) u128 128),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R (R Z7747 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4897 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6122,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z7044,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z4243,Z175,Z175⟩,⟨Z1178,Z5412,Z1178,Z1178⟩,⟨(R Z2081 u103 103),Z6430,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2942 121),Z7177,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4538 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R Z5669 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u109 Z2323 109),(R Z6745 u47 47),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7350 u47 47),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4785 u29 29) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1640 96),Z5813,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2610,Z6921,Z2610,Z2610⟩,⟨Z3641,(R (R Z7473 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z5231 u29 29),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1955,Z6186,Z1955,Z1955⟩,⟨(R u117 Z2784 117),Z7070,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,Z4300,Z250,Z250⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5537 u29 29) u103 103),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2161 u46 46),Z6526,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2974 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨(R (R Z1419 u27 27) u32 32),Z5705,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 Z2428 109),Z6787,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3375,(R (R Z7387 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4822 u29 29) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6953,Z2667,Z2667⟩,⟨Z3686,Z7513,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4009 u78 78) u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),Z88⟩,⟨(R u86 Z1120 86),Z5297,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1990,Z6274,Z1990,Z1990⟩,⟨(R u53 Z2822 53),Z7096,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4402 u29 29),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5555 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u123 123),Z6654,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3075 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4668,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1485,(R Z5748 u103 103),Z1485,Z1485⟩,⟨Z2485,(R Z6870 u46 46),Z2485,Z2485⟩,⟨Z3460,Z7416,Z3460,Z3460⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4853 u78 78) u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1764 u106 106),Z5974,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2695,Z6990,Z2695,Z2695⟩,⟨Z3729,(R Z7601 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4047 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1146,(R Z5337 u29 29),Z1146,Z1146⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨Z2901,(R Z7142 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z373 68),Z4488,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1327,(R Z5578 u29 29),Z1327,Z1327⟩,⟨Z2266,Z6716,Z2266,Z2266⟩,⟨(R (R Z3181 u46 46) u64 64),Z7296,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u109 Z645 109),Z4703,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5781 u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R Z7449 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z966,(R Z4872 u78 78),Z966,Z966⟩,⟨(R u4 Z1827 4),Z6042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2716,(R Z7018 u46 46),Z2716,Z2716⟩,⟨Z3789,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R (R Z7762 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4901 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z6145,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7053,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4258 u29 29),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z5522 u29 29) u106 106),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6462,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2946,(R Z7184 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z450,(R Z4551 u103 103),Z450,Z450⟩,⟨(R u91 Z1381 91),Z5677,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u109 Z2334 109),Z6764,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3317,(R (R Z7361 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z716 15),(R Z4792 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),Z5839,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R Z6928 u46 46),Z2634,Z2634⟩,⟨Z3647,(R (R Z7478 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3894 u78 78),Z7798,(R u65 Z31 65)⟩,⟨(R u86 Z1104 86),(R Z5247 u103 103),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1964,(R Z6218 u46 46),Z1964,Z1964⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7076,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4310,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1224 86),(R (R Z5541 u29 29) u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2210 u47 47),(R (R Z6566 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2981 121),Z7220,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z523,Z4612,Z523,Z523⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5716 u103 103) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6792 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3412,(R Z7393 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4838 u78 78) u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1726,Z5863,Z1726,Z1726⟩,⟨Z2672,Z6965,Z2672,Z2672⟩,⟨Z3707,(R (R Z7538 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4028 u78 78),(R Z7820 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),Z5303,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2002 u47 47),Z6294,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2843 117),(R Z7114 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4407 u29 29),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1291,(R Z5566 u29 29),Z1291,Z1291⟩,⟨(R Z2241 u123 123),(R (R Z6670 u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3094,(R Z7275 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z577 68),Z4677,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u125 125),(R Z5755 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2493,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2493,Z2493⟩,⟨Z3473,Z7428,Z3473,Z3473⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4857 u78 78) u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,⟨Z3760,(R (R Z7632 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4200 u29 29),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1155,(R Z5373 u106 106),Z1155,Z1155⟩,⟨Z2056,Z6377,Z2056,Z2056⟩,⟨Z2908,(R (R Z7151 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z384,Z4498,Z384,Z384⟩,⟨Z1331,(R Z5582 u29 29),Z1331,Z1331⟩,⟨Z2275,(R Z6728 u47 47),Z2275,Z2275⟩,⟨(R (R Z3205 u125 125) u128 128),Z7302,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z655,Z4714,Z655,Z655⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5785 u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2581,Z6902,Z2581,Z2581⟩,⟨Z3582,(R Z7457 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z978 4),(R Z4883 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6077,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z7024 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3806,(R Z7702 u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7773 u47 47),(R u1 Z18 1)⟩,⟨(R u53 Z1039 53),(R Z5198 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6158 u47 47),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2756 53),Z7058,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4274 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5527 u29 29),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6478 u46 46),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2950 57),Z7190,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z462,(R Z4568 u106 106),Z462,Z462⟩,⟨(R (R u91 Z1391 91) u123 123),Z5691,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6769,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3351,(R (R Z7369 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4798 u78 78),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5845,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2649,Z6935,Z2649,Z2649⟩,⟨Z3672,(R Z7484 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),Z7803,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1110 86),(R Z5262 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1970,Z6234,Z1970,Z1970⟩,⟨(R u53 Z2808 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4382 u29 29) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5546 u29 29) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2216,Z6594,Z2216,Z2216⟩,⟨(R u57 Z3002 57),Z7242,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,Z4616,Z546,Z546⟩,⟨(R u96 Z1431 96),(R Z5736 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z6838 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3418,Z7399,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z819 1),(R Z4843 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1736,Z5868,Z1736,Z1736⟩,⟨Z2678,Z6976,Z2678,Z2678⟩,⟨Z3713,(R (R Z7566 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4038 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),Z5310,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2033,Z6310,Z2033,Z2033⟩,⟨Z2859,Z7123,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R Z4414 u29 29),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5570 u29 29),Z1302,Z1302⟩,⟨Z2245,(R (R Z6686 u64 64) u128 128),Z2245,Z2245⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7284 u47 47),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4683,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1521 u22 22) u29 29) u32 32),(R Z5760 u106 106),(R (R (R Z1521 u22 22) u29 29) u32 32),(R (R (R Z1521 u22 22) u29 29) u32 32)⟩,⟨(R Z2503 u128 128),Z6886,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4862 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1813 u103 103),Z6010,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2705,(R Z7005 u46 46),Z2705,Z2705⟩,⟨Z3775,(R Z7656 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4214 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5386,Z1161,Z1161⟩,⟨Z2071,(R (R Z6398 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R Z7164 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4510,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,(R Z5586 u29 29),Z1337,Z1337⟩,⟨Z2287,Z6734,Z2287,Z2287⟩,⟨(R Z3209 u125 125),Z7309,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z663,Z4724,Z663,Z663⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5802,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2599,Z6908,Z2599,Z2599⟩,⟨Z3601,Z7462,Z3601,Z3601⟩⟩,⟨⟨(R u4 Z986 4),(R Z4889 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z6090 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3828,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7743,(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R Z4894 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6110,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7037,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4234,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1175,Z5405,Z1175,Z1175⟩,⟨(R Z2078 u103 103),Z6422,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4532 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R Z5661 u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2293,Z6740,Z2293,Z2293⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7340 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4781 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1635 96),Z5810,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2607,(R (R Z6916 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3633,Z7469,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7788 u47 47),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5228 u29 29),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1948 u46 46),Z6174,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2781 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,Z4294,Z225,Z225⟩,⟨(R u96 Z1216 96),(R (R (R Z5532 u29 29) u103 103) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2158 u46 46),Z6510,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4579 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1410,Z5701,Z1410,Z1410⟩,⟨(R u109 Z2382 109),Z6780,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3359,Z7383,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4819 u29 29) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u65 Z1689 65),Z5852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),(R Z6943 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3682,Z7499,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3996 u29 29) u78 78),(R Z7809 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1117 86),Z5279,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1975,Z6254,Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z7093,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4396 u29 29),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5552 u29 29),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2228,(R Z6642 u47 47),Z2228,Z2228⟩,⟨Z3072,(R Z7261 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z557 4),Z4658,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,(R Z5745 u103 103),Z1476,Z1476⟩,⟨Z2481,(R Z6853 u47 47),Z2481,Z2481⟩,⟨Z3428,(R (R Z7410 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R (R Z4849 u78 78) u103 103) u106 106),Z859,Z859⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨Z2692,Z6985,Z2692,Z2692⟩,⟨Z3725,Z7586,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4044 u78 78),(R (R Z7836 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1135,(R Z5333 u29 29),Z1135,Z1135⟩,⟨Z2040,(R Z6338 u47 47),Z2040,Z2040⟩,⟨Z2891,Z7135,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),(R Z4472 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5575 u29 29),Z1317,Z1317⟩,⟨Z2258,(R Z6702 u47 47),Z2258,Z2258⟩,⟨Z3158,(R (R Z7292 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z595,Z4698,Z595,Z595⟩,⟨(R u86 Z1535 86),(R Z5776 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6893,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3542,(R Z7441 u47 47),Z3542,Z3542⟩⟩,⟨⟨Z956,(R (R Z4867 u78 78) u106 106),Z956,Z956⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨Z2713,(R Z7012 u46 46),Z2713,Z2713⟩,⟨Z3784,(R (R Z7677 u64 64) u128 128),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3860,(R (R Z7753 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),(R Z4898 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6126,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z7047,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4246,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,Z5413,Z1179,Z1179⟩,⟨Z2082,Z6442,Z2082,Z2082⟩,⟨(R u121 Z2943 121),Z7179,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4544 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),Z5673,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u109 Z2325 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7352 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4787 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1643 96),Z5814,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2611,Z6923,Z2611,Z2611⟩,⟨Z3642,Z7474,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5232 u29 29),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨(R u117 Z2785 117),Z7071,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4302,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1221 86),(R (R Z5538 u29 29) u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2162 u46 46),(R (R Z6530 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2976 121),Z7204,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4600,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1420 u32 32),Z5707,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2430 109),Z6788,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3376,(R Z7389 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z771,(R (R Z4823 u29 29) u78 78),Z771,Z771⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨Z2668,Z6957,Z2668,Z2668⟩,⟨Z3690,Z7520,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4011 u78 78) u106 106),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1121 86),Z5298,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1998 u47 47),(R Z6278 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z7098,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4404 u29 29),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R Z5556 u29 29),Z1288,Z1288⟩,⟨(R Z2238 u123 123),(R Z6658 u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3078 u64 64),Z7266,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4670,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1487,(R Z5749 u103 103),Z1487,Z1487⟩,⟨Z2487,(R (R Z6873 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3465,Z7421,Z3465,Z3465⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4854 u78 78) u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2697,(R (R Z6991 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3756,(R (R Z7604 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4190,(R (R Z7842 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1151,(R Z5338 u29 29),Z1151,Z1151⟩,⟨Z2047,Z6354,Z2047,Z2047⟩,⟨Z2904,(R (R Z7144 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z377 68),Z4490,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R Z5579 u29 29),Z1328,Z1328⟩,⟨Z2268,Z6722,Z2268,Z2268⟩,⟨(R (R Z3182 u46 46) u64 64),Z7297,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4705,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u86 Z1544 86),(R Z5782 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6899,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R Z7450 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z970,(R Z4873 u78 78),Z970,Z970⟩,⟨(R u4 Z1828 4),Z6050,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2717,(R Z7019 u47 47),Z2717,Z2717⟩,⟨Z3799,(R (R Z7687 u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4902 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6146,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2753,Z7055,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z4268,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1189,(R Z5523 u29 29),Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z6466,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z7185 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R Z4552 u103 103),Z453,Z453⟩,⟨(R u91 Z1384 91),Z5678,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2336 109),Z6766,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3331,Z7365,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z717 15),(R Z4793 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1653 96),Z5841,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2635,(R Z6929 u47 47),Z2635,Z2635⟩,⟨Z3649,(R Z7479 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3910,(R Z7799 u46 46),(R u65 Z32 65)⟩,⟨(R u86 Z1105 86),Z5251,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1965,(R Z6222 u47 47),Z1965,Z1965⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7077,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4374 u29 29),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1226 96),(R (R Z5542 u29 29) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2212 u47 47),Z6574,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2998 u106 106),(R Z7235 u47 47),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u91 Z529 91),Z4613,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5723 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,⟨Z3413,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4839 u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨Z2674,(R Z6967 u46 46),Z2674,Z2674⟩,⟨Z3708,Z7544,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),Z5306,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4408 u29 29),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1294,(R Z5567 u29 29),Z1294,Z1294⟩,⟨Z2242,(R Z6674 u46 46),Z2242,Z2242⟩,⟨Z3098,(R Z7279 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z580 68),Z4679,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1499 u125 125),(R Z5756 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2495,(R (R Z6883 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3488,(R Z7430 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z914,(R (R Z4858 u78 78) u103 103),Z914,Z914⟩,⟨Z1789,Z5998,Z1789,Z1789⟩,⟨Z2701,(R (R Z7000 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3761,Z7641,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4206,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1156,(R Z5376 u106 106),Z1156,Z1156⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,⟨(R Z2909 u128 128),Z7158,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z387,Z4500,Z387,Z387⟩,⟨Z1334,(R Z5583 u29 29),Z1334,Z1334⟩,⟨Z2276,(R (R Z6730 u64 64) u128 128),Z2276,Z2276⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7303 u46 46),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4718,Z657,Z657⟩,⟨(R u96 Z1581 96),(R Z5786 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,⟨Z3583,(R Z7458 u47 47),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z980 4),(R Z4885 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6078,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3823,(R (R Z7704 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7779 u47 47),(R u65 Z20 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5223 u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z7062,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4275 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5528 u29 29),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2138,Z6486,Z2138,Z2138⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z464,(R Z4570 u106 106),Z464,Z464⟩,⟨(R (R u91 Z1392 91) u123 123),Z5694,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6774,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3352,(R (R Z7376 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4814 u29 29) u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5846,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩,⟨Z3674,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3988 u78 78),(R Z7804 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5267 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨(R u53 Z2809 53),Z7084,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z304,(R (R Z4384 u29 29) u106 106),Z304,Z304⟩,⟨(R u121 Z1268 121),(R (R Z5547 u29 29) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R (R Z6626 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z3010 57),(R Z7245 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4619,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1432 96),(R Z5738 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6844 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3420,Z7400,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R Z4845 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z5869,Z1738,Z1738⟩,⟨Z2680,(R Z6978 u46 46),Z2680,Z2680⟩,⟨Z3716,Z7567,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4039 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨Z2034,Z6322,Z2034,Z2034⟩,⟨Z2878,(R (R Z7127 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R Z4416 u29 29),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5571 u29 29),Z1305,Z1305⟩,⟨Z2247,(R (R Z6690 u46 46) u47 47),Z2247,Z2247⟩,⟨(R Z3102 u123 123),(R (R Z7286 u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),(R Z5770 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2504 u128 128),Z6887,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4863 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1814 u103 103),(R Z6014 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2706,(R Z7006 u47 47),Z2706,Z2706⟩,⟨Z3776,(R Z7657 u47 47),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4220,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1162,Z5387,Z1162,Z1162⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4516 u103 103) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5653 u103 103) u106 106),Z1338,Z1338⟩,⟨(R Z2289 u106 106),Z6735,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,Z7321,Z3211,Z3211⟩⟩,⟨⟨Z664,Z4726,Z664,Z664⟩,⟨(R u96 Z1588 96),Z5803,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2600,Z6910,Z2600,Z2600⟩,⟨Z3603,(R Z7464 u46 46),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z987 4),(R Z4890 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6094,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3829,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7745 u47 47),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R Z4895 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6114,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z7038,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z5408,Z1176,Z1176⟩,⟨(R Z2079 u103 103),Z6425,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4534 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z5662 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2294 u106 106),Z6743,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3237 u47 47),(R (R Z7342 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4782 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1637 96),Z5811,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2608,Z6917,Z2608,Z2608⟩,⟨Z3635,(R Z7470 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R (R Z7790 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z5229 u29 29),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),Z6178,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z7068,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨(R u96 Z1217 96),(R (R Z5535 u29 29) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2159 u46 46),Z6514,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7198 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4582 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5702,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2388,Z6781,Z2388,Z2388⟩,⟨Z3372,(R Z7384 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4820 u29 29) u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u65 Z1692 65),Z5853,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),(R (R Z6945 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3683,Z7501,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4004 u78 78),Z7810,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),Z5284,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1976,Z6266,Z1976,Z1976⟩,⟨(R u53 Z2820 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4398 u29 29),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5553 u29 29),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,Z6646,Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R Z7262 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4660,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,(R Z5746 u103 103),Z1479,Z1479⟩,⟨Z2482,(R (R Z6855 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3430,Z7411,Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z4850 u78 78) u103 103),Z864,Z864⟩,⟨(R Z1762 u106 106),Z5966,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,Z6986,Z2693,Z2693⟩,⟨Z3726,(R (R Z7587 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4045 u78 78),(R (R Z7837 u46 46) u47 47),(R u4 Z157 4)⟩,⟨Z1137,(R Z5335 u29 29),Z1137,Z1137⟩,⟨Z2044,Z6342,Z2044,Z2044⟩,⟨Z2895,(R (R Z7136 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R Z4474 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z5576 u29 29),Z1325,Z1325⟩,⟨Z2259,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2259,Z2259⟩,⟨(R (R Z3179 u46 46) u64 64),Z7294,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z599,Z4701,Z599,Z599⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5779 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6894,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3545,Z7442,Z3545,Z3545⟩⟩,⟨⟨(R u91 Z958 91),(R Z4870 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),Z6034,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2714,(R Z7013 u47 47),Z2714,Z2714⟩,⟨Z3786,(R (R Z7681 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R (R Z7758 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R Z4899 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z6130,Z1865,Z1865⟩,⟨(R u117 Z2748 117),Z7048,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4250,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,Z5414,Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z7182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R Z4548 u103 103),Z436,Z436⟩,⟨(R u91 Z1378 91),Z5675,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u109 Z2328 109),Z6758,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7358 u46 46),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4788 u78 78) u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1644 96),Z5816,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,⟨Z3644,(R Z7475 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R (R Z7796 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z5233 u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6210,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7072,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4303,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5539 u29 29) u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2189,(R Z6554 u46 46),Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z7205,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4604,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5708 u103 103) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2433,(R Z6789 u46 46),Z2433,Z2433⟩,⟨Z3380,(R (R Z7391 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4824 u29 29) u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨Z2670,(R (R Z6958 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3691,Z7522,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4012 u78 78) u106 106),(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),Z5299,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2000,Z6286,Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z7109,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4405 u29 29),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1289,(R Z5557 u29 29),Z1289,Z1289⟩,⟨(R Z2239 u123 123),(R Z6662 u47 47),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3092,(R (R Z7271 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1495 u125 125),(R Z5750 u103 103),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2489,(R (R Z6877 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3470,(R (R Z7422 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4855 u78 78) u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1776,Z5986,Z1776,Z1776⟩,⟨Z2698,(R Z6997 u46 46),Z2698,Z2698⟩,⟨Z3758,(R (R Z7622 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4192,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1152,(R Z5339 u29 29),Z1152,Z1152⟩,⟨Z2052,Z6358,Z2052,Z2052⟩,⟨(R Z2906 u128 128),(R Z7148 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4494,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R Z5580 u29 29),Z1329,Z1329⟩,⟨Z2273,Z6725,Z2273,Z2273⟩,⟨(R (R Z3184 u46 46) u64 64),Z7298,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z653,Z4707,Z653,Z653⟩,⟨Z1553,(R Z5783 u106 106),Z1553,Z1553⟩,⟨Z2560,(R (R Z6900 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3550,(R (R Z7452 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z973 4),(R Z4874 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6054,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2718,(R (R Z7021 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3801,Z7688,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1023,(R Z4903 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6150,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z7056,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4270 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5525 u29 29),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2125 121),Z6470,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z7186,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,(R Z4564 u106 106),Z459,Z459⟩,⟨(R (R u91 Z1389 91) u123 123),Z5679,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6767,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3337,(R Z7367 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z719 15),(R Z4795 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5843,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2645,(R (R Z6931 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3651,(R Z7480 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u78 78),(R Z7800 u47 47),(R u65 Z33 65)⟩,⟨(R u86 Z1107 86),Z5252,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1967,Z6226,Z1967,Z1967⟩,⟨Z2806,(R Z7078 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R Z4376 u29 29),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1228 96),(R (R Z5544 u29 29) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2213,Z6577,Z2213,Z2213⟩,⟨(R u57 Z3000 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4614,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5724 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2472,(R (R Z6828 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3415,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R Z4840 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5865,Z1734,Z1734⟩,⟨Z2675,Z6969,Z2675,Z2675⟩,⟨Z3710,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4034 u78 78),(R Z7824 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),Z5307,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z7118,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4410 u29 29),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5568 u29 29),Z1299,Z1299⟩,⟨Z2243,(R Z6678 u47 47),Z2243,Z2243⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7280 u47 47),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4680,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5757 u106 106),Z1500,Z1500⟩,⟨Z2498,Z6884,Z2498,Z2498⟩,⟨Z3489,(R Z7431 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z4859 u78 78) u106 106),Z917,Z917⟩,⟨Z1799,Z6002,Z1799,Z1799⟩,⟨Z2703,Z7001,Z2703,Z2703⟩,⟨Z3762,(R (R Z7642 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4210 u103 103),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1158,(R Z5379 u106 106),Z1158,Z1158⟩,⟨Z2068,Z6382,Z2068,Z2068⟩,⟨(R Z2910 u128 128),(R Z7159 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4502,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5584 u29 29),Z1335,Z1335⟩,⟨Z2278,Z6732,Z2278,Z2278⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7304 u47 47),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z658,Z4719,Z658,Z658⟩,⟨(R u96 Z1583 96),(R Z5788 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,⟨Z3585,(R (R Z7460 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z982 4),(R Z4887 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6082,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z7027 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3826,(R (R Z7711 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7784 u47 47),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5224 u29 29) u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1931,(R (R Z6165 u64 64) u128 128),Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z7063,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4278,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1212 86),(R Z5529 u29 29),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2145,(R (R Z6490 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z7193,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z466,(R Z4572 u106 106),Z466,Z466⟩,⟨(R (R u91 Z1393 91) u123 123),Z5698,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6775 u46 46),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3353,Z7378,Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z4815 u29 29) u78 78) u103 103),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5847,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2660 u123 123),Z6940,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3675,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3993 u29 29) u78 78),(R Z7805 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5271 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1972,Z6242,Z1972,Z1972⟩,⟨(R u53 Z2810 53),Z7086,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z310,(R Z4386 u29 29),Z310,Z310⟩,⟨(R u121 Z1270 121),(R (R Z5548 u29 29) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6630,Z2220,Z2220⟩,⟨(R u57 Z3011 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),(R Z5742 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6845 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3422,Z7401,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4846 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5871,Z1744,Z1744⟩,⟨Z2681,(R Z6979 u47 47),Z2681,Z2681⟩,⟨Z3718,(R Z7574 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4040 u78 78),(R (R Z7832 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1130,(R Z5328 u29 29),Z1130,Z1130⟩,⟨Z2035,Z6326,Z2035,Z2035⟩,⟨(R Z2880 u64 64),Z7128,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4418 u29 29),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1307,(R Z5572 u29 29),Z1307,Z1307⟩,⟨Z2248,(R Z6694 u46 46),Z2248,Z2248⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7287 u46 46) u47 47),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4690,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5773 u106 106),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2505 u128 128),Z6888,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3505,Z7438,Z3505,Z3505⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4864 u78 78) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,(R Z6018 u47 47),Z1815,Z1815⟩,⟨Z2707,Z7007,Z2707,Z2707⟩,⟨Z3778,(R (R Z7659 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4226,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,Z5401,Z1163,Z1163⟩,⟨Z2073,Z6406,Z2073,Z2073⟩,⟨(R u57 Z2922 57),(R Z7168 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4520 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5658 u103 103),Z1339,Z1339⟩,⟨(R Z2290 u106 106),Z6736,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7331 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z666,Z4727,Z666,Z666⟩,⟨(R u91 Z1590 91),Z5804,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6911,Z2601,Z2601⟩,⟨Z3613,(R Z7465 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z989 4),(R Z4891 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3830,(R Z7737 u46 46),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,Z7746,(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z4896 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6118,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z7042,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4242,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R Z2080 u103 103),Z6426,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2934 121),Z7176,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4536 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R Z5663 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u109 Z2322 109),(R Z6744 u46 46),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3257,Z7343,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z707 15),(R Z4783 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1638 96),Z5812,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2609,Z6920,Z2609,Z2609⟩,⟨Z3637,(R Z7471 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R (R Z7791 u46 46) u47 47),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z5230 u29 29),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7069,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4298,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1218,(R (R Z5536 u29 29) u103 103),Z1218,Z1218⟩,⟨Z2160,(R Z6522 u47 47),Z2160,Z2160⟩,⟨(R u121 Z2973 121),(R Z7199 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4586 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1418 u27 27),Z5704,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6783,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3373,(R Z7385 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4821 u29 29) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6952,Z2666,Z2666⟩,⟨Z3684,Z7510,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4008 u78 78) u103 103),(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1119 86),Z5296,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1984,Z6270,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7095,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R Z4400 u29 29),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5554 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R (R Z6650 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3074 u64 64),Z7263,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,(R Z5747 u103 103),Z1481,Z1481⟩,⟨Z2484,Z6861,Z2484,Z2484⟩,⟨Z3456,Z7412,Z3456,Z3456⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4852 u78 78) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1763 u106 106),Z5970,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,(R Z6989 u47 47),Z2694,Z2694⟩,⟨Z3727,(R (R Z7596 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4046 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1141,(R Z5336 u29 29),Z1141,Z1141⟩,⟨Z2045,(R (R Z6346 u64 64) u128 128),Z2045,Z2045⟩,⟨Z2897,(R Z7141 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),Z4480,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R Z5577 u29 29),Z1326,Z1326⟩,⟨Z2264,(R (R Z6710 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3180 u64 64),Z7295,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4702,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1539 96),(R Z5780 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6895,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R (R Z7443 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z961 91),(R Z4871 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1825 4),Z6038,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,(R (R Z7015 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3787,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R Z7760 u47 47),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z4900 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6142,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4252,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1181,(R (R Z5521 u29 29) u103 103),Z1181,Z1181⟩,⟨(R u57 Z2091 57),Z6450,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z7183,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨Z440,(R Z4550 u103 103),Z440,Z440⟩,⟨(R u91 Z1379 91),Z5676,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u109 Z2330 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7359 u47 47),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4789 u78 78) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1646 96),Z5838,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,Z6927,Z2623,Z2623⟩,⟨Z3645,(R Z7476 u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7797,(R u65 Z30 65)⟩,⟨(R u86 Z1103 86),(R Z5234 u29 29),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u117 Z2787 117),Z7075,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u86 Z257 86),Z4306,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5540 u29 29) u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z7216,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4608,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1424 91),(R (R Z5714 u103 103) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u109 Z2439 109),(R Z6790 u47 47),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3382,(R (R Z7392 u46 46) u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4825 u29 29) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1723,Z5861,Z1723,Z1723⟩,⟨Z2671,Z6964,Z2671,Z2671⟩,⟨Z3696,(R (R Z7530 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4016 u78 78),(R Z7819 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),Z5302,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2001 u47 47),(R (R Z6290 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2836 117),Z7113,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4406 u29 29),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1290,(R Z5558 u29 29),Z1290,Z1290⟩,⟨(R Z2240 u123 123),Z6666,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3093,(R Z7274 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),Z4676,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1497 u125 125),(R Z5752 u103 103),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2491,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2491,Z2491⟩,⟨Z3471,Z7423,Z3471,Z3471⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4856 u78 78) u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1782,Z5990,Z1782,Z1782⟩,⟨Z2699,(R Z6998 u47 47),Z2699,Z2699⟩,⟨Z3759,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4198 u29 29),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1154,(R Z5372 u103 103),Z1154,Z1154⟩,⟨Z2055,Z6366,Z2055,Z2055⟩,⟨(R Z2907 u128 128),Z7150,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4496,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R Z5581 u29 29),Z1330,Z1330⟩,⟨Z2274,(R Z6727 u46 46),Z2274,Z2274⟩,⟨Z3201,Z7301,Z3201,Z3201⟩⟩,⟨⟨Z654,Z4708,Z654,Z654⟩,⟨(R u15 Z1573 15),(R Z5784 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2576,Z6901,Z2576,Z2576⟩,⟨Z3570,Z7456,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z976 4),(R Z4875 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6074,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z7023 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3803,(R (R Z7696 u64 64) u128 128),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R (R Z7768 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u53 Z1036 53),(R Z5194 u29 29),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6154 u46 46),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2755 53),Z7057,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4272 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z5526 u29 29),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6474,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2949 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z461,(R Z4566 u106 106),Z461,Z461⟩,⟨(R (R u91 Z1390 91) u123 123),Z5690,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6768,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3341,Z7368,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z722 15),(R Z4797 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5844,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2646,Z6934,Z2646,Z2646⟩,⟨Z3671,(R (R Z7482 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u78 78),(R (R Z7802 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u86 Z1108 86),Z5255,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1968,(R (R Z6230 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z7079 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4380 u29 29) u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1235,(R (R Z5545 u29 29) u106 106),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R Z6585 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4615,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1429 91),(R Z5735 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6829,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7397 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),(R Z4842 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,Z5867,Z1735,Z1735⟩,⟨Z2677,(R (R Z6970 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3712,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4036 u78 78),(R (R Z7827 u46 46) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),Z5309,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2032,Z6306,Z2032,Z2032⟩,⟨(R Z2857 u103 103),Z7119,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4412 u29 29),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z5569 u29 29),Z1300,Z1300⟩,⟨Z2244,Z6682,Z2244,Z2244⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4682,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,(R Z5758 u106 106),Z1519,Z1519⟩,⟨(R Z2501 u128 128),Z6885,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3491,(R (R Z7433 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z924,(R (R Z4861 u78 78) u106 106),Z924,Z924⟩,⟨Z1805,Z6006,Z1805,Z1805⟩,⟨Z2704,Z7004,Z2704,Z2704⟩,⟨Z3763,(R (R Z7651 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4212 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,(R Z5381 u106 106),Z1160,Z1160⟩,⟨Z2070,Z6394,Z2070,Z2070⟩,⟨(R Z2911 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5585 u29 29),Z1336,Z1336⟩,⟨Z2285,Z6733,Z2285,Z2285⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z660,Z4722,Z660,Z660⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5800,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2597,Z6906,Z2597,Z2597⟩,⟨Z3586,Z7461,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z984 4),(R Z4888 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z6086 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7028 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3827,(R (R Z7722 u64 64) u128 128),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R (R Z7786 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5225 u29 29) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1937,(R (R Z6166 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z7064 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4286,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),(R Z5530 u29 29),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u57 Z2953 57),Z7195,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4574 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,Z5699,Z1394,Z1394⟩,⟨(R u109 Z2376 109),(R Z6776 u47 47),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3355,(R Z7380 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R (R Z4816 u29 29) u78 78) u106 106),Z758,Z758⟩,⟨Z1659,Z5848,Z1659,Z1659⟩,⟨(R Z2661 u123 123),Z6941,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3677,(R (R Z7488 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3994 u29 29) u78 78),Z7806,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1115 86),(R Z5274 u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1973,Z6246,Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z7087,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4388 u29 29),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5549 u29 29) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6634,Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4652,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),(R Z5743 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3424,Z7404,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨Z2683,Z6980,Z2683,Z2683⟩,⟨Z3719,Z7576,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4042 u78 78),(R Z7834 u47 47),(R u4 Z153 4)⟩,⟨Z1132,(R (R Z5329 u29 29) u103 103),Z1132,Z1132⟩,⟨Z2038,Z6330,Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z7133 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4419 u29 29),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,(R Z5573 u29 29),Z1313,Z1313⟩,⟨Z2254,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4692,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),(R Z5774 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2506 u128 128),Z6889,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3517,Z7439,Z3517,Z3517⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4865 u78 78) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1816 u103 103),Z6022,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2709,(R (R Z7008 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3780,(R (R Z7666 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4230,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,Z5403,Z1165,Z1165⟩,⟨Z2076,Z6414,Z2076,Z2076⟩,⟨(R u57 Z2928 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4528 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z5659 u103 103),Z1340,Z1340⟩,⟨(R Z2291 u106 106),Z6737,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3233 u64 64),Z7338,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z669,Z4730,Z669,Z669⟩,⟨(R u96 Z1633 96),Z5806,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2602,(R Z6913 u46 46),Z2602,Z2602⟩,⟨Z3620,(R (R Z7467 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z990 4),(R Z4892 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6102,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3831,(R Z7738 u47 47),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31043 ok31043)
