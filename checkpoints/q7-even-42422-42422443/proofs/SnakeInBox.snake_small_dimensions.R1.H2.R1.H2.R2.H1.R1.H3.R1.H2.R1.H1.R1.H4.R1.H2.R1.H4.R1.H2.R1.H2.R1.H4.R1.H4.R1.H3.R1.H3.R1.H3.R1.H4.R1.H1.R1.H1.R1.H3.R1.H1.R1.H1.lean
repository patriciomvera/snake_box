import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34588 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277145) (lf 999887084515213344) (lf 548869)) (node (lf 1384489) (lf 1008901980485697582) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1022439171270885398) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 747675607630135310) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 8053293063) (lf 8191201142220318539824) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1026920778652483638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 1022439173015715888) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114718383) (lf 720657308400746516) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 8053899269) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 103915996881045) (lf 119854284357710) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 6789068428839538032652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523604031) (lf 8191075027137100775446) (lf 8523604031) (lf 8523604031))) (node (node (lf 10478164998020239958028) (lf 117653516173340) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 34638576148527) (lf 124804905664524) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 990868890009976844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 1044925283839049764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3457381) (lf 8191147092427720228900) (lf 1204363)) (node (lf 12416524453) (lf 1144009971320274990) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 138003206062168) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 7674692289463813898254) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 81000834017446539126980612) (lf 98965106835508) (lf 846777889176649784) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 117660227125306) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134467) (lf 1022435875286089788) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 139646433427463) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 119861129461846) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 8191029985643268849676) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 8560081966206000955414) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 123152148201500) (lf 1318945) (lf 1318945)) (node (lf 12617908384) (lf 1022399588314824718) (lf 12617908384) (lf 12617908384)) (node (lf 53332689952801) (lf 693635716005134350) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 882808891392950332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3457393) (lf 8560280132286187012132) (lf 122887)) (node (lf 12550774955) (lf 98963563331636) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 1022438072430329888) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 8117504219226196017166) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 112159246565452) (lf 8560280143281303289912) (lf 783705509597364358)) (node (lf 11879686289) (lf 112158239735884) (lf 11879686289) (lf 11879686289)) (node (lf 14832672917) (lf 1022431477910601798) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 8560136008302017871892) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 981880382318559260) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 123159932829786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224362949183415074970) (lf 720652910354235404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 891795194289569814) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 95669054717996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 1044959917650018318) (lf 13758963909) (lf 13758963909)) (node (lf 123710025179297) (lf 6936651389728249266190) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195205) (lf 990900780008177734) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3506559) (lf 990883183661137958) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 12080578612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 1022418281623388198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 8559964871516177481748) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 117656804704342) (lf 8560280145480326545468) (lf 10805715087)) (node (lf 12550824083) (lf 112158239932492) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 5534662810227242549260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 720660612841209878) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 100063074762780) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126003273486450842) (lf 15301738596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522847) (lf 8191345243114743496726) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113757855876) (lf 11543707692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 1044959918052671508) (lf 4899528773) (lf 4899528773)) (node (lf 1859747) (lf 972862191437545486) (lf 1859747) (lf 1859747)) (node (lf 3440975) (lf 792721499508572192) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 8117504229121800667168) (lf 286731)) (node (lf 7046766631) (lf 963865985285799982) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 124805576867876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755045) (lf 6936768483318561112078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 94567060324396) (lf 990888681219276848) (lf 10403045515)) (node (lf 34637904994343) (lf 12214730806) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 1022424879901212728) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 8117288049742616723476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 139647037456486) (lf 8117540278809540624454) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 123152819290190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 7305577262904345001996) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204511772910) (lf 8117306065240637866006) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 6375612439) (lf 6845743132) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 1022413881831981068) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269373654) (lf 8560172032700990390284) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178801) (lf 846773497304154160) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8117396144929766834212) (lf 1597587)) (node (lf 15637881001) (lf 1144009971320422446) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 138003608715358) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 8560136005003482988558) (lf 893003) (lf 893003))) (node (node (lf 112711552868493) (lf 100064618463286) (lf 8560136028093227171896) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 9371954898024021098554) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836819) (lf 124807723647038) (lf 14832836819) (lf 14832836819)) (node (lf 2056439) (lf 8560081965106489327636) (lf 2056439) (lf 2056439))) (node (node (lf 819738705199775878) (lf 17046683655) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 9371954913417183887446) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844770185298) (lf 828747003227209740) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3178761) (lf 7674674279463350894614) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 125351171489820) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 1022407284896333838) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 6936642382528994508814) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277113) (lf 990895282450038844) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3424627) (lf 8191147093527231856678) (lf 1171591)) (node (lf 11745452171) (lf 1008905280094470196) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 1022413883442593828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 8560289127390813863950) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 117656804573262) (lf 936852081955291196) (lf 1187857)) (node (lf 3959857203) (lf 963882477960216652) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 1044959921408114758) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007221) (lf 990873288056487956) (lf 2007221) (lf 2007221))) (node (node (lf 10268893333) (lf 11677319196) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 1144034160576168026) (lf 12416622761) (lf 12416622761)) (node (lf 53332555816989) (lf 8117288045344570212364) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 999881586957074454) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1022407285298987028) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 7969669057857863204878) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 1044949473094860880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 125353386082309) (lf 6936804530807277813808) (lf 1253509)) (node (lf 97318390292621) (lf 837769594302578742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1022431475763118118) (lf 1712209) (lf 1712209)) (node (lf 130307430383788) (lf 828747003764080660) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879456909) (lf 119855827959898) (lf 1044943972181000254) (lf 11879456909)) (node (lf 31339638464533) (lf 13691191372) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 6124958620587021942796) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131065) (lf 84672462176278) (lf 8121131065) (lf 8121131065))) (node (node (lf 981886983751221386) (lf 963872580610506780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 139653278580836) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 8560081960708442816524) (lf 8523620447) (lf 8523620447)) (node (lf 3326241) (lf 792721505682587680) (lf 3326241) (lf 3326241))) (node (node (lf 56628540203047) (lf 98967723868206) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 1022408384944848918) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244369) (lf 8560081971703559094304) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8560262115688654241824) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008901981559586862) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 138001058578488) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 8191147080333092323342) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 963865986829303854) (lf 8117504237917893689392) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 918836583800078394) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151123) (lf 1022438074040942648) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 7231862348601457147924) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 917511) (lf 8191327260602071187536) (lf 10182728842672787832836)) (node (lf 1499191) (lf 835662) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 8191020978444014092300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817073) (lf 8117315072439892623382) (lf 8523817073) (lf 8523817073))) (node (node (lf 4228046863) (lf 981902372551442460) (lf 4228046863) (lf 4228046863)) (node (lf 8523341879) (lf 1022424876948422668) (lf 8523341879) (lf 8523341879)) (node (lf 139652943790294) (lf 8117504218126684389388) (lf 139652943790294) (lf 139652943790294)) (node (lf 3309873) (lf 1044931880908816432) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3260777) (lf 8560136017098110894116) (lf 172037)) (node (lf 3020251171) (lf 837768494254080052) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939109294114947084) (lf 1022413883174158368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811083) (lf 999877188910563342) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 100064618741814) (lf 999900278654746680) (lf 918828891648401540)) (node (lf 91882494582086001678942224) (lf 12483166266) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832787605) (lf 124809468690494) (lf 14832787605) (lf 14832787605)) (node (lf 2056419) (lf 7969822183543728963604) (lf 2056419) (lf 2056419))) (node (node (lf 963870385950048390) (lf 94563234840604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 117655798071382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 936833394284298252) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 846759197478977558) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 8053899292) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1022424877082640398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288977) (lf 8117234003248553295886) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 114359544709182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3449251) (lf 7674674288259443916838) (lf 204817)) (node (lf 1417261) (lf 1026919679140855860) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1022424878559035428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 6124994653782087483412) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 8926396494) (lf 1044938474622795836) (lf 5435957263)) (node (lf 12282405043) (lf 119860458373196) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854576788) (lf 1044959922079203408) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147479) (lf 7969930269934786052116) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 98963563118620) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751533025091634) (lf 1026943867859796064) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101305051) (lf 8117306059743079727116) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 8117459187627968741398) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499043) (lf 117659287601196) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 1022420479438716948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 720660612304338958) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293511) (lf 999920073890840668) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 98959536390151) (lf 8191183127821809025072) (lf 1384593)) (node (lf 97318390243469) (lf 112162400469046) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1022418282294476848) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 936833394821169172) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 123154362925152) (lf 990910671452045374) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 1008923970718318670) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 7674485122781442850828) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 999883789738688534) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521685) (lf 12482723868) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 139646433427558) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451407) (lf 8117396131735627300876) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260709) (lf 891800697484918816) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553286) (lf 819750797746552878) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 124804636590102) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 8117288046444081840142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408215) (lf 8560118000500578123808) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8560036937906308562980) (lf 1138823)) (node (lf 11879653543) (lf 1026916380605972526) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 124807858569286) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738601) (lf 7674674275065304383502) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42333143965709) (lf 95666572230702) (lf 8560262124484747264048) (lf 42333143965709)) (node (lf 97318524510351) (lf 1008908577555464250) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 138001326260284) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 6789149498030877360148) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 1089656) (lf 8560289163674697580624) (lf 12147925139)) (node (lf 34638307581975) (lf 139646433427534) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 6936651388628737638412) (lf 14564384969) (lf 14564384969)) (node (lf 211114286514272) (lf 792716001950433302) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 1288081174635479062) (lf 1144031961552699420) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 12685025441) (lf 1022438071088152588) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051105) (lf 8191327223218675843084) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 990893083426783288) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3457387) (lf 8560181053094384680996) (lf 1220741)) (node (lf 3959775267) (lf 8265060178308352278580) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849485) (lf 1022424878290599968) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 8117450176030667472910) (lf 1958125) (lf 1958125))) (node (node (lf 5301723147) (lf 12483338298) (lf 8560226100085774745656) (lf 5301723147)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (node (lf 16443449541) (lf 1022435875822960708) (lf 16443449541) (lf 16443449541)) (node (lf 1859763) (lf 7674692292762348781588) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 94565516541980) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 1144031961552912470) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245001371) (lf 1044919785341386764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7969840199041750106134) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 139646433361948) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 936826796073680910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212121) (lf 6051207674188580175886) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309885) (lf 127553684439102) (lf 3309885) (lf 3309885)))) (node (node (node (lf 598041) (lf 3383707) (lf 8117414160427787976742) (lf 598041)) (node (lf 59927477755949) (lf 12080431156) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523106831) (lf 1022438072698765348) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 7674521155976508391444) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 1105998) (lf 8560226102284798001212) (lf 3288604689)) (node (lf 12550856883) (lf 1026932872072429644) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1022439175968505948) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 8191327227616722354196) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 837769590141796380) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 15033368672) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135155916) (lf 747674508118507532) (lf 123160135155916) (lf 123160135155916)) (node (lf 3408159) (lf 8191291199919214952470) (lf 3408159) (lf 3408159))) (node (node (lf 6641602578041397330052) (lf 9371972904725949218860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 1022431474555158548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827491) (lf 846761401870942222) (lf 827491) (lf 827491)) (node (lf 3457357) (lf 747685503234785312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646761) (lf 125353386082332) (lf 7305757426680649449520) (lf 1646761)) (node (lf 130304812884109) (lf 117659958689846) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461298454544) (lf 1022425978875985968) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 1044919785878257684) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 125352379449349) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 103916265447589) (lf 117655797940302) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 693635715870916620) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 6936696430122569564182) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 1026932871938015260) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 17046683768) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 8117414146134136815628) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 999887088542007328) (lf 3227943) (lf 3227943))) (node (node (lf 783718705347707014) (lf 837765196256067630) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 1022431474689376278) (lf 14564270279) (lf 14564270279)) (node (lf 9003056068993060733092) (lf 738668408375377934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539287) (lf 8560136014899087638560) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90119) (lf 3293529) (lf 1044923081460006944) (lf 90119)) (node (lf 2751782949) (lf 95664357359662) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1044959918186889238) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 7305658328797149446158) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 9060679708) (lf 8560136023695180660784) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 125356540198966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 1044959919931719728) (lf 114912656949392) (lf 114912656949392)) (node (lf 7584194641) (lf 7305631310497920057364) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 8053899271) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 134702322458773) (lf 14630469710) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 6936642381429482881036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 8560009908611962896406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038557708) (lf 119852807864348) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4228341815) (lf 1022405085738827788) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862871) (lf 999876089398935564) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440943) (lf 91269800378406) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3539301) (lf 8560081973902582349860) (lf 1335435)) (node (lf 15637749925) (lf 11677859886) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 124809334964316) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108407095464) (lf 7969840194643703595022) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 81000834017453136196747268) (lf 12080685108) (lf 7674692312553558081592) (lf 81000834017453136196747268)) (node (lf 8781442908838841073806) (lf 119859250413626) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1022438074309378108) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 7969786154746709934100) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546404981246148614) (lf 139647037456504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 9371927891819419615318) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 720660612170121228) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 6936804516513626652694) (lf 3416479) (lf 3416479))) (node (node (lf 2214830105) (lf 123152819290140) (lf 2214830105) (lf 2214830105)) (node (lf 12349472928) (lf 124804905680910) (lf 12349472928) (lf 12349472928)) (node (lf 6510338081) (lf 5903624714399380570126) (lf 6510338081) (lf 6510338081)) (node (lf 3178809) (lf 891816090647707708) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3482023) (lf 6789194543922755797030) (lf 188423)) (node (lf 11611234443) (lf 12080234548) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 1022439171941974048) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 8191291195521168441358) (lf 1958115) (lf 1958115))) (node (node (lf 79174434898054) (lf 112159246712908) (lf 8560289150480558047288) (lf 79174434898054)) (node (lf 797232803100295312) (lf 13690847308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443482261) (lf 1022435875957178438) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 891794094777942036) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1026916379263352860) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 1026940569324912730) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 7305631306099873546252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 936831191234363414) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 810742498443296812) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 1022399588717477908) (lf 15369576645) (lf 15369576645)) (node (lf 123710025113761) (lf 675618013592076302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 999907979262935110) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3539327) (lf 999890383050096678) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1144013269855305780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465358) (lf 124805710331942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 720660612706992148) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 117656804786262) (lf 8560289152679581302844) (lf 11879456911)) (node (lf 1482805) (lf 13691043916) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 693632417335984140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783927) (lf 747682210605482006) (lf 17114783927) (lf 17114783927))) (node (node (lf 119857170497674) (lf 100063611633692) (lf 119857170497674) (lf 119857170497674)) (node (lf 1126003273486385306) (lf 1144039658134306916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332690001999) (lf 7969786150348663422988) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 8560280124589605617686) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 1144008871808794668) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 124804905746454) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 990876589947060238) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 7674638256163890004000) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 8191291205416773091360) (lf 548875)) (node (lf 3288670245) (lf 117659421818926) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 124805711085606) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 792711603903922190) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 11543814188) (lf 999895880608235568) (lf 11476787339)) (node (lf 26941189316623) (lf 12214796342) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1022425979412856888) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 8191075026037589147668) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 9060679792) (lf 8191327255104513048646) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 15033172046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987498056) (lf 7674512144379207122956) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204511772894) (lf 6936723451720333836310) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 4228128783) (lf 7516831772) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1022418279878557708) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621479638) (lf 7969885229540465754124) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211569) (lf 96767358517296) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3457383) (lf 8560118002699601379364) (lf 1597603)) (node (lf 8560118009301034123428) (lf 139649654702126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 127558583795816) (lf 59928551661581) (lf 59928551661581)) (node (lf 892971) (lf 891790796243058702) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 963870384875814966) (lf 936849882932035640) (lf 774698310208405636)) (node (lf 1450033) (lf 1026922977675739194) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 124808529051710) (lf 14564352197) (lf 14564352197)) (node (lf 2023651) (lf 6936804515414115024916) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 828762948696850582) (lf 1026938370838528086) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765696389844770185290) (lf 846761401736724492) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3211529) (lf 8117396137233185439766) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 125351842578460) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1022408384407977998) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 666610814337318926) (lf 6510321745) (lf 6510321745)) (node (lf 3309881) (lf 999902481704796220) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1237127) (lf 3506547) (lf 8560081975002093977638) (lf 1237127)) (node (lf 12550758563) (lf 123157382692916) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 1022418281489170468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 693636815919431700) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 119855827861582) (lf 972880879511126076) (lf 1140973581)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269854691476) (lf 1022435876628267088) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 999880487445446676) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 981883680853491740) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 14630715482) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398229021) (lf 8191075021639542636556) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326229) (lf 1044917583901868054) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 94565516820524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1022408384810631188) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 8117243010447808053262) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211591) (lf 990910675612827736) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 9060532229) (lf 828759092620623920) (lf 1384581)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1022435873809694758) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 846761402273595412) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 119855828041818) (lf 990906273405468734) (lf 14026940557)) (node (lf 33538661720085) (lf 1144026463994839116) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 6493893502061884063756) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032793) (lf 936833394955386902) (lf 8121032793) (lf 8121032793))) (node (node (lf 981886983751221386) (lf 981886979388424220) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 917606) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938767) (lf 828739301411323916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 828750302701617184) (lf 3178789) (lf 3178789))) (node (node (lf 88858040197222780681601030) (lf 9371756733043346669614) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 828744801452490774) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 720654009865863182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260753) (lf 828750296527601696) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 8191345248612301635616) (lf 1138821)) (node (lf 7046832169) (lf 123156980039726) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 124807187480636) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 8560081961807954444302) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 1008901983103090734) (lf 8191291214212866113584) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8265060181606887161914) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586627) (lf 1022439173552586808) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 7674584206371291693076) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 1106032) (lf 8560262142076933308496) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 917582) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 8559955859918876213260) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817057) (lf 8191102048734865047574) (lf 8523817057) (lf 8523817057))) (node (node (lf 6375530511) (lf 117654589980700) (lf 6375530511) (lf 6375530511)) (node (lf 8523341871) (lf 1022425976460066828) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 8191291194421656813580) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 846777895350665272) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3359083) (lf 990882084149510180) (lf 303109)) (node (lf 3959791659) (lf 102266661453876) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1022418281220735008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 1044913185855356942) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 12214902838) (lf 1044936275599540280) (lf 1171471)) (node (lf 11216124826914795126800) (lf 1144016568390123578) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832836805) (lf 127558583386174) (lf 14832836805) (lf 14832836805)) (node (lf 2056403) (lf 8117396136133673811988) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 963864884028997660) (lf 1253401) (lf 1253401)) (node (lf 1107986675685179542) (lf 14362132566) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610379350171) (lf 972862191303327756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7231970436092025864214) (lf 3326217) (lf 3326217))) (node (node (lf 123156108083344) (lf 835612) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1022425976594284558) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 8191020979543525720078) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 118757591285822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335889) (lf 3187075) (lf 8117396146029278461990) (lf 335889)) (node (lf 33538393350181) (lf 9371972909123995729972) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1022425978070679588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 6789077440436839301140) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 9060614222) (lf 7969885255928744820796) (lf 2214731789)) (node (lf 12550840499) (lf 8412724216084984234060) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022438076188426328) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8117504222524730900500) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393365) (lf 98964099989532) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751533025091626) (lf 123152819339360) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123709890977997) (lf 8191093036038052151308) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293463) (lf 8191246163922941165590) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1008900882047959084) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 124804502372372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 747682210068611086) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342663) (lf 1044956070164627548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 112159246352412) (lf 8560118009296671146032) (lf 1646737)) (node (lf 103915728511117) (lf 1008906378532208694) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 1022420481317765168) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 972862191840198676) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 1144037459715145824) (lf 999917870841004094) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 1026938369496236110) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 7969633027961332547596) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040507) (lf 1044919786012475414) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477261) (lf 1144016568389681180) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658617006051033448476) (lf 17046683750) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6376087631) (lf 8191183108030599725068) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 936836693758705696) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 100067235512366) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159881) (lf 1022424877619511318) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 8191075022739054264334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424599) (lf 846764695037116448) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 6789194542823244169252) (lf 1204359)) (node (lf 12416524455) (lf 95665028644910) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 124808529657936) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 8191183109130111352846) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217805837) (lf 95666572296238) (lf 8191345257408394657840) (lf 42334217805837)) (node (lf 97318524477583) (lf 102262098214970) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 1022424880169648188) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 747678906165018644) (lf 811059) (lf 811059))) (node (node (lf 12147957909) (lf 983047) (lf 8560280160873489334360) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 17046683726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 675616914080448524) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635479054) (lf 14630469660) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 12416589985) (lf 1022439170599796748) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 8191345237617185357836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 999900282681540664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1351813) (lf 3539307) (lf 8560226089090658467876) (lf 1351813)) (node (lf 3959775243) (lf 918833287546896436) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 1022425977802244128) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 8191237152325639897102) (lf 1941731) (lf 1941731))) (node (node (lf 5301985295) (lf 112159246368844) (lf 8117540271112959230008) (lf 5301985295)) (node (lf 11879702697) (lf 963882476215320652) (lf 11879702697) (lf 11879702697)) (node (lf 14564237461) (lf 1022438074846249028) (lf 14564237461) (lf 14564237461)) (node (lf 1728691) (lf 7969840197942238478356) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 11543085084) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 14362280022) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 6493974566855176880140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 8117414151631694954518) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 983068) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755716) (lf 1022435872199081998) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025212113) (lf 6124994650483552600078) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 936856484968005700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598057) (lf 3408255) (lf 891803990382592038) (lf 598057)) (node (lf 33538124849165) (lf 1144013269855158324) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 1022439172210409508) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 7969669061156398088212) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 981902375571374166) (lf 8117540273311982485564) (lf 5436088337)) (node (lf 12282388643) (lf 1026932872743518284) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1044959922884509788) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8560262109091584475156) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 963870381587218460) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 139653010145376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 8117315066942334484492) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 8560226081394077073430) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 1144008871808647212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661167575174) (lf 1022435872601735188) (lf 117661167575174) (lf 117661167575174)) (node (lf 843875) (lf 84671925305358) (lf 843875) (lf 843875)) (node (lf 3490125) (lf 8117315077937450762272) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379454317793767374980) (lf 6845333511) (lf 7674692308155511570480) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 119858981978166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461164236816) (lf 1022431476434206768) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 6493974571253223391252) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 125352379449351) (lf 8191246189211708604484) (lf 10403094675)) (node (lf 103916265447573) (lf 14362001486) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 5903624713299868942348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 7674566193072293806102) (lf 2056411) (lf 2056411))) (node (node (lf 51129237020685) (lf 112157031759900) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665325) (lf 1022395190134030348) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604055) (lf 8191201122429109239820) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1044923084815794208) (lf 3309863) (lf 3309863))) (node (node (lf 819747502366670982) (lf 102266258800686) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012103) (lf 1022435872735952918) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 7674584203072756809742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178841) (lf 891800691847708704) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 8117459193125526880288) (lf 155655)) (node (lf 3288670247) (lf 95665028448302) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 124805308432416) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 8117315068041846112270) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 1089564) (lf 891809487940730928) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 100063612026934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329734800) (lf 1022420481854636088) (lf 123159329734800) (lf 123159329734800)) (node (lf 7584161873) (lf 7674566191972782178324) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 1089638) (lf 8191345268403510935620) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1144034160575987790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 666609714825691148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 6936714444521079078934) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214780943) (lf 123151745400860) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 1022407284762116108) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 1044912086343729164) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457327) (lf 990883187822133286) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3359079) (lf 828752495550857252) (lf 1597579)) (node (lf 12416589993) (lf 1144009971320356910) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 138003474497628) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638003880) (lf 8117414147233648443406) (lf 15638003880) (lf 15638003880))) (node (node (lf 81000834017453136398098436) (lf 1144013270325116980) (lf 7969840217733447778360) (lf 81000834017453136398098436)) (node (lf 1071953480082866318) (lf 1008908578629353530) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569923) (lf 1022439173821022268) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8117360107336654782484) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 17046683653) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1008923971792142422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 747682209934393356) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 828744798969462806) (lf 3514795) (lf 3514795))) (node (node (lf 2214830097) (lf 123153356161052) (lf 2214830097) (lf 2214830097)) (node (lf 103366442483872) (lf 137999045214222) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555800657) (lf 6124985643284297842702) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211577) (lf 936852086921494588) (lf 3211577) (lf 3211577)))) (node (node (node (lf 319495) (lf 3506545) (lf 6936768496512700645414) (lf 319495)) (node (lf 11745452195) (lf 117659824472116) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 1044959918857977888) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 8117540248023215046670) (lf 2056431) (lf 2056431))) (node (node (lf 95667176464518) (lf 13691297868) (lf 882808885621538876) (lf 95667176464518)) (node (lf 1466419) (lf 1144026463994495052) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1022438074980466758) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 936830091722735636) (lf 2007269) (lf 2007269))) (node (node (lf 5972959257) (lf 95664357097500) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 14630568026) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 7674566187574735667212) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 972859988790198294) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 98967589650476) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 124804905730068) (lf 15369609413) (lf 15369609413)) (node (lf 123709890961617) (lf 7305586271203111387150) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260741) (lf 972891879056801872) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3309953) (lf 1044926379994890278) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 139650057355316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 1022424878693253158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 747682210471264276) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 117656804851798) (lf 936857579513495614) (lf 14026940559)) (node (lf 33538930286629) (lf 13691125836) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 5903597691702104670220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 792718206879268886) (lf 16577650871) (lf 16577650871))) (node (node (lf 119859250946194) (lf 12214255644) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224218816401005428890) (lf 15301804132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338135) (lf 8117360102938608271372) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 8560289131788860375062) (lf 3244321) (lf 3244321))) (node (node (lf 56628003282983) (lf 139649520484396) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 999883789201817614) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490127) (lf 8117360113933724549152) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 8560226086891635212320) (lf 286739)) (node (lf 3825541157) (lf 119858445107246) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 124806382174256) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498665) (lf 7674638246268285353998) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624270987) (lf 11543085063) (lf 1044931877553029168) (lf 13624270987)) (node (lf 34637904994319) (lf 1144014369366933558) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1022431476971077688) (lf 6107619411) (lf 6107619411)) (node (lf 111225344864161882050265136) (lf 8560009907512451268628) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220629) (lf 917509) (lf 8560262136579375169606) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1144037459110920270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 7969660049559096819724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204511707358) (lf 747680005676646422) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 6375612431) (lf 639004) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1022420478901846028) (lf 4228309039) (lf 4228309039)) (node (lf 139653010940122) (lf 8117459182130410602508) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244337) (lf 936845489851727920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3506535) (lf 846766894060372004) (lf 7158066364012550996100)) (node (lf 1400875) (lf 6863008549512073887796) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1022407286104293408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 936826793187852302) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 1008906381149601846) (lf 972878680487870520) (lf 918813498284261508)) (node (lf 62125695688749) (lf 9371972912422530613306) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352149) (lf 124809065988158) (lf 14564352149) (lf 14564352149)) (node (lf 2023635) (lf 828743699457835028) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 810742494416699420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685277862) (lf 125358687682646) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765696388745191374922) (lf 84671791087628) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227913) (lf 8191183113528157863958) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164750401552) (lf 125352379449372) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 1022413881966198798) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 7674512145478718750734) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 1044938477978583100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3539315) (lf 6936804525309719674918) (lf 1368199)) (node (lf 12550758539) (lf 1026919677932896308) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1022420480512458788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 5903633724897170210836) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 123154362794062) (lf 990895278289043516) (lf 2214731791)) (node (lf 3959840803) (lf 8412697194487219961932) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070428668052) (lf 1022438075651555408) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523817079) (lf 1044916484390240276) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393367) (lf 1026919677798285340) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 8560009903114404757516) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162391) (lf 8117450180428713984022) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 11543363628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 1022413882368851988) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764496) (lf 8191029986742780477454) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227975) (lf 999917874867585112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 9060614149) (lf 7969822198936891752496) (lf 1646725)) (node (lf 103915460059277) (lf 9371783759039157452854) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 1022438072832983078) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 84672327958548) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1026943869403299936) (lf 999913472794427454) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 6936615359831718608908) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032761) (lf 972862191974416406) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 102262098051100) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 139646433362022) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 7674674273965792755724) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 846764701211131936) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 6863008546213539004462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1022418280549646358) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 7674566188674247294990) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293521) (lf 7969822190140798730272) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 8560280130087163756576) (lf 1204357)) (node (lf 7046897705) (lf 1026916379398012974) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 15234973758) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227529) (lf 6936804512115580141582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 95666572148782) (lf 8560226095687728234544) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 918836586081779770) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586579) (lf 1044959920468590648) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7969732111551181389844) (lf 974931) (lf 974931))) (node (node (lf 10182836931263069331460) (lf 139647037456496) (lf 8191345275000580702288) (lf 10182836931263069331460)) (node (lf 34638441930775) (lf 139646433361998) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987383320) (lf 693636815382560780) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523751521) (lf 6789194535126662774806) (lf 8523751521) (lf 8523751521))) (node (node (lf 6375858199) (lf 117655797940252) (lf 6375858199) (lf 6375858199)) (node (lf 12685090993) (lf 1022431474018287628) (lf 12685090993) (lf 12685090993)) (node (lf 53332690051161) (lf 8560226075896518934540) (lf 53332690051161) (lf 53332690051161)) (node (lf 3473717) (lf 101165405028408) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3391851) (lf 999889283538468900) (lf 565253)) (node (lf 3020251147) (lf 9371783757939645825076) (lf 3020251147) (lf 3020251147)) (node (lf 121510062301387) (lf 1022420480244023328) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 7305793436785970806798) (lf 614443) (lf 614443))) (node (node (lf 3154255887) (lf 1144014369970962486) (lf 8117459206319666413624) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 12483231802) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482329) (lf 1022425980218163268) (lf 16443482329) (lf 16443482329)) (node (lf 2056371) (lf 8560117993903508357140) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 981879282806915100) (lf 1677910037) (lf 1677910037)) (node (lf 1107986125593821334) (lf 117655798153302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439131) (lf 990876589812842508) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 7305757412386998288406) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 8053981212) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 936826794463068174) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288929) (lf 693636815516778510) (lf 6510288929) (lf 6510288929)) (node (lf 3506491) (lf 120956614574142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598033) (lf 3219847) (lf 8560118003799113007142) (lf 598033)) (node (lf 26941055082509) (lf 98963563528244) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1022431475628900388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 6936651393026784149524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 9060679758) (lf 8191246184813662093372) (lf 3288473613)) (node (lf 12148170915) (lf 1008918473562914892) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 1022439175700070488) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 8560226080294565445652) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 12080021532) (lf 14563877013) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 15033221216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853197) (lf 8560027917512914272268) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 8560181045397803286550) (lf 3326231) (lf 3326231))) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 1022424877485293588) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976446263456) (lf 792718206342397966) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375437) (lf 1044957169676255326) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384601) (lf 117656804573212) (lf 846773491130138672) (lf 1384601)) (node (lf 103915460010125) (lf 12214452278) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1130506872374657072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 990876590349713428) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 125353386098788) (lf 1044953867785797694) (lf 1204243)) (node (lf 103915996995733) (lf 117654589980750) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 8117206980551277395980) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 51129505521677) (lf 112155421147164) (lf 51129505521677) (lf 51129505521677)) (node (lf 1423171021246464044) (lf 983152) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604059) (lf 8560117989505461846028) (lf 8523604059) (lf 8523604059)) (node (lf 3162407) (lf 972865490777735200) (lf 3162407) (lf 3162407))) (node (node (lf 100617059360931) (lf 9371765740242601426990) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512069) (lf 1022425977131155478) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 8560009904213916385294) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473751) (lf 8117414157129253093408) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 6936768495413189017636) (lf 1335431)) (node (lf 15637749927) (lf 95665565515822) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 138002669191248) (lf 14698504387) (lf 14698504387)) (node (lf 15638233288) (lf 8560117990604973473806) (lf 15638233288) (lf 15638233288))) (node (node (lf 80999653353768227677749252) (lf 11678031918) (lf 8560280138883256778800) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 12482887738) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 1022425979681292348) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 8117315071340380995604) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1106040) (lf 8560289168072744091736) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8265123247394833252438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 7674521151578461880332) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 8117360108436166410262) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613844475918) (lf 1144034160575987740) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12617973936) (lf 1044959917515800588) (lf 12617973936) (lf 12617973936)) (node (lf 6510338137) (lf 8560280119092047478796) (lf 6510338137) (lf 6510338137)) (node (lf 3473719) (lf 1044936278955327544) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3285391) (lf 8117540260117842952228) (lf 1613957)) (node (lf 11745468587) (lf 1008905279020580916) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1022431475360464928) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 8117459183229922230286) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 963882479503720524) (lf 8191327247407931654200) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1008918473160114252) (lf 11879702673) (lf 11879702673)) (node (lf 16443449493) (lf 1022439174357893188) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056518695862450) (lf 8117414150532183326740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 1144008871808172060) (lf 2214797333) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 139652339056726) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675162) (lf 6789122472035066576908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 8191201127926667378710) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 17046683676) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 1022438071222370318) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212065) (lf 6493929531958414721038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 990899680496549956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 936839987327385638) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 98964100481076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 43435743043599) (lf 1044959919126413348) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 8117243013746342936596) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 1008923973335646294) (lf 8191327249606954909756) (lf 5436219409)) (node (lf 12282388627) (lf 1026932873280389196) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1044959923018727518) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 8191345242015231868948) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 1008906378532012060) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 15301656676) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 6789194529629104635916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473695) (lf 8117540252421261557782) (lf 3473695) (lf 3473695))) (node (node (lf 8412526037914533249156) (lf 11543642156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117661100425350) (lf 1022438071625023508) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876195) (lf 891797398144729102) (lf 1876195) (lf 1876195)) (node (lf 3359055) (lf 8560036935707285307424) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1138699) (lf 9060532252) (lf 7969840213335401267248) (lf 1138699)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 1022435874480783408) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 6789122476433113088020) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 15301910628) (lf 7969930296323065118788) (lf 12013707411)) (node (lf 101716973625493) (lf 1144031961552699470) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 6051198665889813790732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 7969714098252183502870) (lf 2056379) (lf 2056379))) (node (node (lf 51131384569877) (lf 112158239719452) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058221) (lf 1022398488668962828) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 8560136003903971360780) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 846766900234387492) (lf 3375405) (lf 3375405))) (node (node (lf 819750800968704134) (lf 9371783754641110941742) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399365) (lf 1022438071759241238) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 8191093037137563779086) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211609) (lf 936836688792502304) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 7969930276531855818784) (lf 155659)) (node (lf 3825541159) (lf 11677581358) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 137999447965728) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 8191102044336818536462) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 1105948) (lf 936845484885524528) (lf 13624254603)) (node (lf 1433647) (lf 12214648886) (lf 1433647) (lf 1433647)) (node (lf 123159329702032) (lf 124806918291512) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584161841) (lf 7969714097152671875092) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013756563) (lf 1106022) (lf 8117504250012521594950) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 123152148201550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 738672806421889046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228128791) (lf 125351037091868) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1022408384273760268) (lf 4228341807) (lf 4228341807)) (node (lf 1144037465621479638) (lf 8191237151226128269324) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3506479) (lf 1044926383350677542) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3408231) (lf 7674674287159932289060) (lf 1335443)) (node (lf 15637815465) (lf 11677925422) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 124809469182046) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108407095464) (lf 8191201123528620867598) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112711552835723) (lf 1144013270459334708) (lf 8117414170323392626744) (lf 112711552835723)) (node (lf 1071953480082833550) (lf 123157785346106) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 1044959920737026108) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8191147083631627206676) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 17046741118) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 123159664394326) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 792718206208180236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7305739397988488773654) (lf 3383707) (lf 3383707))) (node (node (lf 6509830173) (lf 15033171996) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 6789068429939049660430) (lf 6510321753) (lf 6510321753)) (node (lf 3227961) (lf 972880883940524092) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3391859) (lf 8117360117232259432486) (lf 581639)) (node (lf 12550791339) (lf 119858847760436) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 1022408385884373028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 8191327224318187470862) (lf 1958091) (lf 1958091))) (node (node (lf 95667109314694) (lf 13691314252) (lf 891816085010497596) (lf 95667109314694)) (node (lf 3691421747) (lf 963882477289128012) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 1022439174492110918) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443547829) (lf 972858889278570516) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155865) (lf 95665028186140) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 14630649946) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 7969714092754625363980) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 990874387568115734) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 837764096207568940) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1022405086275698708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 7674521152677973508110) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342661) (lf 990906277566316624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 9060335621) (lf 8560262118987189125158) (lf 1187973)) (node (lf 97318390292645) (lf 8264979114614571089974) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 1022425978204897318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 792718206745051156) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 14362402902) (lf 999907975236206654) (lf 10805715085)) (node (lf 33538930286613) (lf 1144026463994773580) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 6051171644292049518604) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131097) (lf 846761402407813142) (lf 8121131097) (lf 8121131097))) (node (node (lf 119859250946186) (lf 1144014369366392860) (lf 119859250946186) (lf 119859250946186)) (node (lf 1126002723126591642) (lf 1144039658134372452) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338127) (lf 8191147079233580695564) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 747685509408800800) (lf 3277089) (lf 3277089))) (node (node (lf 56628540153895) (lf 810743597954924590) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 1022407285433204758) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 1044919785475604494) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539279) (lf 8191147090228696973344) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 8117540257918819696672) (lf 548899)) (node (lf 7046766629) (lf 1008901980888498222) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 124806919045176) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642343) (lf 8117360104038119899150) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 95666571952174) (lf 8560181059691454447664) (lf 11476885643)) (node (lf 34637770711055) (lf 139650191573046) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151171) (lf 1022435875017654328) (lf 5839151171) (lf 5839151171)) (node (lf 958563) (lf 738671706910261268) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 1089648) (lf 8117540284307098763344) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 7517028430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987498008) (lf 8117234002149041668108) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1148555360443678942) (lf 7674593214670058078230) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375858209) (lf 139646433083420) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 124803965501452) (lf 69823216672815) (lf 69823216672815)) (node (lf 139653010940118) (lf 7969930265536739541004) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260721) (lf 990888685380272176) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3539303) (lf 7674692301558441803812) (lf 106501)) (node (lf 3154485291) (lf 8264979113515059462196) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 1022408385615937568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 990869989521604622) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 100064618659894) (lf 990893079265787960) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 12483084346) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787653) (lf 124809334456382) (lf 14832787653) (lf 14832787653)) (node (lf 2023603) (lf 7674674278363839266836) (lf 2023603) (lf 2023603))) (node (node (lf 963870386017198214) (lf 918828887084204060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1107986675685277846) (lf 117655261200470) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765696389844703002698) (lf 891797398010511372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 8560117995003019984918) (lf 3260681) (lf 3260681))) (node (node (lf 15100813465) (lf 7517028380) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 124804099719182) (lf 14161600707) (lf 14161600707)) (node (lf 6510321697) (lf 7969660050658608447502) (lf 6510321697) (lf 6510321697)) (node (lf 3391803) (lf 108861986488382) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3252619) (lf 828753595062485030) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1026919678603984948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 124805576114212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 6051207677487115059220) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 9060532302) (lf 999902477678002236) (lf 3288473615)) (node (lf 3959840787) (lf 981896876469731404) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269451923604) (lf 1022439175163199568) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147495) (lf 8117459186528457113620) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877015) (lf 98962892029980) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 1026943867188707424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305453124927564) (lf 6936714439023520940044) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 88255274414894044227608580) (lf 963864885774172204) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 1022418280415428628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8302034753247350751392) (lf 8559964868217642598414) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260743) (lf 1044953871141371992) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 94567060045852) (lf 8117396151526836600880) (lf 1253521)) (node (lf 103915728511141) (lf 918834386387435574) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1044959919260631078) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 891797398547382292) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 123154362843232) (lf 1044949469739221054) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 981902372551442510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 639588117061419020) (lf 135804250415303) (lf 135804250415303)) (node (lf 8120901689) (lf 990876590483931158) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537319477269) (lf 102262634922012) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 983142) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376087639) (lf 7969822179145682452492) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 87971265495072) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 7896026214343152943150) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1022420479572934678) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 7969714093854136991758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3342673) (lf 8117396142730743578656) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 6936723459416915230756) (lf 1597573)) (node (lf 11342766245) (lf 1026916380069101614) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 124807724351556) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 828740400922951694) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 24740957921293) (lf 95665028186117) (lf 8117540266714912718896) (lf 24740957921293)) (node (lf 97318524510375) (lf 112162668904506) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761491) (lf 124807186726972) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 8117306064141126238228) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 983045) (lf 8560280156475442823248) (lf 10268876947)) (node (lf 31339772698647) (lf 983118) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 5903633720499123699724) (lf 15101272279) (lf 15101272279)) (node (lf 8121098337) (lf 6936768487716607623190) (lf 8121098337) (lf 8121098337))) (node (node (lf 6375858191) (lf 14362001436) (lf 6375858191) (lf 6375858191)) (node (lf 12685090977) (lf 1022435872064864268) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051153) (lf 8117540246923703418892) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522869) (lf 972878684917268536) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3441003) (lf 1044925280483262500) (lf 1155205)) (node (lf 3959808043) (lf 918833285265195060) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 124805307678752) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 7674728318260832927758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301739535) (lf 963872583899070522) (lf 8117504242315940200504) (lf 5301739535)) (node (lf 11216124826914660876304) (lf 1144016568390189114) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832836757) (lf 1022431477776384068) (lf 14832836757) (lf 14832836757)) (node (lf 1859795) (lf 846758097967349780) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 94564845453340) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 14362214486) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 999883789067599884) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7674692293861860409366) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 917532) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 1022431474152505358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510223393) (lf 5903633721598635327502) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 122056126218302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335897) (lf 3416479) (lf 846767993571999782) (lf 335897)) (node (lf 33538393350157) (lf 98964100399156) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1022435873675477028) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 675621312126959636) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 1089614) (lf 8191291220809935880252) (lf 5435957261)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1044959922616074328) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 8117540251321749930004) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 1144013269854748700) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 15033303136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 6936723446222775697420) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 8117504223624242528278) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 109964519030918) (lf 1022425976996937748) (lf 109964519030918) (lf 109964519030918)) (node (lf 1013430876934635680) (lf 828747003361427470) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391821) (lf 8117306070738196004896) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646745) (lf 125351036682247) (lf 7231970450385677025328) (lf 1646745)) (node (lf 130303739076749) (lf 963870383869182006) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 1022424879364341808) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 999883789604470804) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 125353386180708) (lf 1044956066809086014) (lf 1543675923)) (node (lf 99517816152213) (lf 117655261069390) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8190993956846249820172) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 51131384602653) (lf 1008918473160097820) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685107381) (lf 17046683760) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 846753699920838668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 990879889287249952) (lf 3211559) (lf 3211559))) (node (node (lf 6715398561535624495238) (lf 837765195719196718) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 936831192509579286) (lf 14027399367) (lf 14027399367)) (node (lf 8707908163813707907236) (lf 6936714440123032567822) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490135) (lf 8191201133424225517600) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 8117360116132747804708) (lf 1597575)) (node (lf 11879653541) (lf 11677777966) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 124809066528856) (lf 14698504331) (lf 14698504331)) (node (lf 15638233256) (lf 846754799432466446) (lf 15638233256) (lf 15638233256))) (node (node (lf 81000833945388945089052676) (lf 1144009971924451374) (lf 8560289146082511536176) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 963872582355566650) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 1022431477239513148) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 6936768486617095995412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 139646903238776) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 981902374027870294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 8117243009348296425484) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 8191147084731138834454) (lf 3260675) (lf 3260675))) (node (node (lf 1288081174635397134) (lf 1026943867054456860) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12617973920) (lf 1022398488803180558) (lf 12617973920) (lf 12617973920)) (node (lf 53332690018337) (lf 5534689832924518449166) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506487) (lf 103364428283964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3408241) (lf 8560262117887677497380) (lf 1105927)) (node (lf 11611234467) (lf 98962892242996) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1022435873407041568) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 8191246159524894654478) (lf 1941707) (lf 1941707))) (node (node (lf 96216999387275) (lf 1026932874287022156) (lf 8560262128882793775160) (lf 96216999387275)) (node (lf 11879686313) (lf 112157702864972) (lf 11879686313) (lf 11879686313)) (node (lf 16443482309) (lf 1044959921273897028) (lf 16443482309) (lf 16443482309)) (node (lf 8121131109) (lf 8191201126827155750932) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 819750793317302300) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 8412724223781565628506) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 6936696424625011425292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 8560136009401529499670) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 783720900679024684) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1022439170734014478) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179345) (lf 6789077437138304417806) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178821) (lf 972886381498662982) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187975) (lf 3473791) (lf 972868784883220518) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 12080513076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 1022413883576811558) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 8191029990041315360788) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 1026938371845161046) (lf 8560262131081817030716) (lf 9731956877)) (node (lf 12550824099) (lf 112157703061580) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 5460875833932270125068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 8560280123490093989908) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 100062403674140) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126003273486450858) (lf 1144039658134224996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690034767) (lf 6936768482219049484300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490079) (lf 8560262110191096102934) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 1144008871808729132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1022439171136667668) (lf 1646665) (lf 1646665)) (node (lf 1859779) (lf 936833394418515982) (lf 1859779) (lf 1859779)) (node (lf 3408207) (lf 6936768493214165762080) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1006739467) (lf 7516422151) (lf 8117414165925346115632) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 9371954895824997842998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 1022438073504071728) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 6936696429023057936404) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 9060614246) (lf 8191291225207982391364) (lf 14161191059)) (node (lf 134702591025317) (lf 1008926169741606990) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 6493920523659648335884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 8117288050842128351254) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569869) (lf 13690830876) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916332548268) (lf 1022399588180606988) (lf 103916332548268) (lf 103916332548268)) (node (lf 123710025195735) (lf 936825693676224524) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 990882088310505508) (lf 3391789) (lf 3391789))) (node (node (lf 819750800901554310) (lf 112161863598126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 1130524462816133142) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 6936723447322287325198) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 990879885126254624) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p34588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c38191270fc9498e04680c284bf197c0e3825ea4c3013c27e525f8bb2176c5ae525d881611ac231525b892e1332764cd811d9205b47ff525982da34d292bc4990d7943b692a8027020207e419a4edd9dba05c40ba8d109dbb3b740b68d9a9a833504740817b1ffd3b0e6d58ec508b23b0a7fdce3121da11648734deb9ff637ac22c8ffca4ab012c0268334a4a7006400d8162a4a3176c33c86dd03d218028cec13f23390a468da82908f03210c3c0524f83d2413a89ac23722694936246856d0a511f8e42187e2a4973db4924c16d1a55491e0f182a097a72f4c5c7816d186d491637b823707020d3a921c2ed104320844218794a4831e143d9514da29a1a7a91fc20318dd158602e8561014920a641488510fc148f642188208e5b213c396805c88f311e4910d22100b948ee0a6807a8e9b214c3a6484790ae211c34f523988b2136c46452378ffa1d0e42a8742965348d40d64b0d87d614522b0d2310e55157e3b281ac8abb2c342ae855f0ac22bf2586d237161a15ac59452378ada15c45784b1d95fe15dc58e5199856a0cfc3d3878c8e6b466439a479b90a21e6a424c85110921a7a3ffc84f0ffd1cf6429873ca46b1ffc4278764a43b48d490e8b20a46b15b42bb8b02a46720ac3d951ab8db6137c8d585fea463215439a522f82b203b403d522d81de01ea915c3e524531454397c05d0e5e2002913c05d08f64886910872ca44b0fbc0a285b30a2a11ec911c7ff2443213c3f4476f909e1dba90fc0e500f5059e0ad807a82cb059c0108164a43b15c457d521b86a61fcc29744d1866a0cb4080814d0255132626486a509a148661d783a9098d485e17082df082d455e37c91568fe71edc3de8810833b485c23285b10b6e138c0ce87f310a21d6a90bc7e10fc6214442187f30eba138c2da819ca4071b7c90151efa3de1c2290ac8510fe520d6338846d0c6e20d4230521390321f928a9c6f70a96454a908c7bd0f6d483e15c82a0a41b0ae4152520b8f3a20ae421882a8e1b18f431c870ca4130dfc1d047dd90b21f728d6c5db2359481e07180c2a40b192c35b8540a407048418f5201879a17fa8ffc6a705be131c1de802ca2931534330809b229147f60b88e6ca3871bf48e151fb9d9205bc7ff51f985b246a28e5c40100f5449620c84990aaa1502891c6fd22460d9489282df05c2472a8fbc72f00b9448e37e86530496093489151f58eca1e9e42787a6906b20d442b87dea3e7200c3d5c8170f5547c624684e0a3d3145c8f451ef8d5e0d7a41cc8390c6d471e37e86bb05be0b848e3854286c71bf41238362a3db091c32a51eb878a112a8e9d1d30fe547a624b84fea3cf1a9c35d84caa3cb1bf4126815f06c9478e03980770365478605d8e30a3bf040409851dd8dfa0b641af51db8dfa0b641b051d98936127401651d78dfa1c3a1b3c6fd06cd4756090838d03d23c32281c6fd0e1913f628186ad09f9474e428885c8c07176c30147078dc21c1a8e8c21d042e17d2419c5e103f11c9e39388330c6d203e37e83628e4b1c9440751cf8a4201ea8e6c8571011472e20f91c6a39302440ae91c7883a00b220bc41b082e00b2242c485101147160148162a3870b641b351c18bbe178401647d990861f628dfc65b08da102c04d8430a37b06fc16c81fea377091c15251b98bba19948bc51b786f245f28dac7832367214441451b1846e0a428d7c22f055a0a42896d12d0c6d46b61e68602a35720ac42187f4a3531924322835ea34f08dc1658356a34b053c09451a38a4e10c4403c80710b21f5284fc68b0d0a427a3c2c8430f094686379823707120a5438187851086217a8cfc0e101c60e8a8cec33f00ba1ea4397c83d0e5d466e1d483d6861f00ec10b81b703b90c1618286a7061d02ae01b82730155466642a8762a32f127c29e519581fe03f435e519385a60d7a8c8c1290dca04aa8c7c2d1065d463601c82d105ba04728c5c3f70905462635786bb09f5461e27384eb0d79461601c815300f5460e0db81daa3031b2418443ad809e0eb41ea517f809a08f411f81f8a2fb086410b827ca2f730ec1f18c3ca23f447c1ed83f507ee112a8bcc6fd048219528b5c04d22d545de026821b00f545d607d811ca2e7084419d51718a7219528b7c0fb02a604728b6c68b1ad945ae0fd802b07b145a602783fb00f54036343868b2019459e07d82fd023945968b180ad0cce09f28b1c03701551db642a876ca2bf085c8af516187360e5c83a515f809a06dc0fd515d809a08640fe47c990a61f228adc47d00f545661ab819f0f5f1ebc42b8758a2af1a043845155870e02ec0cd515386aa1a7429651518de61b641c88702a29f101403d514d909221443d8514b8de60e2c8a091390e051eb642c87ac8e471bec24c853a890b1c8c42d4481890201cc242514988d6102c2185121a242150a862d0c51aee109486451478dfa09041bc836284c7198413151338bb21b0c32f9132a28b0b4c18645f38bba17ca8a1c6e50d794506379838b06de08cc1a9513f8242066289ec1d7227717741e285faa273216c89bc8570f5d098e04d8262a26b0b241a75133838e17aa898c4010c4944be31b885b225b215c41a512b8df21c32894c6f506a5449e3928860a24b150435d8364a2471504890c4a5094e00b288fc3ad07b9187e371870e8ac7158c20583cd08c1187630e80790c3d) (ReplayFast.packedGroup 6 0x7fc0b186e120ae04045048f30a5c721441af86810d760b8416f91bd02c6020c97192e520ae4b9e5b581e914454b9652f837113b94b8e1408283057e0b040ee81b3078a05640a884cca5c3055c0d98071069549de95a82d30c920904125824d06c21c240b186ad01f60c34184834903b60f1493b84cd25bf101c31252dd80e60f1a96dc4cb09921b141e352d9892e132a96bc3bd098d4b560378488a5a70b4c18452d1829604a2967c7430e514b360eb86650bf54b2e1648354a59308cc1a95165893244942aa815f22c94b1e120835ea58b0b4c35e52c38116031a960c24125694afe12592bd849a476295dc08522c54ae60e8827ca493106492452b78a9614aa95ac3772325474e8e984e08f7b1ef43f452b38832198c1e2928d0b7e112a958c499098d4abe0dd81d8a55b039415247f78aaa12649469277078a101c2918155099d1cce3fb8732a557125c26340bf849202fc15247f38fe649ca8c8c10123214aa61db87c700b94a9e04480c0a54b1b8438552a382024a860a68128a53f08a4310529d84521892404c411091a20244134245854a0a9c12281fa89bf137c94dd21510154a663c8872aa52f054c08e5295848e0d7a3dbc38b0f6e49ca949c089018d49de3319276a523465408e511d8e561e4415a50c38dde1bac86150bda23a42f2947c1d7060d4a3624c8555078a131a945cf970dda3f3a944c6c50be54a1e2ab83c5092e145c36284c6a3d7198c8f552858112481a941c08901854a0615e82bb00f549fe2aa8722a4fb1a04895527b8d021c3a93cc6630d8a49de1e285f2a4db1b848ab525981ca031288ec6ed223949362748522a493154c29d52258aa214ea90dc2270c4148062088526a3ff0b0415f807aa3df040409451b78e561e4415b51af8afe127c29d51ab846e0d5a8d3c2270c491f863f0921509bd468e07180c4a34308bc40f516787520f520cec5670339459617091fe88f3011c23c4561805e15828acc6f7243520d62058834a2a71bd48d151358dee4562890c04924d943b616e90eca23f176c8d54865881a454a268d25509a1216637d912090af00dc8b2485581b64892429c6db2401214637c91ee909f19f48d0484d809e447a2b1c6770ac5212e0b89258908705bc92448418dee44d241ec6f3249920ee33991ae907309048db48318702469a412c15322cd0d4e37b83528bcf17642f3410f8062043a2ffc5db0bfd072e01981ca839b00cc0e641c9806607221dbc035076d0ee601a83b8814300bc05040a3805e028a04ec02f0139027e017809e814b00bc05241238086048a089c031022502f602080bc83db01140f641ef808a07ba0f5c04503d504560188114877700d41dd41cf8066073a0f8c04503e10446018811087a3011c1e843cf808e0f3a1e9c04707a518062ed86008eff215c3bf47d790ae1f5a40ec8571039206642c8824802320f400847c5907a1f123b8c83d0ee11ce641e87388fd720f4418478f907a1e3a3e7c83d0fd51f3641e87ce8f87213c3e14779909e1de23a2c84f0e891ef642787cc8f431ef43d047978f7a1e5a3b0c7bd0ec11d5e3de87568fef20643fb47db90321f6a3afc8190ebd207e4218838902f210c420479390a21e4a40ac851103d1eee3dd88148f8f1eec3e348058f7620123f7c7bb0fdd1f4e3dd87d28f73205c3dc4791902e1e423bdc8170ef51dce40b8772906f205c432471d90aa1c723e0c8550f811c6e429871a8eeb214c3ba469f909a1a7a399c84b0d3d18de41d86368e6320dc31b405d8e660172395c73100b91ca6395805c8e3f1ca402e40118e3e0042390c72100211c7638e80108f6f1edc3de927590c61c0a939c57507160d4434e86f306a618d434b862f0e06216c404c857101214ba1a7c6f7069d0d5e37b835686a31bdc1a843558dee0d52381c6f30e0514ae37a852a8a5f1bd429745278dea149a294c6f50a5114b637a852c8bd317642f445eb8bb217aa931c04924c5469602591a4a40f012490345038d02140a383c6f90e0d46460259190a37b01348de40ab81d202aa8e8c5dd23a1466e027919aa3bf012c8ef51978df6465a8c9c6fd2325460e10b9182a2df00e48b75175807245d20fbc04d03ed07e602681f883f701340fd41ff809a07fa1eec04f07b90f5e02783d687ab013c1ea43db809e0f6a385c6f90e151c2637c87088e1f1be4387461f8df2187a0fec04d03f9076e01d81da8a7f1bec29f453d8df614f22a1c6fb0a8514ee37d853a8a831bec2a040af806e02ba056c037015907062f081c08763177c1d8411d80720472063c049018d04ae025812a825b012c0964131809604c2097c04b025d031602480c48183012406040c38092030a058c037016104a602581288beb17742fa45f98bba17e20ecc03b03b1078601d81e083bb00ec0ee41df8076077a1e3c03d078d0d7e37e835e86c31bf41b043658dfa0d922fbc5dd0bed17ee2ee85faa24b1bec89252058df64812419c04d10652cbe3d5833e8e371c6c0084a09941207a459752718fd211ea23cc3e308f12cbe0908b2e941304845044f9182423d2a7c6d2711f221a147c652718d0e1a2c7e4526f8d1643ba936c0c1011649ae0468654a4d316040b243d98a6605921d7c3d90bbe0ebc35e52678c9a093412586bd09431284251802ca4cb193432580932381449e8229069062e3c5a3f2c6f30cf6)) (q (ReplayFast.packedGroup 6 0x1d0c9db53bb82da02929dcc40509114ede0b681109653016c02b8053165214323e9c7d30ea94ed61d383b685631cac3c882b0a76718949d8c0750a454ebe0788488a75b01bc29153ab888612229d4c0eb090d49fe20c927ea74f1a8435684caa74b18e43238450a65b199c99653a382b2148a598c60716614e8603c8071090d4e7e1f3872ca73b1b8c38544458c7e194c13e4437886e111432a4333841a00cc021813923ed0cae19986af06554e6e114932aa733050407b84db024512ae25584b90d794e5e15482c2a72b041c041835902d14e4e08386bca72303dc088538f837607729c6c2f702390c0e1118027232a0c0c9c5c5ef03b94e262f886268ee7016402a805b03921dcc3a4873b270f043c003809ca69b016402a8009001a4d329c2c0710c410ca619483230d794d3604e934d02214e0e0728482a70313dc1ea537f887e4df604180ac8bdb17b4313537b811e058a05ec07f01794de604080df01854dde35c86ab06614dd610f81dca39700f48e553738d9247642665371819e03347f1536f81b603446f4536d806200d40198e90a6d70fbc6684c6b998631ac2fe8cd6a6d3128427f516787ea459a9b3c1b503914d9613881daa6c72f841758c5ca2871bf416c91428ac701cc0d94183830615449848562a6c3091c8e1535f81ce02c29aec14b025d158e2b18b76a6b7038406253598106058a9a9c08902c5060e0c18b46a2930e4c3eec67d0e05158e0c185630b022d1a3eac2d9065d158e9a985850a662d5c5898b37136e451c4ee8b6b0aaa2b9423591490ac61f743ea5357841e47da9a9c58903064d4a9aac24722ae1abc1b353538b0a2d1a9a8c2d926764cf29a7c361101e1abc3248708a69b1ce43a3534b848e0d9a9a3d1f7268d4d265248b51038e274a9a3c8010a214d16080812aa68743b40fc802302c54d06163831ca67f08bc97d4a95953611ac54a533d8dc61c2299dc64906cd4ce616c86bca66f1b2435e532b880e189a97fc1c70d8617a2894c2c71091060e0c19128a48f18d41ab51a186862906168918084b31a5c38141838e4a218429282590b1a16442dc818315622ddc219cb13071646820c1c525248e0b6499a88110eae20343ec923d0a8a125c2ab92ff16ee26dc99589dd15ca2dd41c9809b0cc2288c21992fd07664b9452f81830d82043426686c516c229045b5533586f24b1a995c72510c22ddc58991a18cf61c0c293c6cd16e9096612c83110a4a149a335c6e322ad09668d08a890dc6455c384866b15620964894c5450a5610445894259901a20443b092110fc61e1437a8911121a288c5b58b13070e08dc2ed841101764cac894881f04b20a4a999c2db03f14cc61c391aaa65f08f4152532b870e4caa996c23d0ca94cae11b84110cfe02ec977915508ce4bec0cf829501b60f8c10282b7026e4a628d0ca8905b21b8c37c854522ae1c24324835f0c8619ac16c86f506f2288c5b58b1313ba176c20880bb0a5620343f191a108ce197c1e68b61166e1b1424b86bca653071c1764a41838e18242f44a3b947611ac520532785a6499c8c95325882219fc233531d86b21af2985c2cb07064c2a923d2471512149c98e8ab0a48f2a24293932516ee0e4436c8b470a8a26dc9848b750aae2b94206852b10161c943cd886122a219ac33e8a23048e4bf452f833921624c9c163831b072a491a993d2fd048e0d8c94a90cf05c24b940b182b901120a92992d27d0e1644ac51186af0c920e341b391e1a5264784589532383d2480a98ec38326394a3e363928ea6431e443f651a98e1644ac35791a8a63f1b1c2f9531d82ca3eda98dc08100594c660b68d36a62f0ddc89586492325149e2938b46a62b0ae41d045278a4e15145448b7716261a7c208931390b6473429553118e4a14aa34fc67b22a1149e34f85451512160c5a38b371626048436f848d0822149c405921509ca4c3e1e68b6aa61b0524094469f8d3e4c245bb530b90221c94908886106ae18bc8a8530996ae1c4c5ba530783ae17d2905c6dd03d24944905831aa60b0b4c1b0530387062aca8d0c67f23414c06126880ea5ff10442068abea27b1b1489e52fd848e4ad297dc0bb0cfe0a4a97cc13123be040c1b052f78596480a92ec0bb0cfe4972399c73309c14bd63298280a5e7048436f91f0a5df104405d867f08c51a7e34f8b46a4bf0b2c1a8469f8a8a156434f8165136e2d5c544925f22ae1b8497792f187062ac2977ca8916ea2cdc09085091dd23ecc976c14f025d497e92f92e7871a0e0c4fb525f96ae069c5118b13082202ec295819b0ec220427ecc0e7089d282652f836d15611a7e5048fd906f20ddc1b486f5151218e433187090d961b845ba8a5f13ba2d8492f8b37058e1b0419c81c7091a0bb43cb869e9fb32a244db8b7516ae3f641c692ed14453f661bb8a89034e297c19c8fd906b63dbc1cb8f949fb32a249738feb1fb24bb68ab92eb8dc216227eccb6b144607a47ec92e9843607f2973c6f915120e5c1cc8c8725c64b9c3408655054a038493152e796d6288c0fe924ea5c701c403a81b2941349dc50486390c82214293bc6a10d4e46a43844a09a37a2a24504838d1445282693b89b725c62d5c0d38a08a5c73e7c8a392e4a37b1a041238850941349dc54489b7141221441af92e30d0246f49738fd894132a24324824104960934123870925ca) (ReplayFast.packedGroup 6 0x7c03d8521277153be17d916ea9db02140438654a9d713b4a6f54e9806206b43b187650e861cb40028110a9cf14548f9d1f3068153962f883c6a837085ca0d54af806252baa71c03102820fbca5754e180fe109405054df829e4d12a6ec0df22c5536e24b8504a9b300dc073807aa9af0edc3e087ca85330a6414e8654a9ab0f7c03987bf276a1084056426584aa028212ec25d0c560992a69c401271148d691a850ca9a316f40d954cf8bde0c3aa66c14f09da04aaa65c04507ce17f439581ef8ef607baa64c0330276010c1f99356a98f13d4082812aa34b04048d254c5841a0c5419d54c3845208842fa40018f9a47dc00083cea29f03c48a754c1806a0fac8fb4843908633e2a5fcc1302e62e02a5ec27d050603a405654bb89b6300aa5cc81d104d45f68be832f03f54eee06993ba8b3f335c2cf8cdca88b02248e0499fa88a267aa5acc1f0b66306aa19d4a1286552a632694b4a6ef012c0269376990b52a46258c8505d62f3aa5bc0cd176d52d614194ab050152ce3448c3c94a31adc35183b3099928fe2fe8a3e949f181c5704a4d8bba2934528860f149d5296a518cbf07d2334291fd4a5247e3172a58c2eb26cd52be8fb87470221525606f94949663193435c85dd0bc21a8c140827d286a2cc2a56d1f70de21ea41a054ab8bba17849ba4b3581ba033c5db4b3186120772595c315062e318a52ec5dd166a2cc45954a5794ba295aa54d4a917a20b945e454a985ce0ba462647bd874e1ef2a53c443015952961078209188d528e1f883ed196d4e1e609816f1789269606980db172926864d089a492f71d0c9c3497992f618244bc5493a9262e340b68bd0a92705bca4954a18032017c056549f935630aa587cb0f17bd527613e949b85fa50eaa4cccd10b66335aa4bc04500822eaaa4ac0810181524e0b98b7c85631a241584c5f98be320c1028c6e98bf084c1048c5ea8c30fe4a305491a91e30fc621859b1879523ea478ccb0b3e333aa47c5b30b423352a46cbdb0b662f62587cbe117b22f345e5868917ae115c2fe8b0ea917207c3d98354a9131a2463f49ab8bba26aaa29c137027a2feca418bda8f7b135c3de49aba8a626ac4d4c60f0c2626a252ec60714b9521e06591f6a90b200428a5483829203e408e447988ae11e2a1dc5dd0bc250ea4d0c5dd134218244cf4b4fa9022d3c3098b52a90318243078b50a8ff0084056547d981e30241748bc4a8f7179461c54798f8a1d42a3bc0d9236d51d6023804317e951ce056947180420472a37c6ab0d6e177c1eb8500a8db51b437586ed191d51b664a86ef19ad26ae2ee89af0c1226aaa31d4630b6616b46695463999a16a4665545da8ba518aa35c6350a5951a62ee85e104460772a33cc390b6e32daa32c5b719a1518e61e85b1187d51862ef945f89d20f52158c28b056151762da85b71995516e21d945987fa0f1aa1ac0392869515e35586b9065d515662e8be105d23252a29c5dd136b26b44da8607136151461fe80eb087e1222a27c85b226e0d42a26c5dd00ca018c310544b99b631140b8943718562f840309174a89351245cc816d17b951260b8817516f9511ea238c41173205b45ee94111845511ea238b8302e22e04a088b7ca88f05d40bd8c0528222f1aa22c9a10c0e268aa21c1fb05414eae07593aaa5334a64157544199a21a2c641543d82b601ec112943ca87f0c3c150543d844209faa1dc22103b92c7609e82092779157637f855d163950e66198c2d05d22f1a600ccc719aa136c60054379856336c0b8817517c22e74a1ac0fb2867020c8e0543180ee01d4310542f902248441a8542d880a50ae0788486a60f1b1c983542187f65082a14c72f0a191ef61f7859b08ae0f3c3de8474a84f18e432082a4a84b1f3440054238cca17caa10c21d0c45507e3e28800a83b086c0fd541b836e0762a0cc0e922c5505e14790449aaf355c18c8d18a82b0b7c125835ea82717ec11185f2802f44942aa8016a2cb199c1415017a05a405c18c8f04802f005c16986bb0d4e45941de84cf282305548ba4fd981de3f62780c0e708a137ce6f98f0103224002a07c0e1254d471e35d91c690b3194c125824d10b15036246852ea817106429d5409899a111c2655337892e4cda429c5db10a5501e0a5812aa80b1a1423053398dc64ce2a01c14d025d471e2a1841f238d500624f84fa8abf1cb42af53ff8cca0a0299cc6fd267144ee362913aa32f15fc8cb53fd83f20cb29fdc57f24914fe606a82af013a4fde918878a8f5b206c3d68354a7eb160438753f3844607829f8c401078d4fbe3f18460a7db1be4371884585a21af23edc7db10894fae119834ea79f06dc0fb52bd8d764f3c95e8364a27b199c89e513f872244fa9f4c6af060d4f9e2bf84faa7cb04843af8198a7c717c426653e183ae199413e483f903a20fa9efc28505020744121802ca60f199498353278dfa4c9a18fd25103d220bc3d0831ea7bb03bc2e581b2a7b70a3c0f553d985d207229ebc10502061af29eac027004603840a580c103ea04a29e9c16125fa03029e8c0f70225115631c8647089d113622a863f0899112622484390ca94f3e16f824b06c94f36087833b0f561d229e5c5fd03d94f260a6821b064a0d2a9e3c3190bfa07ba9e2c77503d64f0e14380c0a78300bc06b871ea77f13bc1ea53bd81a600bc02180f70e52))) (q (q (ReplayFast.packedGroup 6 0x2e04b80f51d3e45fc0e28029295e0f7c00583e528f110ee0c98e0880173a7c3e3901d012e357c005917f01ea0714a5783df02221d0c3b1907d087641dca8b84b320f641fcaa58fdf0b5e06b221dc3df005231cc63a83e107d241e483d93bf2a964f5c7ef945f1e2d002e8bf80f5038a52bc1ef81110e921eac3a38739003600540148c7318ea027c005807f1f1238240808109020e3c5c35e843b20fa4efc83c83e320f6039403d815b20d20ba4a62d4c520e910ee07a81c5295e0f7c0888031005210eca3cc3d720f145fe02195291e2d128620393e2812f3a7ca918f17012e1282277c0c901b64df4221907a812f3a7ca6a95231e2e04d43e38031038a31cc63a8f890212041c8bf8d5f02f641fc04b94f7019203bc83d947920fa171c29184b52a2e12cc35e907709de0fa49549078a8f303bc83d80c9026a010c01881c500520fbc2d8942909a6508626d83d520f1025e74f87c729aa548c78b917f1abe05ec83f81350086407401881c501ea01bc0ac815720fa41a417481130e8e1dc404b81c9039e4d9c00785e3208a10eca10907888770f94a3c4097838a025c8fb94c107de41dc83d828588761724244427b84f61904142517f826a40740e280f50042006ca6c80e722c6055c42b825120d20ba408987470ee24d9c8bf9044a9ab5494203907d080241dc1fd9079074e101483d83df00e6008426d94d50f92547422c952c8f8f1f1ca92553f89e654faa94c0270052011ca949079024e5502a83d5071abd54a60229528aa9b4204aa581891fbd552e0ac80ef29ed55260ac8fdf28bf0fec014818928be42023e3c7c72a9241e2250c4a11fbd55261fd802907ad550e1fd8622a6e7008400d8015004e4dca3e3ce9f026a010c01881c501ea008400d8015004e00a4aa187c720fa4e2483b84010be253948ec81dd05c61b2408984cb28121d1c21d8d5f23ee551606b907aa713136c09a8043006207140108027074e51e49e882e303ba178c1dc87bf0f821f249c48728a8f3136c02181c500421d043a387c923ee4e261e780c9016e54b23e3d54328f23a7c203938920ee55143e3932aaa8b006c00a80c900f6056c834831520e91f1e2f183a7026a010c01881c500ba1f1c1dc554387ca0f8483e938920ed51e674f8135008600c40e2947920fa101c9c49077074e551402e87c72a86178c1dc55458042006c00a80c900f605647ef80cd2a59550e74f9479265641f23e9c1230fa60f429c4c407271151e609a80f5004e4e643a7874328f241dc2f881dd05c6044aa3cd3990e9e1d0c09a947927a2178c17181dca9ab04d402181c500421014200907b20ee4f04a6a8d5e838b548c78b81c500e6008483a81912a59542607d8f88a8f30e9c9cc947907714f8e0ac94d88f9b0b5c8c041c5838a41a410a908304021892179c02703f1071610081c5004e0bcc84182092a510bce00d8015004e00848ec81c5040200a46398c752a123a7c3e6907907f607ec8228203203a550c36482f3277e4f8c3115543a46a07749c593e2aa130464a8447cd838a548c78b82012a860b8c91a907d09b608040e295231e2e016c02b8053246a41f41a581570f9a3f7aaa1c10d038a0804010954320ee55141a5806f02ae030c7ef9547aa4e3822aa2c40105ae1b249c4830caa8703d402b81130e8e1f14a918f1700b608041d39543077241f42f1932aaa870e9c02d80572a864f442f187470f8a0ee2aa1c4db00b6015c9e887410e8e1d2c3e487c5100a550c286553d835a25ec3b1550982a60d2aa0fd41f0a1948d60ad834a8f9b16d491a84c48eab07dc82244c5835a12860b695091abd071663a8c732a7a40741019045064e0b740108027002a006c014820f21060714aa084a10d7a1b14a1041c5aa7a40741019045064e083c84182dd0402008400d8015004e31cc63a81c5080e54fc25086bd0d8a188a0e2d0792a7a40741019045064e083c84182dd0622548c78b805b00ae03d4010801b002a009c6398c7520fa136c091874f0ea21d543a187c10f9a20148ec850d0d7a1404362954320ee131474f8113038a2cb2aa1c05b04020e9c1e783b708d6188c202907aaa7b0c44a918f1700ae03d4014953d064e1b948228209210654fc83e954120f2136c091874f0e861f04aa182e305fa044c74f554380b6080401381dd0bc617c483b83a7077155061fd83d4aa7f056c20394ffa9fe148aa9ec2dd0402009c6398c75093a0bcc35e86c503b954ee3758510aa730764a1181dcaa6f1a1423d5535888e02b2a99c0e7015954c6269812ea99f1b24a67552f81ce458aa96c0c31c1154ae2108425015a357aa94c1fb2089549e0c295259e2e548e0808f88aa4319ac340941d0541547e213809eaa3b0f8c1e7551b845201eaa8cc4990a81545e213842520fe12cc83b5515a7ae04aaa89c15b22ed54461fc83d4aa1f061c83a550d8e86542e3b181acaa130614a83d3791c11541612091dcaa07020406f80acaa0310fc05654ff87420e7428f85170a4253fc78b81b1025604bc1a294f68a7b126429e54ff8b8242040ca9160a9fb100c2e58522a9f7020c42b54f9808e4e7aa7bc015003601ea17fc013003201ea179c2ff05e61af24bdd23112f50eae1d583c6a553011c1d392a8a9eb016c12a934d03961dbc3b887370e8e02740038110a9e70bcc0ee54f1844600f4075843f29ca) (ReplayFast.packedGroup 6 0x1d943d3929d0386043402c805b1e460c14174895712a21c441a0486f9a32070ca6a8f3507c63cdc1f28f390b963be42c983e71e7e016402a8f1704f609540d6886f0ec60e94918815b045202748e5807f01ca37029bfd4d51e6a0f9c79f83e31e6e0f9479c84bb0966395479d94d31e0a51440388229043a089c7918f0b1e2e0ba40da94e326fe3462a71c17b29c55146a6a8f3507ca3ce425d8e5509663ceca698f052a3a178c1e294d51e6a0f8c79b805900aa0f7ca2893af1a323c5c0bd94f4aa4700f4075843f00f6007c1e3551d87be535479a83e70c4e3cfaa69d4d51e6a0f9c79f822329a5453e113914eaa2f02440478654aa1f06349418dc0aa13531479e550781e2089c161550181d65402a7fc2d50059538e12a8772a9ab0f7c8cd54c581de039477c94c1831a3702a53c0f1090551e60b681751caa3cec25b8f3907d61304799522d829648b2a0fd41f076d4b1637e92c4a8bf18d431787e31056118434285fea75b0a640719120885b102c2164b238bbe1adc35584fb160b0fdc1eb4afd960a2bf42b98b22960b15e42b78b04854f01cc9d6429f854e192414f42938ce60a4aa10c23d0572509c14053d18d02091c152839910a14f1e72384db1c7d4f063888b56a27f44fc3b0886322a1407680e844aa77f0b6499a5393894e14ea9c8c2d9252948de91b819aa71303849415347893e161429d52378ebe21828bfc343231d44ee0128029094a05842a0511186da0d42885c0e720fb020c8b15079814e41de1218092a0d3391c888845922154076333916308993f7e09a93909abf47dc4008512838b09440ef400baa4a0714269800b00f201d46af94ff20f93a7e08493929abf0714269800b00f200a4a104c75884e05ec39fc07f0e7d1d560658d5e8ea718743a5c663227507160e2839c88770a3c21d473f8196027a0e2d50f1fbe4584005821b208a088480e81b50452420c03c81c500520c6439f87530ef64f1ca3c473f81ea048c09a95091d3d13be0da81ea898b0e9c1f083b687770fe403d400baa12548c00542858dd6145200ac5c30365002e0059083002a41f41f9874b1d3e071407a80291e2e010c14294af0776134c26d907907aa0fdc63a907a87770fcc3758111246e1442142cf170086002c841801520fa0fcc3a58e9f0062071407a8027077641e426d84c51fbe13bc83b82850192039c07080ef29f21c7c6af8e0920f61cfc3e4874d08b202f41e98123050e17f4188875489df005483e84db0016420c1f9874b1d3e0e9c9c4901d0bca0ee43e087fd2a750a1674f802109de41ec1fe95011abe05ec142907e89df002c841801520fa1d2c74f802109de01dc8348d5f2a6a45fc83f50698016420c00a907d02ae41a4378804307e61d2c74f8031038a035c9a344ef87e607149df44c5a10641f41f984ee87773c5c01084c500e60fdc1fa907b20ee54ac63a801520fa3a7c021800b21060fcc3a58031038a009c8fb87290e8e1f049e883bb05c6178c2f281dd20394efe021803127824efc7ef53c181b6517a9dfc043006231d4893d4290b2606ca63ac0d7277d131678b80430016420c00a907d07e61d2c74f912709a613bc7ef93c1098913be01881c5004205b40b88c751f12357c83f907b09de517e2d99428a783449c2698f1722fe41fc7c48f17020e0f6494a90750322503c704517f8016420c00a907d07e61d2c74f80f50036009c0bd8d5f29b2055c83486f10a221fec3a68123062207ec8bf512780520f52262d081032a41d204bc6f10a21005600a8fdf012e41e41fc802907aa13c42748f170312420204bc0151fbe025c262907a98eb05b40b88d5f20fe158e07594a6898b0084a938e0901ca030a21dc5fd03e1025ea928e9f0e9600547ef800b2106036c01881c529f21d9400a8fdf01b61d2c74f85b7098900563a5800b21063a7c01881c5003600540138159012e41ec1f895231e2e010c63a9079087642042e0856329b201ec6af80c901c24f043958e090e7a1eac22c80bd050e06448b090690dda0cfc18881f7224d158e0ac8562887731d483c95231e2e010c0059083012e41ec1f881590e963a7c01881c509ba115c21d83ff20ee0e9c1e787c90e3e4f049dfc0d12a0d10ee00d801500f6038421d4c75aa463c5c0ac801b002a0fe403d80e11c121f1c0c990808f8f0fe40ac84e90b82148a3e2c5c703651d2e74f81352a49025e201954a80173a7c00d800b012e04f40a08fdf094241f204bc00b012e1f1c80e8e9f003600543a5907d080e12847ef87c500f6037caa347c581ea053c0ad8f1720d20ba408787490f5653123a5c00b012e3a7c07a81110e8e1f1463a84210e9641dc1f593b5077641e42f19542a2ff052c0ab912698eb3a7c04b917f001651fc0e280f5019203aca71907a8e9703d4088874b100a45fc0e2801b088e10fc83f907b29c60fbc2d280c901b614348e58fdf09a6052c78b84db22ce41e22f6c2e90681002e74f809722fe357c0058c7520fa0504a2f80f502221d1c0e293bf0bd9517e0e280f507be1014aa294ae8bdb53042f6907698eb45fc0e280f50036005420384b920ee548c78b813518ea01eca7f80c9295e0f841f4907920f613a4aa64c75826a07140ac95491fbe41e41f093bc80173a7c6398c75001604d40a0813f1e2e41f4834953f27ad002e6af800b277f035c83d84050c49)) (q (ReplayFast.packedGroup 6 0xd6c32a4e47817615e47234fff9c5e3d1c0c28ffeab4f05e469151c9aa9607d48e455a58bb619dc208881e8947049c251810aa4cf1b9493355a3a9da02baad0c64b0d79357e1f98d5ea25344a41aa441d848e0d9c40782df05c25534323841f083a552c026802cab3f04ac197559d87d6357aacdc67f103d566603c81f8907707a441d5597836e07e2300c66d0c1e1b3c30054018dc250023bdc06f28fd1c863bd8720885b11b421655958bb619dc40f5593893e1af2ac8c2dd0059563e10d829eab1b1ec4296958b8c622122aa8c23d2aa2457c13e54e985aa53a2ac4c6f71016204442492110c660d5a245c48b2491561e4048852a9d308fca745585807600dc13d55838d02187aac0c02500520582abfc3ff0b9d44a634d881e9feb1b4c8944261813619841304d799d7a35e40b68ff4aafb05e40bd8ff4aaf737c477f8193202555e67268e8b0326368aabbcd4b19ca064c68b557584820b4c1bd8364aae726ec30789b2aae31044297556f831a36f2ab6cb752ad72d843048b6aaad3184c5b74f55879a3d52ab3c16f02e6344aab2d4ed0159558e9fd8162aac352f40418282aabf03a4058555d8c72191c22551c59f1e399c0b88f689d9300948e24d4180ba1fbc23a4d059d9235040b881751a09556e10d81f8aab303ac83e5557a5060a7aaaac14f02552d7e3078b5eaaa702440418450aaa30a04a81829eaa9f0a04a81932eaa9b1aec1ac8540aa970a8490382a8aa930094061554785be53d41b355458c4a17d2a09d4130c4a17caa9dd52b00f21004a9d51d1a3a207e2aa1c1f9065554fe03980710c4a54ee0ec85f48c0719dc1e688090c0554b62fa91310bf5471e42c91c706cd54ae2fd941303b121964158602894b0b649b0849f02be129426881f5005918de2068637103e48444068864aa53020c05755278f0a1e729f4c6a127d14ae611f92b8aa4b05340955523848e464aa8ed293018e022c1b2550f81f204aaa84c41f005953fe252841d0a7553a60e881c0a2b711fc8ad429183d20a44a74548b8dee522aa7ed1f9267948de33e857d017648dc38153fb893e4fea9bac66722ca4dd414054f58046009c0b154f38d421c226a7c09b06e2353aa74c60724a144461649110a7d70b241b593eaa6874d0c0fe459b8dd6166aa73c13d29d1532e0a394e692af089c4ab541f87d6507a954c3e12551531610494ca966318ec5984001808e00029e6c13f279920262b98808a4cf1bf493343af809e0eba41ac6591069454e2069152a77b051ca62537f87e64dfa21dc209087544fe2bd913ea76704dc9de52df84524b7a959c40727650c7e36e831ea187155c95947f78d8a1fda3dbc5750f6d42f686190bca9ab0b2ca6a4f3387e63cca9f9c13f27e553c61fe9522a45b012c916426581aa0992a70c0d129c144ee20e913aa963080ca585453828a514aa19c03728654ede09e93b6a7bb05449ee53cb84124f2a9ecc20d27b1060e2ad8182a61715d4985531586f24c5292ec56724b9539620291a6a717088c9c554e382b253f283cc41b20f14dce08c9372a9bb0884a79536784064d9aa54c63b2951214e33b8852a7030fdc9c040bd819602f29b2c21f26c94dc60689370a6df03749b7469f8afa1a7a946c6c5251920c637b8830904b00e441253cf81025372966c217279d1b1e36392cca3370fd48cd51838076460aa6ac233070a0d3aa69c2d729fd4bbe2b992eea43715c4295485184820de44284b0d890a1c0a0b3c22502cd143e10f81d88a17101490d40598a16016428747eb81d602c230dc6c50bf1166e1f586850b62186c58687eb10010f3e26b859b079e5096a12850c879f135c22b83cea98b1bc419f54c1808604ec396531f83b24c7c0ed5479a24a155c2c6545181ca4a0a9bfc215269b051c3964f33828e1bc428a477381d241f2274c0e3254d016e3b9805b1e660fa479b83eb1e7213a42e58ef90b7e3cf407294c08ee7016c79983e91e6e0fac79c84e90b963be42df8f3d2a1e3b9a274c05b1e660fa479b83df090e016c79983e11e6a0fac79c83df0ee639540aa852309d23cf41f494c51e6d1dce02d8f3307c23cd41f58f3907da3cfc1f48f3707be1dcc01d822326fe148c8b484e92a111dce3b98f0492af4ebc3a586268ee7016c79983ed1e7e0f7c3b991a71e2d1dcea288d1912ae016c79983eb1e720fb479f805900aa0954a7a934d0ee6178c174939b1e45514602d8f3307d23cdc1ef93a8a7e70ba408a537f80b63ccc1f48f3707d63ce41f68f3f02b60564a1683a492af0f7c02d8f3307d23cdc243805b1e660fa479b80ef01d63be4a3c8d188e6b1cd40d6486f81d6110c9be45f182b206ca02dcee729aa3cd41f28f3900b612ec72a405ba9aa3cd41f18f3707ca3ce49bf85cb1df2171479d859307ce3cfc02c805507be05c402d8f0529e23464a8585f100b21d0c437825127e60b8c08a486fa462088c2f8805900aa0f7c4bd80a505c610840ee802b29c9016e02d937e839718e4324827c80b7535479a83e31e6e016c21f80eb07be120a02dd4d51e6a0f8c79b83e51e72171479d85cb1df205c42c9805900aa346443782512a160f9c79f83e51e72016402a805b24621db44bd809d05d2002479181cb0bc64e6a437d4d51e6a0f8c79b83e71e7e0f9479c85c51e76172c77c817110de16fc2c9805900aa0f7ca83927d035a) (q (ReplayFast.packedGroup 6 0x56842a1544f8daa1c0a36ec6dd289d59162b9852aaa8b1764aa256438bba188ab0dc3432c35590607781b2877f0efc36281d92a56186c31f862507f60ec2907c23d241d58fe36492cd03ee086c183563d8446076a125c2df04960d9aa76d4ed015558ee16c86c906860ddc183563981da0b0a8d6c6772359486e208921aa41f1a04907524f871a493ab1bc0830059564e37d9592ac6b0e2c2be8702a80b19dc1e685db0e6244b48d987df280a214ab19c6c9007600e41854efd8d92187c32193ec9bdf37bc0c88efcac632c4c3008b10ac5f184cab5562d8d9e1b4c543481f8dee207ab15c60910a5207e2b98411103e1ecc4069331a66258a634e852ea2ab10448aa8759239a44dc297869d23554946928880cac4f10642a9844aac4b194c22551b18f0a46c2722cdf10b823912b11caaf04722a1ab10ca8904722ac2b0fd151229227ca9f3c6a50d424f9a8fac143035a47d419d561d83c6134283fc6670895416683f8e25051641624fcc9f1070a27e2acdc0e926f9207e11b959a84b31bcc33d840b103e1ecc42f8259069d586e1be839c8feb1fd427256198c0e214a399c6f70596048436f8732ac2f0ddc1b056158e222d82586c56d161a20f2b09c39114d15846307860716c9546e202951aa2a7152c330809b22a5489624c9224ac1f101494f4297843206f414b81f6ac1b1f8c23345358d7a3a7c29a8168ac170ffc01e804901c6059ab04c2730ee558162a8853d0b9e58060a891749a7b34f40bd8e7ca30f49fc2ee87f7230e4a32afcc02100de0472921c37124850f3e1f283ceabef070c30d55ef891a15ac90055e9821a133aaf0d5ef0501179e1f585e6abb303dca5755c1881a207aac8c65f2b8155f635c9590aa8f05b4abe54dd8496551a9dec2152779005e00f80168fef1fdc38dc6c50e3553561be95d8a97b1b5cafb52ff8cbe4bfa0ddc1bb29b951ae15c9608a487197c97f81c724852d8e3048b62a027282c50f83cd140d3b7676e90131d1605ec6a5544f859657848615423a7ea1ab429d48318c8e14ea3d7c1a70ace20c43d791548c67202c4088849242218cc1aa52498b0249229f0c07727c14fde1c18356a7c301bc24151898df21b8435e85052312053c923d3d7025149161a49184a39f0e0ca3550c3859649121d4c3a9078d1efe89b91cd0f7d28de362942292a34fdc15749118d8a133c26583c3239d08ee36484c709960f0411d490d8996133c28f83c68f7f491c297471ba18649fa30bc64708a517ae37b82330cb6207a218c473146d0ede1ff84ce84731c4c37f823916b508ee08d807a84731c44b0083850da60b2c1a689b7121a24442188b4712a22b94a27925f29aa0d5c4188a0913ba08b4315862f0c6a08ec11c8a230572199c9f0827d16c2070c35f857526161c0c297885f092a124c91e871b0bd217ac3df8617076d513e38886d32422218c5b586750aea1c0a4a8c40d0a962542218c711136e58041c286d305960d341888551289e2c4c504836f0cf62774afc885f10ba216c430923d0fb21e6c90a91370ebe10c49fd8b371062288c89f812105720684af4831c88631c444db82cb0da60e14a27836f13ba2c4c33d834d14121544b008ae5081652f42ad857f166e44fc090835702ee05cc18e862b0862067c377845909c552f63648499121e244c29d853d0c7e194c20f94bd06ae070c0e881d70c5654245b080fb0d7e17ac1d984ceabf31c0cafc855b2c09270e35f865d0bd125462ba930b0a5524e64a889c306da24e24a8c36b06de2542b04c23d04f9581e8cd85008c5b484443187b50e4a12342b687030c5a14bab02c517092e1b242e884cb098e06bc08c81292c07466c27e560186d21b4c165944f8e22513c58955ff8c1e214aafec711168d57ee33d85710e0557e63888b37162657de33d85770e0557ae33e95eaabeb57b41d255f38e22297aaf8c36d13d157bea8182a2abdb01c4037834aabd719ec503525190564942af4c33707493a0674081771d6d4cfe156933ea7ff09049ff55e7829204b2ac6c0bb0afa38c2992c0bb26494d0619c934094932924ad5546b85961bd4ac4958d28d54836340920ca78301bc1614b5ba7822d6aaf2c1570365578e05d8e1eabb30ae4aec54d586de5352aa8c2b92aa157860f487b10f360c6a432c02702c11fd643287f4abbf183caeec83124664942aedc29f043a0912aecc23d27c150062c29400a8d751ac1ab529b824215bc8f8929b0a51575e0f48600a29b18d4318914d06ad5756323912aab130e0c1659588aba7183c2ff55d1aa2e05a2894c36f0466196c89455ad8dca56b2a99c0832a65513e33d838b0afa513c38155cf893e450aae6d51702c1572e8c1832aab930b441a1832cab171bdc99895890f62562c297559b8822566aae3c6e32b8b162438555c38c920a02a84d4ff2a1214eaae0c60925fd4ad6371837722fe4ad48ed810126f5567e03a83452b3d551632b881eaa770764a9d9544ab7f038406155bd81da56e610c82c2ab231a8c2ee9183060d28f656b8b0b08da2d5a51cca3d14710b6e16d95909493191cadc4a3d949211b451e55bb8dc21af2adcc49f0b0a150aadbd3470c8e56aaadac03b00720c32a87c1492a1d3f867f08f19030a382aad9c21703f1028603f80cb014156c63528504a3db1be434091ecab5f1b84ad6c5850e1556ae2c28706ab53) (ReplayFast.packedGroup 6 0x2cc432185dd13b20c5448f88a5114e27ac52d96ad18065a9ca2282a4923f5aacb4e8313062a0e3432686b906ce1784b5485dd06be0de40ef8b310672247c4918a2913c6071c5f38c47261a5114b5396a293b31784b5485dd03be227c6258c9514b6071c4ec56b38092013415456b18c8619348af94ab05415aa6b2c889f2d3a178459896a903fe5aac5af96acad53227c59886430c9a1ae435196b10542457c1858b310c865a7432682a12cea5aac44f8b5f192a0c54b5456b1913e2cc4321864d0d721a8cb5382b905525a3c024830b16be5964b528c2aa8ab3254a2a83152906300ab57c31917d95ab664a831318dd5aae5988a8ead3b17745af969cad534c3460156a78bc208640fd48a5ac662292967c115008e0f9c96756a5807217842ef808901f600b2b51c89f1662190c32682a322be59d45af9454ad3b1874659567782da2e12b3ac5e12ce708740fd55e194ca56d64de836d1571318e5f48c030bfa2fd25f8cc8718c60c5c5f8493da86a017c83e489f966257840ad9677044a0d2cb3a965916be329caf0967707363114b3986b90c9a0d7c1128b31121231bc351815b2b6a227cb49893c913f2cc415c82c116b6227c28f807aacef59d4b2c8b5f194e5784641967706922d6cb4e8b770c76193413e949b05020d240ad86b70bba1a8ca2085c529e2133ab4ec5dd0bc2076c62e825313c959deb2c8b5f2cea18ec32685dd2876317413e9676aceb2cc4484969d072a59645af967518dd578659889092cb22d7c63795e1072a5a74b3acc8319660a2451555e1acb22d7c598890918de2d6caf08b73151e07a451555e1acb2329c59889092d465a4cb3a855713ca190c326863b05725782b3ad6590d6e1a8c265949b2cea2792b4ec6430c9a5a72b51c6430c9a1ae494a969d872a0a825b6d69f19812d8eb4e8c3a96bf2d7c2ee8b7516c62db29b5d36b07e60fc4665536ba6d6335ab50c3e707ca335aa2dc5dd0bbe516ab4fccd10bfa31a2b4ecc2f0bfa3112b4dc3ed07e632e2484c5e1283922d665a85e518a5227e45a890903d2227ab4cd363188951fe94b855728fd5a5e2ee960ead2b2794b49cab906de26f2b48c40713b7089cb2149d98bba276c4ec568f8bba1784b345677acee2992b44c5dd04525a22b46d409078d5a2e5c68c9b084a327ab44c4010c455a1e5c18c3104aa30b2b42c1db05f20a02b41cbe31746061460256819812303412a8b80acff31fc62c8255173159f61068211189159162089644acf710fc1e35679998a16b466056718bbe13c41ea557d988e179463249db93c618244ed547b8aae0f1a9b1d47b18592cc65bb8b5f26c6596459882e30d561ae42ee832f065a0c3ca419454966359645988b770c8619342ee8a6506fa2794abe8c83055a28ac15082a523064f3c62e8255173955f64de892726c64ddc35c86a3073259ac622830b16f250dc25b946c96634d8c35586b90bc21a8c53283072afa075459882b927f92cc69b19377166230aaabed3630d721aacabe832ca6c70d0c5328b7716be177430e834328760d1c1a286ab0d6e193435c863b0d464d8c1cb8395188a4954a20967904fe26f44938b5b29e250dc2e29671099959e6a1d8c5d0bba59da9b1c5dd0c3a2ddc5af83432876317465393632cea59de5b481c713c959d6326863b050624aca1a8c2aace705bc0bb8be1096e336ab38d4ef185559be06f807aa913522466d5385843a20ca5b8c5dd16cf01cc9c24b5f96be184c3038b7096bf17745af8b66acdb1aac35c829b065959ae2ee85e104de59a610f81daa9673114a598c30accf31642f28cbaaccb1adc351966387fe132ab30c007276d597ea368b74a88b0404a22565d84320e8ab2dc0e1054959662ee861cacaf100c243521f8bba487ab02c4052c85298e53185b70b6a443aab5d56b16ea58445b7556b8e2e55aa531d00f0b62402252dca6314a6182452d53278d9256d499356038c4a4b7c20285d4a817580c5adcb7928162d6ab01d5092b9f2d6438a8b74aa131c4c5ad540b8e2e2dda90fc4970d8a450a8c5c403243d2c560b281610932008ca844a9b893e502a4e5c6e1093e4f9a2b4c9cb153615a458a857b166d2c5658a856996ee462c2b48b56a317127c2ad8551244a145c32583ab0d92573c8c553e78096013c28248d191a623440164b15962a2ce28c5c4cb098e4c34b0143ab8932495c2a892250a2e462c26584c90d8a0eaa58ac5791629495e2a8853c9537272c559857d1535462e28b93fb290645d4b0284fd00de462a1d5c517232e4fec24f83ab00ee0fd48ba93e709952a7e8e086fb0d92495a4e5ca9f2b5e156c4e585670af2281459255d58c8e4892502d5d52449272e4e5856515ed272e584855b11a6234457b898b238e49f49ce870b2352281454491df0d5a0de41c68121249254a44e58d1b01362afa54fd6572b5e2a7ab2bc5791535105620a852ea46f0e4c91b530d81f24c321ddc04f077559561c8839313e1585e1699616aca7531c2a05527a406549c14a51998422466289ac12105960e0c89a52c986de4b22b28c14d2689593e1bb91a123b6477407d937aa56f103495b564d8f7e1e6497b564b8b061c2a97bc38325ed5926af683a2a603030495393008c5b15b4246862d0f7e0d5c42d862f8c5e1c0aab8c48d2ae1591e1fb83d4ab431b5c2bd8702a35b1b6c8d645438df6))))) (q (q (q (ReplayFast.packedGroup 6 0xc40f88cb70612003c644813f23ee01146328005001e32242ee860b061e314417488708c17043435c86a305c60c2c9e6831122bd0c261ef83ef07c65aa465c41f1982e003c64481f105c60ba46289469166107c6007810d0d721a8c0f88b9106123144185860b193652a412d892c8c17003c08686b90d460c2418581f116be30e41cc8c511722193431d8c7704fe0954496430996be30e40f88b9126ce003c6448a53027e00c42ee85e1061251a40ef830f197e0944632897b008a1ca44a7860b12990c26a288bb1001e1ae408686a306122d7c61c864b235e4f0c5f951af81de052c08081b3280e0ddc2e491af02c94d9e0078c8901aa032c63b8bb1188e319494fc29b281d07c608686b70d4607c25afcb5f1951294e2ee8201042a32fc202862083e321bc267400f801e5a5c5298c3903e22cc25afc18b28a22ec2598c9ab197d296e10994f894a7003c0778ca92bca1f2e35586430b86296a0f8cc17001e05b40b88b9110de32ea007c00f18ee07c46328ca90512190c32682a1196e1a2c511477782f6305c9be8b90801f003cb5f474f8b7a294a007c00f1762062c654400f801e1db40f88c65075e1d0c024877718a20e6c61c813d0e9e00dc04091c101ea2d7c64d82eb02de043a3a7c1f118ca003c3b683af0eee31445c8874f072a326a3bbc049044a003c2ee85e1007650ec0ed936505f20b8c1288b91193605e44bd8135182e51145f9474f84b652c21d7ccb70bba178406e80d101ae31dc5d88b9116be4d949b38c9b18a20944a5841f1875e32dc10d883303e203740688c7705362ec21d7c3df253d07c60f88909064a2fcc09a821b10660a1cb6180310e5a1e34b6482b518ed07c610d8833121232a41928bf303e231dc14d96c683e3177410980b58c3a32fa007c10d0c861adc32686a30e9e003c484821b064a5b24188883317e632a4b6682a5032a061c65e8c3901c25344267400f801e31940f88bf3026a5b04018804527021ca414380c9016a03145d8400f98ca07c45f981352d8200c402293810e520ebc0078cb6875f037406d96bf18ed003e5988b9103e24e045f98c650eee1f2c1d7840307ee101465c8cb5197e136c9e585fd001e0f421d7cc6503e22fcc3a786ab0d721ac435193ab197251bc1d78cb527b64e629d5cc6503e22fcc3a7810d0d6e1a8ca3396cb197a16fc9d584cea8cf03dc09a812327b70c6465453818bbe0f7c94f9697197e0f9c1eb8cb4966331940f88bf3026a5b0402280310d561ae435886a327b64e0403b815b02ae32e461c80d30e520f94a378b30a7b701cc0648729253e03940778bb1030a30e294fc5dd253d4e060f88bf30c8619349c093c317620a849538c16a70307c45f9938117624f0e0c88ca8a70332a463281f117e604d4b6080450eee00c418c81eb036a314460b803b29465144b5b872883e307c4654529fa53e52920f8c1f10f8e0e4c44f47c78d560e16321870883e331943c581f118ee08141c28cb7056b037434582b4870b3194321814d0f8e1aac2ee8709113e1c0465e83852c1e32fa1c2d6ab0eee1f2c2ef9381196a17f49e5800f2a620f420f8c6ab0c8607c4384889e83e331943bb87630c9a1ae42ef8701197a0e6c1ca8c3919360d7c09e816f2d820e14b4b938103e232fa1c2ccb701b6519a0f8ccb50bfa07c41c28aae8f8f319435586432d9e32a43e38a5a94a732f465486ab0c86294a3e3cca906221ddc2ee93db00ae04f40a08c3919721f1ca668cb500424f0c9cd8cbea78710ec2fe8bb103e203849e153db99520c443bb80310bba1784b6896c12c0a32fcb5596c527b606d4628803b2daa2ec406780cb2da55b5602596b9a88a305a9edd3db03d62ec414380c4ac0b5b44654814d00960c4402287770452581462881b527b607ac5d882870512030463b801301020bfc5c883df2d721ca2b02c2290bba178401d807b2c0a0f7c65b872901ae0374b69cb9126ca31dab60c5dd0bc2014c10182050412314463b8cbf2cd64d94b4b96c117215b462ee80732da20824b4d56d1819201cc02285dd0e525aacb4d56cf8d561ae419a56cd826a03dc09184d30d561ae435886a300ee056c1d78cb9273232d2b65c4d30bbe136426e8cb92a2232d2b64c2250bc207ec4198325053632a45f996c783222ec2b62c04504121ca2b61c045008631941928bf2ad83326c0bc876328ce5afe1cd8c38a947177411083df29465a6e94f8cbea8cf0684a3381aca9475a6ca5183e701e20eec65a56bd86225a9c6238c64ad77247c54056b981ae032c65b8bb10092453ab5bc0d7196d5ad65d880492d475a9460b4c4783c65a8c62383370d561ae41968a8aad630f7cb5589db197d5ab63048cbead570f7cb4d83e72d5359c465a56a3862632a2b4ec6b90d4659ac18494aaac2b311c19e54558732326a623cc47270b276c20386ef19714d9e0409418988f1bb465f4b5f810202aa598c3af19692ab612d936694b732f4529c70f0e02227a51ac6430c9a0a949c249eb819a03645d649e3ac2a2d924ecc21d2c09247e304860716e9229e3438b74914b06145d1489facb21774b4e96ab114a229cb54889f16620e0c1c689fd146a2abcb5894550c0e2aca453c38315592296b5496ab2d3a227c32686b90bba17841af837903be59644528a5316be5152452d69d2d560e3432686b906ce0d7c1bc96a9113e) (ReplayFast.packedGroup 6 0x2dfa4abc17f12ad2bfe66d8bfd14bb1bac26d8a5c957b17840fd82e30c8653bc180839928da48fc12294cb2caa321a4abcca3193e2fbc213845909b62aea2d2c15122ea1aac32186b702ca1c24b278591261a1402199c09701f6130425d80410c961adc2ee85df19aa3364621853b199e16941f780d12336331c22c8333078e50cc2008b9b19ba00bc213817f08ea32943f494ef26fe324a199c15122ea03ec325863b08a2554c49e92c102d1025e26084bb008217742ef83fd078e108421f919b012e335466c8b9b1886331c017807f019605fc0a883e5194a45d4a7783011926316c0a3820d0e5a1cdc13283991901025e21080410d561adc199874f012e30fc5c18c411876134c280802f00fe032c0bf83e5290630d418094ef185a30cc10681470e5a017439b880504ca144461886f1285a3112199c0410bba164c2e18c3f1706310461d802f019605fc1f28c3529de30cc0a386ef0c3a14546228801042a47da04bc0410bba17843a78c3f1706310461d807f019605fc1f28c3529de30cc0a3895700ea052408d81dd17ca30b426d83332c86200404b8c4492af1d3ca778c33028e0f940179175268a0c045f28c2d09b60834199872d10021cdc28882650de230c44ab8c448e9f0544b2040b5800a130405a874f0ab612ec669919b1646331422f894d89ae2bea3a7c4c12336003c25d86b70ab61aac8cd84fb01f600f42ee863b0bbe334c66284d715e62bd446491c12aa60f1c2008cdb0393182457c40b58ab603ec00286ab0c86192c35b85450a7602d4a1a8083009e4f9ca808169001e475c46488cb0ada227a05ac005097602d42ad8b230c961adc2a2853b0d56190c0e4459581de121a2aec55b0d56190c2ae81e58e1e227a05ac55b0c961adc2a2853b000a12ec31d84512336003c05a81e50b2a165c66541e5957a152c57f40b58ab615142e6400f88b6117c66040058d56190c32586b7129a001400780b5197a14ec28b81c98e1e487444f40b5982e31dc5d8800f129a1704a758b5f1871003e1d78005929a00143a78c38800b00145ea85dd096e32e400783f30169003e60b894d039232dc2dd800f197907260028bd5182e12dc0e48469000a2f5419e8bb1019a32e40d0894d0baa07945a78bf297231bac65f41e5800a2f5419e8bb1008225342c985e1009605249a2943509a613dc5c88c89196a00bc3fd845928521f2439e83d3017a080414381e503f2319265fc68516e932264a685930bba016428686ef0dd60f7cb4d8c88839300140e48bd499771aac35b804b009e1402654c0492635326ea64948498ef012400296a317a931460aa8c478806148a5afc18517e52d3e0028bd5030a5ad24a6c7c70bba227c4a6861d197e1c4c598c5dd169d253e07c91c08a8f253c2a349798bba25e2529c5ad02ea25da4a7c5490a962b5a2a3c9a70a8e25fa4a6d5cf113d1f2e0a881b28eef110c3f5474d8a9a2b42305c45309110ebe35b86a3098d0cf602496a48613177cb2341f181c206ca0e6c0e72bc907260a284b71971003e0028bd5007206240c68bf31762012ca224005800a003c0e683a2800b0c240f88b9101ce0724002864b0c7632a43a787cb1976112c3bb430983e22e44073810d0d6e1a8c0d982b182b213320f8c00f039200140e6816d18720ac40f88c6518ee322435586430c9a1ae465482a1065a0a2418989f283e34b8c321864d0bc207ec419965b03e10ac60e4800502f632ec0b68c39039a31dc0078c890b92171c65b8cb90d161bbc5ba41f18d561ae40d9814b065d07360e48005039a2e440b6817928aa30e20e6c00f1912178407481f1188e319410c81fb039a32a4a2b8a53029632dc3e581b283e307240028c39182e05bcb048c9a839b07340078c89021a5a7462882e9039204fc01885e1043207ec18894572d6247dc3d49614839b0114020894c8393003c644810d0422083463b969d18a100160f88cb7001e322409f800517e603dc0e68b910562043c3a381c90ee203741d78c7718ca515cb5342b1801e32242ee85e105c60ba41738c51193609d40ef41cd800a2fcc07b804303e232dc0078c89027e043401885dd0bc2035c0e4810f05c60ba4628969d28d2077c63b8cbf294a094434491b6839303dc0218cb7001e322409f80310bbe1d043a3874d23ee0f7ca5283e3196a0f54269812306220c5cb3a8c64800b07c465b800f191204fc08680310d721a8c02583090c161ea43a38a53000a2ec402087290eda0ac4628830b05d2043c60b80f5001a07240e684e91722095463b894f2d7a0cf49c296ac89d317842ef80372c6d0ac60f88cb714a600c4184800f191204fc0028bb100821ca4918860b0e8e012c08686430c9a17742f085df00765a7463b82b105c6043c07a8007005a305c0418b91013a0944b1e9183197e319415186890516251a158c00f021a5a7463b8041191204fc01885dd0bc20c3ca3481df18ca32fc12882b0800b012c0028c5100765ae2002c60b0e8e13a463b81f1196e294c184804b001e322409f803105d2043c60b8005001a511439480370eda2e4412a81c889d3012c0078c89027e0434b4e8c5105d2043c60b80f5288a01a4274966d0251294e0078c890192037406880d718ee2ec45c88c470102319414d80c08c1707c465b87710c16037406883af18ee25365d88c6510e3086414d88328c17)) (q (ReplayFast.packedGroup 6 0x295c5264cb58b622d62658c0e10d5617742ef9283018a478c1e3912522ae1632649cb3116b1322635586430e1e227c2ee85df078e49fc4c44c7781c21aac35b916709fe305e0a581b297ab0fd4a3d4b4f96461c3c51ac89f131317744f1921d19aa3374375891f16dd161e5e08bbb17222eda0f5c6eb16e9025e002809717aa07ac00285871311264e102825705164fe24c4d19b0bba18744d5874f99a211646644587800a161c35b945b0d46132c1fe80ef169d161e00281e5233602cc01e81510b0e012c07c8c7724c9161e00284bb23361adc355850108762b044cb443b8b861d3a0f5d19b0d561adc2ee85df1876116422f8c3d18860ff4a2d81e5078e2e0c210802f01961cfc39b87450ffe161c25d8c3f07ca07ac5f2850109b6530409d8993040214443089643188907ae3bc8b83019600bc02080b308764c34622831113b628d46188c2f051608140f58c17036a30cca4d8c2c8b0f1aac321864b0d6e1a8c5e384cb1fbe16fc5f284ed29d615042c3498793562e72199c9890666261a63bc59701de1aac35b84bb002a13ea632c1352bb130e623b81b2982f0f949a64c01864a242221dc3e70ef2010435b86a30a0e4dfc2658c33293630b410794c117ca4c341888325186e10ec6174bf38b0606ca5eac09713192ec635b85dd0bbe1a8cb3183c68667181c4c54097812e0ccc602494d86ee520a199c0970666253257fd46d2b9d2536002919b000a2bfca2d8c1b0bba177c60c845917620f1c2ab91251832001432184b30d561adc4a684fb0e1251e24a6c0050966307c4a68589184d2ec660c80050966307c35586b700e601dca6884fb129a309a57fd19b15fe0ff431d864b08a21adc32585411832306c611845915e12bfe32585dd0c76177c1e3845101de2bfc5a7c5cb090d2bfe31d864b0bba177c1e3845101de11dc8cd86b7008202cc01e86a309962bfc031820124ca03e460f8b8118322f8c1f2802f019604ec26d912695ff1adc35184cb0c76192c2ee85df078e11440778477233600f49168b4f00f651bc35b864b0a82010460f8b811832308c5f183e5005e032c0bf813b09b6304c46d82fb060215246078c09041a50a223bc03d0d6e17742ef807700ea0184037815917aa0f1a199c09708ee00142ee85df066616f422391e3078d0cce07383330b8217c2199c33317622bfa2c3c7090b0d2f5611d8b4e9763596407386b70c9a1a8c1e084cb02a22c5ca36949b072e0e6c42b802105fe0d2408e4b5f828235025a7c6b70d460f04265815129ee047257fc6b70c9615046118af19586152c5814477984e065c60a433383ca306c8cd8459183107962ee85df07fa59ea04bc005012e0ccc23b8af1010654048cd800f0d562bc455e86b7000a190c8cd85050aba2bec57f8b5f169e07925afc6ab157a1adc2828bdf198e05f46529609190202cc321864d19620a941469012969f00148cd86ab0d6e1414325853b24392bfe66c8cc509ba2ff2578c0050c961adc2ee863b0bbe1a8c5789665078e132c2288af98b961f3a578c00528b6466c578800f801e333c22c8cc695e30014259919b0d6e1aac27d859715f62b066008ac109ae13645fa4ac1998613745fd459782964d1223bc333012e001435586b718862f1c4ab8c3d2336034422d8c3b08ee12cc61f949109f6135c2ea8af08abb17742ef8083088e4b74a9a4477a33630ec5e38957187a310c32586b70a7631040bd817d0b2e2e0c61a96090aba2af45f284dd2afe466c8bd8c3b178e1adc35184cb0a2e11da55ec04b1579157635586b70aba23342828abd820213a24abc5dd0bbe0ff4a2d83c7188210fc55e4333812e001435b85dd0bbe1a8c19983fd28b60f1c265843f12ae2f1c6208abd82f62e0a4abc5bf0f9f03bc2f84333812e0014199919b0c861adc2ee85df0d462af48f183c70f9e255c0a581010252132c299933d0b192af635b86a314bb16f42e084ca8f9f1aac35b85dd0bbe1a8c3e783c712ae140426585330b7a16224abc64b0c7612cc2e0815908a224f607381b28f9f1adc351807300ee0ffca6884ca8667025c02080050c96177431d85df178e30f4068833307fe12cca3094eb078e31048bd8c3b17ca1084228955302fa116409a80f7186a02ac61886230fd216ac23a4623806217742f087450e5a044c100820b05c60774616447795ea177457980f7026a177c1e3842115f211dc30487470ea2311408981232d120ce46194477987a17743e7800108ee080431194b2866730f461f8097127a001435586b70bba466c61d8459066613a4080850117ca136c5798af50b4a072462245a58d6e17742ef86a308025a32199cc3d000a466c61d8459012e2f1c2ee85df170605ec6208333078e155ca2e8b0a8667100405acc45187e2e4461e4097800a00f42ee863b0bbe12ec07d84c1016a025c19985a5187e310461e893d238250d4aa98b83078e05fc213840107ea30d46228c3b29de116461986f1158124f661e8c3f0096013c65d8be5247230ea2d2c0fb0982192c2ee863b0bbe05448ba85a5078e1144aa9893d258205822d2c15122ea130425d86ab00ca01e41ef840107ea0f048f194350b2616942c0857f113e4d148bf80b302a245d42f081fb14ba2af44ab8b93198a05fc64e4a5d99a62e5c6658c6b19ae109c3428ade92af05448ba80b3157a2bfc4ab8b9d14ba) (q (ReplayFast.packedGroup 6 0x2e64662802f02e6011c6118ca323ee53bc10a8c9090db036c0d64869812e036c00285dd0bbe18ec3258451078e1004032803d286e06b23a7c0970c2200142ee85df0c76045c3258451078e0fd420083df00f22ec4269874f2a1e229a3a7c63b0c9611443a78215041e219c4348c9102ea109c435c97912f921a62f0949b247e314c0fd84db064a2f9a433cb8529362e2a3a7c63b0c9611443a794630bba1784433802f12d2526c0ee8b8b05c61bc4a65474f808e33145c9874f02ea2202433c14501b6518c42ad1f710020a123a7ccc5172605d421389788c2300142ee85df0c76045c3258451078e0fd420083df1762025ca318ccb172a33446608145005e034c023874f0c2250a23a7c215041e3234a4d8c548c23134c26d950f17f1045e04b8005007a079430880c901b603644ab8ccd18f6012404091c10156327c0bb811703ca16964d58cd0822f169411381172395184635b86a30c22132a311cc2302e22f1230ccccd02e22f62308d659000a079404b8623067a2af4a1a804f1976528421088550c222f04453874f119118460278abd18ce4daca31886710da18443f7880508f6332c6608bf909b61432308c03f0bba1864304861110d2017230cc03f0bba23d4435861900b921b62ee86130c1e23d2433c04f157a319c9b5946310ce1fbc402851519962eec661845908e9219e027804d007e2af4633936b28c6253c62f805d10ce21b44358a5716d9253e55e8c670bba17849b29609247e322402e81770066313242accbb009e01342ee887d10f221d46358b6d114e182430388548c4700140f296590c46526c4a79483293e025ca29936b28c60684002803d2896303660f8c0917c600cc10780432852134c26d91671831253e311809705f632c4b2c949e8e5f012c4a74623acb2527c64d8097149a596400281e526d6518c6158c1f1836308c607862302ee08545ba8c130d120c046068c09015600cc0408ba300821cbc7994c9b812e2934b2c800503ca4daca3185dd0bc2520ca4f8c9b03be09d4658cc2302ee304a64dc0970342001401e944b0c46307c6048c9b17c532266698c5919362ff2643c3ef08ea488c286495b92d22e745cb8b99170a05142d4895a817f025c066800507fa51bc8b38c7718ce51d40f28969017e2e745cb8b9916fe2e4c5c285a909b6256e1079428817f00140f28969012e03342ee85df07fa0f1c210803d0c86178439f87370e5a080491f895b009a00b403d80f1017d30e600283fd28de459c63b94750bba177c1e384210d6e1a8c26581e5012e00f42f0949b12d22d3c02480e5067a00b48c2807d0402089461c8c7981b2034c5c44c3998ce30e263bd6a119860fcc6644c67828a04dc5fd4c398e5248c404f8b80969f25a4a3a8bc117762ef45d48b7b17422ecc1f981450b52083c0698ae189b650a252bc689175a116463c4a55808e01146334a4d828a28b60a18c8e92d300cc0178b8492b70804419923e92af036ca5b4953806200cc5e448a799ae52ec664476b98c25abc64347418bba2b7c570861315b11ce660183e717e908ae0ff822a8c47307c61586f1181d11de4ad823912d104465268a57123e184c52a40b5986e30b44388c2f036a03d404080df178e1aac35b864d0d721a8c5f2810b066a0c64b0493c5186a0c341af87410ed60baca58810f06de28b2051c049007a192c2ee863b0bbe0ffc259815b078e59bc2284097812e001435b86a308ee2e9c02480b507fa516c0f280e50222028c5a78623188a00f4326863b097650f4619969d0dda229c6184623988a17742f081db2d1e08846188c330d0e188a051c0b5022231141fe80e503ca1ae43518c2d187212ec5e3895701465a1cb058c3328720c2c3768952814712ec5e385dd0bbe0f1c2108b83007a31dc3a387390ee2029405180d5001230c49ec960b186531de5e380490c9a18ec7ef93f317ca30ccb38814f287a45dc5b18936987302d4a2d86b70d462d3a088d45b0d6e1a8c0888b4f89960cf460249af845246122c3c30128d104460f283fd13b604445c18c3101aa17742ef83c7084212ecb4b8bc71866255c09f80a50e6e1d1408a82e328d250e2088c5dd0bc20944b1e9686816b59642c38c3d009200f4325863b0bc2177c62280b50d0a12ec1ff84b3178e2ec462084510b56037c040802d01ea0444618960b1866188e3768b748223108461e8c4507e2037423d87e90e8a04447ef8133027e2f9403d8c332ce2086c5b189ae8b0f30f4024803d0c9618ec2f085df2cb2311405a83f10d0a12ec2598bc717623104228817d084216ac0408c05186a00b4a22960901ea2f94618813501ba010c311927088ef001423b8b4f2cb232e42c38cb11972161c35586b718ee13ec8f18c88969f001423b8b4f1972190c0028c390d5616f4387889f0c961adc2ee85df244a155c1e383f509f6262261cc5dd0bbe1004a3d4b4f8bba177c5a791e3187232f41e34b4f99722d3cb2c8586969f4de45a74b918d0a51025a7c63b0d46192c35b85dd0bbe11441e3890d08020cf466a8b4f172a2e5c5c88b9c99ab333466d8b9119a52d3e60d8c2b084e1a145724477800a32e435586430c96516c07784770366170cb2c9225169d32f6325863b01de3c0265ccaf9096612ec5d8864b0c76114465b85c10a2e48949bc86ab0c861c3c44f921d177d32de07385f094af) (ReplayFast.packedGroup 6 0x229c9db814d01ea04aa0a4ccc9008e025c002800928b6334406d9499028a4dac2608be10062099205fc0050012516c9b580970bba177c52681c5029202fc66b8cd1173a526406d84c1088e2f841e3803107ea33240238265a852229c55e8c2a817f001400481c50292025c526945b26d617742ef84c1017e323c6468b8b179e16cc06d844700620f1c1fa8c8b008e50a426d8bed157a303a05fc0050012516c26080bf038a052404b8a4d26d61444004800528b6025c2b08ccb172e036c2ae94b504c91586004800528b6025c37885610b662e542ae94b48ac30024002945b012e09945ac80db12ae155ca818b94817f17740188bdb0de202fa288c005001207140a485dd0082144437888fb123e240a288cb971776111ca8142658012001402e88051e662e5c2ae8c1e838b09941098215041e31c40e28c4a84cb3254108820d190631740e2c4c12d3905260a4809701a60014004945b26d6071413284c129ce2f82132c097000a05b42608be0838b002404b800504ca07140b684c1179d0716002800928b609940a4809701a600bc526936b038a322c023855e84cb052404b8a4d000a0024a2d936b04ca14442608bda8a23025c069802f000a17742ef86f116b22f542609229008e2f5a132c09702da26aa0e2c5dd0bbe0fd41e385571341052604b8a4d000a0024a2d936b291e526408b948d0292323c10a81c51986459c27b93b317f5071610a809702da034c01785dd0bc2011ca7c87290e6e1d0c9db811527e6001c1718c57038a02720a4c097000a0024a2d9499022e5234a47859301a600bc526936b0b6632343788215029214cc1328cc1008e0174402851109a61622132c097000a459c27b93b317f1052604b80050012516ca5a4117800a1304004c009012e069c00486b70d46132c04b8117005e034c0ba817319a6308c6518145067a53bc5de8c910082052466d83f30de208549144149812e00240ba86b70d46001430883fd0996308c19e8bbd00fe05cc65194ef1922034c2ee85df078e10844ed89d90b0e31fc636967d18b20a2c12a895104c9045e00486b70d46132c08b8097172e2e640a2817717022e3419e94ef16f60104066965917162e5c2ee8b9d07e61bc410a9229017f240448f88f880135964004886d0bba177c002861107fa0f1c08b80970bc202fc03880f101ca21ec0fd8149128502fe004809710da05142ee85df000a18441fe83c708421adc35184cb022e178405f8c790ac207ec1008987128a16a4a37916718ee51d44a3833d12d116a635180090ac217840fd80750d6e132c07c81288ac302fc08b89870293317c04b811718f2002443681450bba177c002861107fa0f1c21086b70d46132c01e85e1005e4c34a37916718ee295439485612462094404f873f00fa05248e0811901f6077cb4041498bba1784031804903b62d3a05fc00910da045c2ee96a70292012c0278cbb10fa21e443a8c63114e136c30680bf1725052600496a7000a18441fe85dd0bbe0f1c08b803d1102261c05fc0092d4e025c43681450bba177c002861107fa0f1c21086b70d46132c08b802f01a64c34a37916718ee295439485612462094439f968f169e0cf46118c2b0b523032004c86d0d6e1a8c002861107fa132c2ee85df078e045c04b803d0d561ae4b2c8877017e21ec4c380d30012251410c918500f6052419749459356320a43dc5dd01e211fc6418c7f0b52267a004c0052336025c08b86110bba177c00283fd078e21b4b2c803d017e261c0178945028a31dc52a887b0e5a1cdc00440bfacb21adc35186110996012c00d806126ee30e4a4d80be80135964188809710da05142ee85df000a18441fe83c70842045c01e89870012027c8b3807d28de049c8e049458d6e1a8c26585dd0bc2080491f8c5f29360774a2b804b01e208ea004c02f013e1cfc0048bc1175653145d948818d6e17742f0888090f75964188809710da05142ee85df000a18441fe83c708421adc35184cb022e00f42f0804901ca261c069887b1103080491f823b03b921deb2c8311012e21b40a285dd0bbe001430883fd078e108435b86a30996045c06c895b128a03948cd8c7710ee29544c3887b867a00bc396871f0e6e027c03e8009278a302a43bd659000a18444a2919b18ee1adc35183fd09960cf44ad809701b221b40a285dd0bbe0f1c2108117130e251c023887710f622043048cc8928f17742b0825104aa460c60449458d6e1a8c002861107fa132cb2c895b012e036443681450bba177c1e38421022e251c4bc8987128a25a24bcc5dd008221dc43d8bc10c0e21fa4b4c02f0bba1cb42b0873704a2095439f91831751256e109820b04223174a4d8c94928b25140024947812e045c30885dd0bbe00141fe83c710da59644a1802f292e0aac62f80d9028a10844a38bc1177a0fcc2d4855e928f00bc39f87370e5a25168cd8c769287193432182ab054617745ce8b7b170e0a2c4a189450c0e251a4a7c229239521b604b86b70d46132c4348bbb067a307a434c18b19591d3e321864d0bc2086c0fc917701e24ab2308c117012e0684325863b08a218443a78cd3172e109c2eb8a528e9f025c30880db000a17742ef863b022e192c22883c707ea10041ef80771762518c0a2874f0a1a20043ff876510d221b44a7817502ee2e4c5c08b8d008e45d4180895a929f)))) (q (q (ReplayFast.packedGroup 6 0x12cc25d8bb107fe00f4325863b01ea114407889db00062f840a48bd700fa08541048bcf2a262f2a03ec0970006001400084bb00fa2f3c0a180f516fa034c01783ff13b62f8414280bf008e0f9c2af407d812e03d400280010976000c5be80d3005e0ffc31d84b31762192c22889db17c203c405f8421007a582c0b38b9f009600fc027873f17862f5c39b8137273d000e002800107fe12ec07a89db012e1ae4351800301a603345ce8b7b2c165a741858b8b170a0ba40884003817e000c04b813d050a1cd2001c00501ea1444192800323362e4a001c511064a0be404b813d000a00041ff863b096612ec5d8864b01ea11444ed80bf084200f439f809f00fa000c00394af0aba06242b0804b2ce247040808c188ac3466c39c455d800200142ae919b28a230622aecbb328c22efa288c00500020ffc31d84b309762ec432580f508a2276c05f8421173a1cfc6159451178111d666e818918050c960238097027a00c431d8005000212cc25d8bb10c9603d422880f1017e10841ff803d07ce0be46328729295e1d0c0038115013e0b8c5bf94ab00962e140b393f317150be631d8005000212cc25d8bb10c9603d422880f107fe00f410a820f04120be45c59513170d0be6002800107fe12cc25d8bb113b602fc21080970e7e4eec128968f247e21c45d44285800a000425981c5029233146118097000a000425980f5038a2e6406983ff09762ec44ed8cdb022e04f401880bf08420f9c1428bbd0e7e1cdc918874529f25b147ef821518da2ff46008c90850b001400084b307fe03d44ed81c519b62e6408b8097007a0124438944518da2c745fe41c58b5e025a08bc005000212cc25d80970b5e2f7207ac0e901ea020406140f581ea582408b81c517462f8c2f085dd26ca001400084bb01d200f41ff816701ea5824a3e81e518361ae4351830b029e59c403d82270432302c60c8c2b08b228fa0e2c8a5012d045e04b804b114a2f8a07ac0e90bc217749b2800503ca02fc00083ff0976025c01e86b90d460c3407a81172c16059c4ab804b009e071414282f917ea2e845f38bef08b20bac45042f9812e04f4a868fde850b0a1404b41c5809e013401f804b012e255c0028001096659e40e28285976e06145fc41c5800a000425980970b5a0f8c62c8bfd18da080c6324117812e03d409e8005000212ec2f085dd26ca254c05f84b3190a04543a387490f56045c0e282850b5a168462c8c9119b20834a308cc5008e0f8c8fb4285812e0014000811703ca12cc2d78ccc838b00140f281c5012d045e002800101ea02fc04b813d0bc217749b284bb190a04543a487ab03ca045c0e2c05301b6255c6468871067631a41898caa822f001400080f5017e025c09e85e10bba4d9425d8c852a1a045207ac005000212ec2f085dd26ca254c07481e5017e12cc1ff8097007a2f745ec85ad01b603d4025814f2ce2059c03d8bd7179e080402383e30286157a07ac097000a000425d81e517b2036c2598bdd0b5a17842ee9365179202fc5e180f528ae32145e796a7041a2f2c18b91f481eb025c00280010976582c0c28b9e817f001400084b30976025ca2480092c1202fc5ee817717a102fe00280010966025c0b8816f194500260028001096612ec31180968003596404b85dd0bc2000408b800919ae03d4109820f18fa4d9419240098002080405f80050012025c321864d0bba18ec2f081c5041e0a1422383d303f2300423a943b03b64d9417c954e88eb313c0c38be687a717742f08c5f26ca48fa142c097022e00040e2820f017e08041098285064b26aca49966b2cee2f22142c64d0bba18ec2f08c492d0a50ea0e2c1170002015c0298201017e0014004945b012e17742f0949917c20714a1d81db05c60be41288ca702de0a14a9e8b9c850b045c5f08097001202fc000800528b652640e2943b05f2329c0b785dd0bc2177c2239365078e317c1fa890916520c9445341c5812e48fc48483251966061c60140f599ae083c62b4001800a00242608001000a002460f80f50aba2e5a07ac001012e0014004945b26d62f6c60f803d27662fec025944510d22eea000c0050012516c04b81a128ba02fc002800928b64dac0a480f5012e000421081c507a609940a28337050a21521e9c009000a516c9b580bf0292177c2ee8001084213040e283c700ee01cc1328097028a15740568021178a00c4a148c1909a6136c0958be2838b0014a2d809712ae540c4d24001800a0024a2d8097038a0024002945b26d602fc07a81490002099404b8145066e0f4c23a828500ba1fbc28884c117ad1446a2d84c117b22f1423d84590d122e7c9428bcc88eb0014a2d84c1088e2f645eb84592a062e7a1e9c009000a516c9b580bf01ea05241328097028a00c402e872d0fde1d9423a8511088e50a491483d308f6183c3a04511800a516ca9b8b9488eb025c0b681ac850b00c4019802f10ce2df2132ca55180251d2000c097028a0014a2d800104ca0f4c23a87e90ffe0a121e9c4d3000a516c66084db17f205349a28c1a84cb0014a2d8097038b03244ab89a5010254d2000c1450a1a1fec3e4800101b603644ab8cc118f60f4c438969e800314344008c87000233020a4d19b000903d6002919b012e0514002800928b652640a48b9d19a2036c9b58cc9008e00bc3948743017e1304a148be109a6) (ReplayFast.packedGroup 6 0x2d8c3788a84802b5a74a2b8005014a0c24a368a77002a2b0205fd4572d4e001405f946d16b22cac2ee956b180502fea2b96a70ed5029635586b7017e140204cc09f01aa035c00180a5187a31ec1cd80f507f2027c06b80a501aa31ec0658bb710e231a45fc85dd191a515c18b89db19a2026437696ba81eb027c06b80a5000630f406a8c7b07365a4404f80d501ae31ec0658bb710e22db404cc09f01ae035463d80cb176e21c46348bf900020ecc325863b089e3234a2b831714de02644af40a580120324b2b4009813e0354065800300020ecc325863b0012145c05285cb061217142df8be5174e30c461d8c411886001443884dd08522d8c2298ac6814b035c00186ab0c8630f42e08ccf0e1e227c3808caa8013027c06b800300020ecc35586b70d46029428084ff001203d461e40a5813e0354065800300020ecc35b86a3014a03c40d481c5029204545f241c5800230fc5dd8c7d0b86172400288711582334c6358429158d06a600083b30d56190c325863b08a617242dd855318621c3c0028a348293164c06a80cb0006014402a800102922e9c6188c3b000a21c41d384db16c650941e8414980020ecc35b86a3022b172426340f1813e032c06b80f1176d044600083b3075d03c606492831835029604f80cb01ae00041d986b70d460c245db81111835027e0018b83013e2e4c05280f1172a034408a8b7a81e3172c0784115813e2e4c05285df022a045e1fc851707a9045600083b30d6e1a8c5c08111867a133207ac5bd098d03c618480bf87ee51ba052c09f1726000c5c185df23c60f5a04fcb7f013e06545c740a394a2000204fc09f00020e9c5bf8003170601445cd80a3172a02fc05285930b7a17045cc8b970846037e26d941e817f00041d986b70d460ac2052c003170603240d940a39736000c5c180c90b8617c41e486ab0d6e14043e3858e813f2dfc0018b83019200041d9864b0c76027c26e84db17362e5c2e080a316f603445ca8403096e182a051c4d300062e0c064864b0d6e0cf405285410f8e162a04fc0a3172a034404f8b7a814b0544a6840a380062e0c04f8b7b019e2e24051843b1735028e0028b9d16f60f2435586b70bba156c22f850515e6072457a401582a2005204fc33d1701000e06980cd000626945bd94511701000e0668003013e2af45d1409f975e061c5d040978d6e133a03ec001076622d42fe957c8013177c58240038102481c0014005880a276a001cc7926f227aa000c07d000a0004259809709762ec40048c230c76192c22880030b463364a2894eb177a06145fe4009800a07940018097000212cc004807d838a000a004c5b71999000e04b807d027a00c40018005000212cc25d8bb1084200240f28c792892028c0a480a50ec61d9404f8b8914b62e4a052c097000a000425d84b300120794a24800318f201f409e81ac8147025c0028001097612cc00481e52892000c63c807d027a0294051950b012e001400084bb096651240018c7900fa04f45d884210e86027c08a8b8b05c60ba4a348b848147025c0028001097612cc00481e52892000c63c807d027a2ec421080a2814b025c0028001097612cc00481e52892000c63c807d027a2ec4210969701472e74a85809fa4621d0cb30809e8013000c0028001096612ec5d8864b0c7611440529659014600246688c8301be084464a40098146000c05f8009042a084c63840bf800a0fc41f3919b1981002600480a500fa539c04b4009acb2029431d8005000212cc25d8bb10c96114404b807d027a00c40018421001218640b88abd07e231fca448bfd042611ec0219220814718ec0019659014a001400084b309762ec43258451012e01f409e8031084202fc05180df07e2324c4d5851702e2459ca448265244d037e03e8005000212cc04b8cdb01be05c402383e301e1028e0018001000a190c32685e10402317c05182a503f103c603e8c6518562af460140df800a00041ff809719925184b388474817f0004b2c8005096612ec04b86190b490296001809701b6036463d407d8bba1874002800100fa459c28b8097096612ec5ee946117be16645ac8b3117c101f604b8005000212ec31d84b31762192c5eb807d08a202fc0048abd1786020c2108003179a03645ec83e317ba16b4052847b0fda1e440c28b9f01be03049e7828704a20aca05fc005000212cc25d8bb10842025c0018bcd01b22f5c03e8bd907c62f742d680a508f61fbc3b4863b0c9611440d6813717862af45e240a58006001400084bb0d162f3203ec0970006001400084bb179a03642598bb1084217742f081e528922df403e8be12d2e2f3c0a18117035a1d8c91880a504a20954b1e8bc880fb001400084bb03ca2df40178097096651240238003179a03645d8842107fe00f4321864d04260f9c05f8bcf02b61d3c03e8bcb01ca11fc2fe82a3173e1cfc1458737141e06a439640bf8006001400084bb179a084c0f28b7d005e025c259944901b22ec4210814329f21cdc39f8b9f28a22f1203ec003000a000425d8bcd03ca2df404b84b328920ffc01e864d0c76056c8bb8bcb0bfa01f45cf8049231650f41108bc904aa24da03ec005000212ec1ff815b007a45dc5e585fd16fa025c259944900062f345d884210c861934059873f05160a8c39b88950ef201ec9e58221036a2f22001c0050002)) (q (ReplayFast.packedGroup 6 0x58d236ec56f25e5124e1c086dc85df04d417741498536052220ac49308291de6371917e89470b74251476b8d924b4a3b4c6c925891d9636493ec860f1b24183430d8d920c323a7c58513951d16364938a8e830e1cac5473f8dee44a239cc48d25350a4633682908e6f0e4cac647358d823fd2396c035255110b632c842c8e5308f4906449d8026101c113922e85df03dc08741d38cca1b141e2874b0386074c17795e900260f1424e91d9082e029c2294105866a0cb408295248e4f004c0af864723911c4e3888b588d131a2449188f30e2e2452344c6890e261c5448547218316064477d468996b21c44478465f9ea611647ac430b8d920c2a31bc14d298e0ca4094812f09f24f5a311c3e307de362a1f3c2d107cd119e05d867308ce119431a868b25f51886009951a87cf1b9499b406b87ce01aa30cd1e30a4507b6022872103d918464dd8b4b0a962ba2306c6571505182e09f82e9067513be105828909dd17fea808563099117ee041853302c5169603980710c49162e3688671079a183c2c3c5ff105211822b0c32b26660cba288c40b0ce211821d4c0dd28510996146828b20c109867078e05051238ba0f2c2b9265e0a7c8af81ca80db033c06a8cf480d700cc9ab40678d920b5c186403d8106558c9be403b88e611b454c40378026012c91d40138026158401e8511118a0ea444e88b9046e019c459803721861ecc3c0803b111601ac130888480d700f401d888b07522274156890e807709940094037917200f401b803b06d209ec445836f1109019e0f28012807b004c01e806d0752019c03582c280db1b1c036451180261b24288806d80da243a215cdf505163f72036c3a9113a004c03682ab055a222c132c37d2b0901b647e83a9113a19cc009856103ca22e4459823707020a4448240399c264234147904a80270ea444e806d00d60ea448780390026019c06088a311ae2314482826511fa188430385a51116161c45c80bb070e38ca034c6e12c9500e646b80390752227201cc5fb0176019c1d4806b00720b0c03684210906004c0608037007633c46fd8e0d04aa222a01cc67f0816019c03684210906004c1d480c1114600e401b803b007a17ec05d8bb91c6e33c46fd8dad176a10ac17582e91c423864034855b08c61f7c896823706f222e2034c58b273a01a4035834a8bf711b448745f78ca6113a2c5c58b124d16de0c581911de916ce0b68d268b3717942cd45a98d864ca203ec07d21520bac75a45a58752019c01d806b04a20ab40e382c32045168e0f491ac802b005471b8e3b08ae38d22ccc6f50c6d097e32f825e8b17243c388891880fb0b9403e4587806e00ec120837922c9158601c803b0d920ddc8a2455d8b7e1132288c03b007a198c2fd45058dde1bb488d4501893215442a043a992320ea4388890e85db0ce416382ec87530ea44934475838e353a1d4c3a922ae01a401c803d00da1a8423a43a9807200f48ab927d0d421ab41d485b9099911d635686e10a4613321e4c5b90e1d0ebe35d84ce875300e401e83258d421ab426742f98d761332158d42f0a510a160a18eb084d307ec154425f8bb21c9c3be825e84cb00ec01e86630c4a17da0f7c6e50d920b44ac941e585a20d0cb1941c9809a01243298647055107162bd857d119106a62ba857d1195052607195b8822b03ec044816081eb0fd41d440f1805e0104a4340bf8d120fc488e40b584320caa052c4ad097a1af204fc23912c9026613492ba80fb0ba476040538d4a1a842a8858110624fd200ac01521fe116487d401588be116c87c400980020ecc35b86a3002a014c00485c9013d0026004805300fa1fac22180c9002a00041d986b70d4617c4263407d802a03242f8811100a6005400480c900020ecc35b86a3088602b401085f1099a01f40a8837d023901f600480530886032405680210d721a8c35b807d002a00041d985dd0bc213340a8811d060e4d941ce407d80a60054064807d0b92579203ec07d0132005204fc5cb098d026600083b30d6e193431d86a3072e0e6c13e949b099d01f600a815700a60024064800107661adc35191630fd600640108443099e131c08e84032489014e029807d00a1025e1af816480a30144000407d80a60054064800107661adc35184cd00ab05643e24053802a0024029863b0c9600041d980c900aa0084056844b0bba12dc2ab87c7113e187457f405582a21ae42ee85e10d46003408e805526ca0e641834053802a0024029800d0736015659a8bad01a231ea029d49b002a0024064864d00420e5c1cd8856802b000c6028009000600041d985dd0bc2005461e805309d20034026804f174e033c6189365000a5a645b188f480a700040018009002a30f443780fb00a30ecc3518096802b0024001805100a617742f080d101ba2e9c618800d067a4d9405a400d806e17842ef8ca88013027c0048099001a03540018c3101921f2c051400d8006005400683112d4e0e6c5f28c2f063230da006c015013e032c001800d10e20e6c5d3400d802a03c40028099014a0c24001805100aa014c000807d073630fc6178b6318760e9c26d83d10fa61f4400681ee80fb0054001839b17c90056078800501320294184800900060324a2b96a7017e005407a8c32802b515cb538005014a0c2400a946d0bba2a045428a7700fa229a07acc3f188a) (q (ReplayFast.packedGroup 6 0x87c1128304983738343428e1281b735a43428d6081a7034c60d80da985f304c6f64c1b81ae034467240db9a8a032c6f640d381a6036c0668cf098333dec3428f7298271c847fe4c0f831606147a38d1b18ea3d0a606c18503123842605ce850d0a3a32604d37126de3832600cfe30d0a3fa25fdcea90d0a3a825e0cce11b8e547c6e54bb997822ee46cf4bf9843e0894185406b9b72373c0358dc497eb37a477a81931fcd2fbe2db81851e312fb6203852297cf2474388892a855b284c15689d497c73a1472c81851b592f766d08e63030a392a124c24924d60a8a5edc0cf1bd92f661f1910c87eb013c1fa807a97af377c0c28eea97ab1a2c81d4bd18062084c06c813d259d2f3e0208dc4952309545484bcb806621de0218876979306340c28f64978b06340c28e5e978706146904bc1830a062c72b4bbd830a062c7a54bbb87e652b25dcc1871b552ede144828d1b492d6e3458d948e272d6c5d48712976b1a2c76a4bb38dc60b441964bb187360c1c9b28271004654ba4a3c349128d113e31d864b089d0bde36482f70d792ebe5d7906f041640a25d7c20d0422407a5d6cbad175e084c1029054975f2eb4821820920e52eb610382150422412a5d5c2e705d640925d4c5930e2a2d6a2f6c20d0bd92e9e14d8ba3843207da47ec2d911f9245636b8914960f04849a04843953205cc4214a99a49639aa539cee91ede06146ed4a019ba23b840c98f7889272c1c54c8a01092629ca5d0c427084a38e24dcc23913712e7e1de802c8b1f07a42bc83cd0b1d25ce30e83fb2336504a4aec71712b9259e1688973173e0e2c1c18966973f0b444b9893f0d5e455a49fc387070624fa4b9c2d105a61abc4ac838d072225248ab897289bf123426f95ee9723055c07786208a5312342b78528971f08f42ee86650ca92e2e32986490b02508a33fc4970a3213322c7c0bb0cfe480ca93879d0c6a583214ed1a30b1e0a743844b81827203dc173811284d709ac0dc81d896ff1a9c35d84c696fb05040a281471cf92dee01080c096db022404782a4969f0384aa483d492d325a4a874b41888e4df24b4c96926192cd688580fb02a245d4960892296634f5ca03494b95120ce45ba493380ea4f0243ac875126525064a0894a965737547b481851dc9093e0138021049d2ca688891392b412c7636b857b22952c567368f6f02da34b2586d45f280916a616385a8837f06fc0fd4aff9eee06146f14af581c601ea579cd111ae60ba46a94ae19a6e3f440bd8e76928b25144064941930625041c3933f24824faa563c04d043a01ea552c8b307452a7e989915085630db498882b0952b12348a94a038ce619c43368a02925b05e40b98e8a8d2f3b2c8678d8302f23b2c86790350d2e24b24c5c0bb0fc926062b68571130111ce239846b131526164d1897708da26121abc2cb04660d5a53fcd7b1d7e05b47fb4821871629fa2d4c5a9104244ca496c2eb12592a4e12d8a918bca275a542c07300f20b0a01dc03b152a2a9201dc03b152611bc548486d90da37dc12a8cec95031a1c849459986de166253fca7f07062aa2536c6410c725aca4fec387072629b24f6c9fd072227b2537c185063906a60d48afc82d30bfca7b816894b73bc40c28de48b3308cc330859894af40b485082e91d6d295628391f094a70b540ed4a5185965932526c6bd098e0ecc0004a3fa7de203251ac60725fd283e07d816293f3184c36149eba77e55424edc07725a92766111822906150ede1db84ca9397145c5ac49a585f6520a4cfc225044209ea4c3c14b27aa566403d497d92ae0c1c16a81f692f300bc06a91f692d30f9ca4148358d16037423d45eb8bb60f3441a4353846617ac3d983528e4f091c9b081c90e4d257e2ba852890030ddc400473f901a2044908873e92af0b4418340bf842602fa4a9c1672b1d1fbe37d87ee8fbb0e243ee4947873a087c18346979b06096c81a42b190c21ed41a8869d056118be33a944e85630ac41a986970c5d24c610b959686f70dec49849458dea57024a1c11d004e076249bc88b076124d60178033006a00c474b8cfd088e3a42498c1d7227a090433295612ae9249e07584829247020c0b0491987fa120a2e7d3e10b9d24562bd812123a6242a488c3cd0af238fa487c2c72415242e2bd91508fc31b6c1e686770ad6104424687e108c11d362a3874d16811cbe09d81411cb9004e009872e9213004c54f43bb80260eea482c013238d240e0098b148477004c11d49018026244216dc01305b523f60099266883b004c20e44a58026129247dc01322b523e6009922c91eb004ca6941678026059a42cc01310b123ce009914e91e3004ca1b48d780264f7a462c013257d22e600992bc916b004c9b448b380264a02452c01323fd228e009922e9143004c90b489d8026448a20bc013082d222e00991d8910b004c8bb4881802645a2016c013005901ee009807a90f71bf437d816490ef04ec5704875926224dcac3893490db095c1298ce690d30a04121824102c10e3e4fc838f071229a2433c6f92b75215634081f8906319ac0fc48298bc658ba402c38d264518660ac861890030b4c993462d8dae18b21d5c57f07551ffe1c391548ff71b5c58647ef8d8a461a361c6c324851ce636f873880d7011c035451188da14423e9c46917211f4637f95088e9b15243a6477d8cf6) (ReplayFast.packedGroup 6 0x1d06246874098333a9428f85210b8239247488ea9234e3062754d4a1114a557a752ce49053a1be415385892a32481430c863f0c8e55947258ad9183205545f64cbd8d0a32f47b190f7062a4302748c29d074134c68e2868b04c930e66c68f7697930e1454c4b5b8d1630e214ecbc90a3e170414e950f16b605547488a72983334c43428c191a7205d47e94bc9853a055429191e3054e543c25b8bc89cfb35a460c4bc9979229ca698cc191f8e05d46984b5b853a39245ad85c11cfa101c6894e7daa1e326a5adc29d1c92369473e8ea481b7036c3438b5a9d4b12f46d281550df2341c30c86e307460bec1a54ea18d0e3d6a68ac66b190d2fee54c8a7292bb1c5c545429d853a16e41538ea117f60e647248e8b018a19ac14d92b325da0e5468a846f191625745454d159832345458a4ea1853a16e45fd83991b4a0e5453994cd25da009c08186e310620cb273dc06500c2148a71dc5b923c6399a5fdc29d0b7212d46d282a71c92186473d92b319350a7614e851f0a4201445fd8ea11d2238ea750c04b25da531c45293510eca0dfa71dcbfb073229ca5eecbdd135238ea5eec2650d0a26d2134c66b0d0209a214ec2a717f60e647458bc91c962fec5ee92ed0dc60a72749c3250e11326e64d8c009ccf17049d14e49880616fc4edc9db0a45344e94e83a297f7344c2e085bf0a3e39225dacbfb0d0e2ed2724c3a3253a3e3264dcc9b0d0e35a2689c2a71d123924a8c8619083e02b46898e4b93761c5c4d34e49854e3a2495985471b892bd61128af49b8b392c7244b2b9656399c5eb8dc484cb09947b94e9195ea0aec8d14e8b84e6557a725c68b1c953a2620184889cfb177499587d29cf753340a78a9929ee101c3e9429d853a16243848a730c8e053cb29426584ca3f1a733c68b1655397e3458e0a9c971a1484e4e49a1221a1c88b4dc58d163dca689d1c50d1636c25eecaff17ba05ec0b88d2298f7344c7bb426582e239c2130c26504c2371484447d3a8821f4c3438c7a9803403460045478e9a151a71bc74d1a0a38dc71a4e3b9ad23dea71cc17102ee39aa71bcd050e9a061c6bc4e359dfe06446f84d699ad23ee26bfcd7f02da3b12706c4271a313816a7f8ec88bef19042fb4e03854a509c2fb4da18836024a6c6cd8d1b423ea26fdc17f1a4536360bb8d8c837f457c0df830a9b3b339c76f8d6582da367267fcb5d1a75334e6698d6502ea05c467f4d7d9986030a4c2cd7d130937de73c816d1a71063e0c78c8c9b633dcc738816d1a6134560c38d1502da392a66accd51b6135966b2816d1d4937d631d864b0895374631d864b08a5371e5299180973f12cc9d24937882e2e7c49b4a5394a60c122a3c5471335371614790469b7714cc2ac4db991ea460207cc0f92bcd2f3e0218bce95ff2bfc7774db5836e2152689c84b1ce92a660a78d129087210c54c95a71cc516ce2d98e669b5b34a40b68e689afb559c6be816d1d81369603c93b09b4305d46954d079a0e02926cac6652825341e17a8d069b1b05cc69a4d799a3e05b472e4d459a8a05ec8044d73a97e30126b4c1871de5099613282609ac32ee40c58cd49a17342c0ba8ed29aa705b40b88d8c99a73f946698e7a9a9f008c0ee42838c7619341414d4d8c7619341404d4982aa46549c680a49a7f00640b04d3b9a7634fc6be81771b3934fe0b9817521c134ee6a68ff902fe4052096d48301f23bf40964d138df204ac97686e327ad343e80e80ac9a07340c687816f02ee3b7a687d0e102e23b02681cff91d1a05f480a4cfb8c7e4bd267ac6392b852b666818ad919ea33ec0bf8e889a07340c0b9816f02ee343a681cd7902e205d46814cf582fa551c6a44ad99a7e551c73f49859ff23a340bc8d4c92eb184c3078ad888e71be474f95cc88df2614239846f12e926d667a8f7a935326a44da43f987f20f6a683c155252133f6333845099eb212c76f8ce782e205d46894cd582da05c467a4cd382f634ea667c17b1a99330666090ee85471a041514cc38046022ca2142458d020912660d0b9062a3d6a65eca7d08de29d2148c237052132e679190a10632413249bc937005932b65ae8fc8995332b46548eb905d240ba656cca905ce0b94749407d80fa40c25aed6112ad22d72654d0271d5e0bac8514ca3808e01140208e02906700c401a802f1a0d0c8619086bd0c9a20ca64fc187030a38b25e7c047179d326e7c581871dc92f262c492632a3110c651c846f0861063e5e48e49031e06247a54c83840207f45d64033806200cc0178cfc98e73bcc0c48fd498935a64b4389d69713000413d8b8918e6320c5498c48991b37d46468f0299230fe49264c8f9eb6061c8774c8d8322400a419c2a51065322e64590ab1e860c5c82e4c8b99163ca41898f0e99170c5418c905098f30c5418c905294e729cc63c43af8d4e0eba644c6412c49321e371856098ff2a14499852298eb010c63a4c7d831a36d2604cdc70e423d0a06cc0d9181131e67b78dd103223b825edcc0901ba2f6a63bc20d042a408a63ac045008236ea635c04d043201ea634c2e705d23c12632ce17030e36fa631c0411b95317e7c581911dc93166513871714252eee10a8bba850b2df41424c579dda061c7d94c55a2ae468a57ac04915e9314e6a286851a9930ee73886851cf129ce539818b030e36d24fac38313e930e63428f20986f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d66ce9015199e3a320c7c007031e0bbe9ce92ec831f0bbc2fa89ef18e62bd40038ad70966147c8d3818f0d0a17e45f18bef02da2fd2639c00715ae49f49598c7f096628de51b8c0d96ba063a4f7c5f505de2bd40038ad70ba611bc72545f585de056407687c5000e0bbc89586470e161ab429d839b073218e493e939d22ba1a848d48af5076e469c0b289ef110e228c10f85f51d8127be73e868519163f1c5eb8a708ec7120c2e942ef85de043c177800724fa27bc47a84b319361d8c9498bf5a25618e49448bed9352063a254c4a90d0e063a4f7c2ef000e49f4385939d22560e841d186a10d5a191c0ad83b70a76148c2e9848324b257b41bb816514e50bbe00383f924fa0564a71935b0c32171c28f82ef25be189410e860524fa1c2c9ce912b0d5a191c29d89ef132e26cc4cd9587131927be5dc8c8b14e22f5c1309107222a3d5c26e89ee97af152c53d4bb98d162ee4707909b032e42225dccaf108da0ec2177c1b124fa4d6c5da80db1b8a05ec385939d22561a8435686390c8e14ec7c692531c0a53d403d890d03fe530c1778c8b12c92bd620194a695af49f48d149db8ba6147ca5349b598e63dea31fc63f0e1523d620185c513b518fe89586af267517e66f6900b03263bea2aecb1108222d1229ad1c50d0e26d2254cbf5181a55bc78f446f9dba11bcabd81891af111be237818d031205c46cf446faaee05ecabc42ef8d0a1a2c84f8f210326384a16dca0117ae1a14639429d9b621a2c2d940078df20a7400380fb05b611bc04182ef0976055407d811d010612dc1538e7b18a2343c83e94352aba18fc29c92c12ba111be16d8007096e12ec2ae8ed485b70a7400380fb05b6020c9be82a705df16040b142db853a001c07d82db25060a9c2c0935285b71f1c00382db0b0218640aa8bed097a12ec25b846f0dc60bbc2fc84a9053a53ac00381551c9218645f684b729de25746468b5d1c9633040d38cbd1afe2b5a237c00705b6160430c815517da12f425d84b70df2341c237853485df001c0aa829d22ea0bf418082ef073d11be25e8d4885b71f1c16d8407234e399c68942db85b61c143578007053a03ec237937b012d14d62fc84a999fe392a237c007097a12ec14e80fb02aa1be408e83010bf2058c0b29517258219a216dc29d000e12b416d876902c90ec65618acb15a2561c57142db800e504414e4007800e4de414e8bb905b61d4c57a42db853a001c04186f908de14cc2dc8563054e369473d82ef2a6a12a425a937d20fa10e41fc83b1191e582413888f519d648d499e94fd0dc60b6c3218534991f1f4c64783a091eb23d41864c8f8df24e5476f8c0b8e0a1af2237cc8f053a001c0419419181616fc2e0829d29d611bc6004c8f981617042c0829d000e020c0b28163020e306cb0492c698370de41d04af5853a001c04180af1816147c2e08581053a001c60d94a115e9306e9ca933502c9302e0038c0b08064ea2607c66722f20592605cc0b000e0a7474983ff1cce148c0ad8cea98170a74153937d000d2ee629985b90b11001e14e8007177216040b294f51ac92fbe68e818519e12f0670e81851e5d06b641881fa800f06b43a98bb9053a160476495110b7e16e4a7a81650b260bbca75800697734acc0d692791b4a0a9c14e82ef29d61624b2b8533089a0ffc291815b1a2a2ee23b1c76318012ee6725895d16ba302c65e8cc08ecf3a8478d446f98362fba0d6c1ad053a49a4237476381b605b45da42ef8b8218620d6c46f0b82043c1fc85b90b02164c724829d29d653d46b28006821f101c035d1a71a25001e0698c8d1772306c09e8bef18a606b43b1876724621d0c607806b29fa0e7c112923505c60bbc0878007178101ae09e837706f20e542878c6500d6061c17782e91bf1314e6b08d0498371a2c3438c8e97df32345f78c1a9817339c605817b18a535969419285252601c43358681048e510a237ce49053a53ac15385890a664a0c30c92b3191a2ee47528ed308de1a146b24ed3a1d61c847204ea58b5e05c44d34d898d0a1a2c8414d7f8846109c3428d88991b32343428c2e9a9f19946a74ceb9afe0e7a068c0d701ba034467542df85be00b26bfd6090745163e1c6858e97bb020c1ac816092d735fc7fe429d9d4a25ac2dc85bf0b820a745ee93791da52f76a878a728ea7101c31282230ea525ae752896b0b7216fc2e08bdd05392fee0be8e391ed92f7602893791d2612e45fd42458cd609124b5cea50b7216fc2e08bdd053925064a0896a97bb11341d9800109720f1454c861d17b93b8620c85889dbf199c13686548b6716cc7b44ed598a23b4e25d844c9097212c63d817519f13b160bd817d1a55294e529907911e93a9614e91250b113a4eaae8e9297b7379c5ed8fb89cfb3eb471dce7902f234e25edc28f1f0d185e31c861681b303645ed4b9f8c8e18e407780e7173e3f625ebcbd71ee5377e7758ddf03223ec260ccaa717931c5c55a4af587420e7c074816692bb257453e429d853a306457a85b91c9212d49598e3b25da1b8c5e44e3baae639f214ecc1915ea16e415384b7053a210ca8180ad004255545394c199c762bd614e86f91c923a942e085210a3e30641d08af500965334a8792ed114a009c081805123421b8c28784ab073e4b7c30d8ec192fe26342368cac95eb0e7c57a8a729d7325fc748c46d1319) (ReplayFast.packedGroup 6 0x27da12cc67b0cc208cc9f5825924221a4c93a410f95660e1c51240a5814a1aac3218709021d0a669318298814b02941ca84b9233e481c8d182bb09cd12e605284b91d160e6429a84ed09d61c4c37c95af0d6a156471b8e4a89cf146428d82fe8973029425c87130dc2315225cc0a5073213cc29a84e709da13ac38987092b5e29ccb0489810972115229ad2a50e2513ce05284032855029605286ab0c861c24389410f89e6227a052c10f0a6a02922aacc5f1ba9043e08780a488a71f241e841899402296c0c48c7c831b30a40c68ba4814b114c28d9641014913ce3888715139502962298481014a125c25a855509e62604370871289e713cc229894114e5114e22984f389da13cc385871288a7029407c8497096a114c38684eb1f1a240c1ec44538bf217c407084528bf30624600453f841e08545d6830f203503e65ad8766814b02942ee80f90c3a1f4a07cc0a5080600041d993a91ba21202052c0a501f214d60ac85a5036503e605280f90e261b8430e84970d8a1c4c48195b702c903e605285350e26392c37080f91a6114d62d2965681f314d435a40a58bf203e465b80a509e614fa2fcc4eb014b03e465b8519275237146008f8d13b621ec0528ea5176903e607c851b1c96193c21396410bf1193e4b485358df21c4a07cc0f91c961c4c21386f90dc21ad2229c193032a397c71640f981f2146cb2040f981f2036c6e28c0102ea392a07cc51b08a6193c07c816506ee45d454040f988a6193c29a80f90976151c30b87070e25114e275845310f61ad4540c5f91c95114e4a08aff09d614d425d86b50df6114c2a345358a6a392a527c10126b11ad635a80a4820b1aec08246b58d4e1ad21d8d2e907610a1609e8284946f1bd4ad245ed827e17b2514c573264927be1c183568c17083430540b5868a02d2301c6db0c051ffe2b987fe93b7041c5ee499d842231da4ccc1511279264610b8db48cef08a4b0143bf89360efa2c3c6770b0d02fe06e80be931f0e1c55745b79fc216dc6de81871bd1260e1c9838b13d9260648181648c9f2a6c2404047808e010471e44538c7a193c22949758d4256c24a0c0e52cad240e37e931c91eb345c0bd8e4c90eb33940bd8da290970c541898f108ec70a2c6ac4753a712495a354c6ab0d523b7c8b146b58d6a1ae4683470da13e2a0488c44279b8a2ed40bd80da871f109c88a8d9b084a44121c0c38f0e1a2adc1c08a8c8e1b0e3c51442db9aa60b6a25ec4bd1302260c2bb8990897b26644ce856b131d021e4ba8086884f109c6c384231b25109e213842921fd12b631c8641054112a62548e751c72398a254c4a917f605bc7bb44a9895239fc71c8ebc89532fec7d4446fa28e4aec1b343b1a59a07fc16a830685df449424042db9a1205d4767422b98f6212c691817b1cc507860f08d451d090786685816d02e236420dec0312339063e6e381e082ab008c0de8856825b451c95d880e81f33ddc7e881891ddd021e5278adc800f001c043812d01f205540c7927f04564de4539418f825a001c04380f9031e05549bc84b7097623d44ed83b082ab04b404384b70976063c003815529c60b6c28f84a91d510b6e0aa893c81f34e7407c412d85de021c25b84ad0976001c0c78155025a11bc16d89da88df0bbc04384bb000e063c47a8ad7076328dc93e8c7e85df021c25d84b729c611340c7800711ea0e6489591a90c72191c944872302ca0bbc7e986851f8d0bbe5ae8fc91afe0ec2115c0fb26b1063e0c780070ea608ac177937908de021a115c2ef010e543c25b84bd0976001c0aa94e3127a49f428f84a901ce02b49af802300420bfc6ca811d069218743bc81d5045512a6aae912a85df021c25b84bb000e063c16dc6172255063e0038087096e0b6ca71818f05de11bea8784a885b7001c04384bd097611bc38682da88df001c04384b702aa3e3407d9175262e106669f890285df101c95985a50ec50b6e20394130c39063e2019382810f001c177818f000e021c20c846f10ea110c93e94950ea60b6c3b989b50aaa059247ac407234d21d60c78087083211bc63980e9294202c4290851f114911be043800708de1d4c20c8ad724f23032237c18f0832021c074800715ae2bd42e992b326fa0b6a20cc087031e11bc20c9379000e2cac25480830ea61694056446f90ea100c003818f010e11bc9bc84830ea612a243ac007031e021c2e992b30a7f4de42544419888623d21ffc55102c9021e043839b0732001c38586af230244ac323863924fa538c35691a9031e056430c85c70a76059420c875308960ffc8f589ef114a32b40b286850a7e21d44a0898d132e561c4d9453f8a7e30ea4f7c887187632b429fc68513de05f47d6441982b2147c7544087810e063c00386190b8e14fc041910b136a05940b08419272514fe043875317d9021e003927d29c6063ca4a80e726fa02b430c80870b8e14fc5f786051bbe2ee475c4bef831e039c9be8beda9c63e3254ccaa706da292a4f7c6851fa511be15380eb0ba5063e00386f9031e11bc97695550dc6040c38786431532190c25584b50c2d26d61bc91a888df063c237800724fa1d4c93c8557054e18640628c0c88df001c93e818f0ea649e44f7846f17da0a9c9538b5d13692fb692c85d288df27bc0c780070ea649e42378bec93df063c00394e3274a44aa2fcccd30d0e)) (q (ReplayFast.packedGroup 6 0x40c9fe4857847a215a6dac88b005a5024353810a9b5b282465c8a889a5334a47c94897912e44726d1c5590e9a13747d44d9f92962a241c18a308987130c8c68321066928ee6c490d90d0e41ea3b1c7631475367624b94db077613fa6cdcd9b027a051476d4d9ba02205047464d959d9605b48004d938dd63632313c2290c4e01dc1a547eda8121562159c68b05661fb26c8d0730dd641b26bcceb10dd63ad26a9c6eb1aa532e66bc8cb91e620c5c82b4d879b0e340233fc49707ee0ff427d86a10cfd0f161e286c5099927de4fb8b569a5f34bc737816d1ee134966928f749b1b37dc7bd4d878dda17d26c2d00f0dd640526c0c6ed1db535fe819908904aa360269fc4971a7d34a669481791cd135e665c831506263c2a6bbd1fb219931e6756817b1ad5212e6bb817b1d6d0f8663c884b1e550f461d383e129ae0f4266fc17502e2337a11cca2b047227ea67cc17f19f1359e7298e9906323ab23b1c2890ec535960a3813f1d75357e0208d5e9ac31bf4ad44d5f851a44725adcb5b14853566766817b1b092df65be8f66916b13f402788b49aaf1a8435284fe98733e64694817b1cd12c0661c8d8d1bf63db21f1c3ef07c64422378c0e516010fb63788d5e850b0a146ab911307da43f2692ce7302da34ca5bece6502da3492279c4f31f490a161f78d5882870a145be81429a8f351c77c4d5b88aa380a0a1cfed027e050c7434d5987d20fc48814d5787d60fcc8804d538426357a6a4c06300c20d2a6a3ce5502da34625d5cbab1d1e0b947564763851a37fa0aac1b702a9076611181d889e73dcc0b78e70885713cc7d640399a0e00e43b1842a942b183c3098a149a8b12fc22a4d3fa90612dc27f4a3987de50a2218c431147134f624c84ca9a27437426d8f3c9477505c70444318b2610c451d409981d2026422449cf8136273a688cd4702f63a1a58fced7201e05b46cb4b0187ee121a1fcc3f91a252bde3028d1094ef05e486e499da0e240841748ea689bb137453b8a3289bb0dc41b689c889af135c26e8f388aef0f0c2664571933a3a9a2b6c5770ae215b457b4577960215dc58f441b815e57e405843ada2ce112c20d83ad00e6458a698cf991ed605d46944d279ed63e640b88e689a0334047598fef02da35c2680cd3d02e205d46804d23a2a62b9268ed5f314c1345e59d833914f118ce36b86329a2748641ee4d11a4f2341a685cae50e222ba2586c3cd161934265a68711169532f66ab8d768c671b64319459994ca0dc44f2452d881a16641b7852c8d1f0db43688cbc8a5b1a3c2964d0796ba55b267fca2b14461c445134a7786da0dbc4e2469b8d5a1332349d5fd169518ce3668a768a5b1a64349869b0c6614b211cc9f30472289a67bc27f06fd33a686a90d309b23cd2673c711167532f6246856b197a55c21c4c36d071133965898711162d137e24686d10ad60f3490084df101a20ac375885299ab198c66a4ce393220c2a24dc49b25ad33561e286c52a55333eaad83349983184c97f4587879a161a316c2c90c5932f616486c10c671bdc3194cb7a1ee36140ba9002995b1bac37690ac949b1aac5264c9b9b5a3daa56ec2db200921060b88ec289e739e40b78f7a87130e2427988408fbb1f7489c8adc94ff310c5ef816d173524b653f892d1a9605bc688476390ca05b43b14c8f851a0a3c824499d9ace05ec84d453f933a14fc815820b20e532361b3837e98ff25047c5499380fe264a29fc2130a7d113e00083b3089d0bde6a682f704f531f6110832a949b1a8c35c86b7149931ee11081d898ef01dc037848697bb2f747b947079f6a1c1c6f145618ac207f2639c3632601315e62b8f7498bf17743628e9e97db16d45f64b8f971e08f4a1f42b38f220aca0dcc1b92cd12f165e28f74987737847d981911dd9303660680cf0196349a606cdd501aa338a600c18b1eed2fee26483fd25b52fd62008ac693fb0e344fe49f593ea37ba5f7cfb7031637925f6c5b11ee52f767d881871dd52f167d9818b1bc12f0e5e28db29777352c5e18cf6977303ec20c4bb7934e27541b78aa68d6b1ad471a8ffe95332a644d341d1868607444ab4aa98686572c4ab482190422aa41c88a668fd745bc1cf4437949627541b58aa681d703ac3f592bb086d2e9635684c695bb0e248d5493b92e225541b5893a938f24e44e38371146112e625c8adc96b70db454e4aff941226da57ac0eb26f92b769818a8889730e44544410f8972043a422c6c9108927d60c3818b1b9127b64fa89ec95af051c5dd4ab3868e0d1403d4a97952e2ba411c8a70813f25c404f89ba95370e2c1c989fa94c72524af889fa8b4f169c531423f847e00b22d3c5ab0b5e169c8034a8181f657324dccecb21620ba481a496d95122ac451187af162525865ba896d1372258252dc0a7126d289666a8df09403356c74e816d1fb5027e04f89bc93ef15245a349819a2a597419547c98f923de225cc38b09710816109820b040a40623b1c76305120a3467447638ec633ba4a0c94105120a346e949419bb60a2c7c14865976e3a6c1458daa8f934c6473b4767800210a42118b948e1b0394243470783223bba327c64f1eed1ad635a8187030a38ba35acf470316372a327ceef030e3ed22fcc00107da0f84664453580360064024804b02c65a0a28cc16114e513ce89c87dc89cf008c43244b98726) (q (ReplayFast.packedGroup 6 0x150429884430d3612d47c68b750dc61c2432186fb14e62f149e4832902561bac25f8029050a4db41ee8ca3040a0bfc7e444b58df612d4a8a8a728d371874362952c8a831504a638a72827b04f4a3b4205a11a400c6cd820528ed17fe75b90cd02e23fca223c3b30002111c15345b381e6248c08081070106139c01b85330a720ea419b940b0b0a4de417795ed0f8e24d483e8d0f0b4e1ca48b38a990927124c1c286b5108237aa079c3a9281603cca41929702a6009c07e85b325c60bbc1a545b3a8160ea4079916f252e03f4010802729060e841bf82ef2bda17fa177c3450dc61a6a079c03728160ea407982ef25c6478caf283970b2a57b437186250e123e3467a89c71f3e0bfc7d242ef8b662c541778db10d160bfe892803b070a0e1c3358a2281e700dca058585075214cc27380f325c6478caf293a3035a57b43718a9a81e70ea401b85330a6e502c2c28d05175a0e142738345068e1b8c335883121da4a4c268816101e61a9c1db82fe975b139c49a8c77188e4e8437188311537479c268496d95365782425c84b21991ebe4b6871718b2257455a87af162d0ea601b940b0746478c2ca858527464b8c1d48c190d021c1462f8d151759317e0a58dbc9833478c2ca93a30e121b8c5d64bcf8dd61bbc8594bad870a2df244bcd291f4e2b747d2444388861202224c0c72bf203121d4c39d006e502c2c295810746478c1ea93890b2e4e8cb0092e309ce14dc29985390df6091464381ff0b2a189460c80e70106442c491893d2a66112412881330e0a0ea462f8b5d112e425484c8add20e5225e1c2926e87532eb45e78b751512322c1f888970752364244bc0dd112e46dc01888649833478c9d1837f23c6165467e92da96fb2df47d94bd98dde051c8cc4b7d9f2a3ec456ec6ef19691d2e7628e6a85b72b7416d8e8302f6350a354d2db09571004264444789d612aa1f8c3f107de2f6220dc07100ea51ca0a6d1250835036607d8922806f059406c814d07360e54112803710861aa4a05403781b205341128395073603a4a0586a9088e458c011850f279e00da223c0d9029a0e541cd822528161aa407482b904e2525401bc165095215643a584470886187453980370b1213b427b84088d53520c94b8153004e03f4354834a932313741c28f9e829b053406c80ed182e4b8ca058d1516fa0e644c88165070a3e7c73681791a592df606c814d01da4b8ca05937916fa458c95d82c3004609a2600c1ad05512df60a680d901da305c971940b1a2a4de42f8839902ca0ae48ae8a5b9b5a478c2ca895d1876377c2d88a99197109be9368a8528550536a05899102ca053458a822b19360e7c06c837f0ab20e1415c826f0e9626042c491a30c3a13b45e28d8d0dde55ac5ac414d873e053406c499181b22644508c0ed0f9526461cf837f01b2520c0b284a38572468c539414d84e60dfa077cfa71eea05cc69940d982ca03640a684a301de0e5c58a940b14b61624372866b0e12192431c81650b6608ac1bf855904fe125c4c88dc916fa363493c82890d0e55ac5084a5b81b2128c0b2814d01de0e5c1c28b14926b4e8463b834a8f8f369491a453f818a29ca1c2c38512ba0e0c60c4385a5e22a22077c4a3029a03640b288432bca03bcaf685890dca502c38485a519ea3e345ba89c71f5a1bac7d38b9f0709128e0a69483252e009c07e84a32bda1aa4a0544a3829a520c94b802701fa128ca0586a9283a0e5c01081650a7e0dfa354c3450b121b9434dc831066917fea0e853fa41e030453944a3829a054c1d092e3069616243729297004e054c1a580fd29060cd4418940a891315543458dde88ab1bac7ce44398b121b8424b960724b50ea65ba8d9f0dde1bb487a438582ca368a0a6c14d06fe0e72136c6eb03831bbc7ce414d81b205940e085590e9a0534136822b18723e3c0778fc70d162dd437685a51fa509b60a681c10e9a15640b2948307460384383414d81b207043a6855902ca05341158c3925c6478c2f884890c4a14120e0d40b01b20e8c97191e30c4a07042ca93a504d907068f192e324f216540e043238d421a6a0e0c1c104db4bac38441c18cce1924382845504fe571425f84af271e0e120a6c7cb0745036606c837f1b8903660b28dc507520e5c06c85590e9a540c7da8c011bc503666e283a9072e09b413a8d8128161be40b280a9014e0364028937914e618dca79816526f229cc9e4804b0e0a57140a684a309ee0c8c0e08a5a829b0594539814d09da0d2c11493a11f1a169c5ab40d9a8160e5c6c08545088e110c21c89350e961124340940b0e0a57140b28d810c3a525406c834514e613b427b8409006d1126354870881b34ba406c81651f1a2dd438295c509a629cc0a684ed09ee0d2c1428bc5194608044b686eb1b3650a21d4cdc504da09d46c0940b02ca0e8c97180e70f8e17c460b81b326f2091468a81fd075215643a68706875304cc0308165014e1d2c2ff94310a7e0ea48f384c903820ef46da43a98df24de463a81650a8a111c2248935050a1c14ae284d3187615546ef85b1075137161ce81cd074114162828dc516e936064cc92091332520ca0581651b0209b46e99297004e5484a4a8a72870b1b841c288669ba726641d14d8193320e826bccd790dde36026e4d2df078a18726a7d4a904f62e3c0608d4f224136f6095812f004e) (ReplayFast.packedGroup 6 0xe40b28e9f0e0a00a201cc6f902ca573429b8c0a80531bec8b840178752005c014803906520de43bb937906b6039c1cc8c170912060a1adc0290072502c1bc801726a20ca43bb835b0746081494e8f8d03050d6e014803928160de400b935126aa4de41ad80aa86530ca41d4c01700524d3ca0543298052502c1bc801700724de49aa9351065202ac1cc835b926600841acc12914e50ca6014803906f2502c00b935126f20ca44cc80e70be2479c2374329874657b48b18021254229ca156d35f0162557cb244017805200e400b910b055a17ec1709334855b00a401c801722160de449e81592c02479c9634017855a00e4041802919d657b46a4937d20fa0de499a9415020e00b400b8162855b00e4041802926f24efc16c95290ee641f4aac8ceb00e601c4a058245267a1b8c94e86390c8e43b40b185fb268e0eb40f584d1054e16dca0d85a716b21fdc1568b5326922c245929481079a40e217fc7732bea41f20a7c14f062a0c4c771414f9dd20c5c7c14039829e520c01c802905fe28440a887cb023a590407082e11bbe15541b386530d16060ca8c89f70e0d0bfe0a79483007200a4a058a7326aa1122137d5ed233d053e13792e3007200a40a791db06c64b848a3963907390b0667a827b19f646e40ee414f84de4b8c8f1803900520e64a058625029e060c2ca8f8c829f00e4014935126aa478c0a786490c8e16541b3954d274a4d6c170854725a21c1a0a7d1e3029e1c22137c039005208ac0c1940b162a4d549a88c59071a2572134d493170630d40bc8bc684c3333c1974039807207f632186ab0e12502a0f0d447149900e6014803903c214cc0fe826925c6478cb0094f524a636ec137826101da228c0d982c112664f442c642c184824cd49ba86bb078909be9718157069659048ee85890bee12fc47e42698582503a130c039073907f6014803903c214cc0fe94f51b760984137826885834d4c170929484df0894102834b281646f4499929d048249e49ba426980720e7a130d4f523ba0b649bd810104f2502a0fec0390741078601c802903c2580497181fd01da17c4a0591bd0586479c99a41fd80524b8c1ce940b02ae53f41a541e180721fac56c403980520d6401c91e303fa14cc6dd859503c107f601c938900720e5c1cc92e323c65804014835906f20da4a0593d10c4a07f41308269274e132438483b3274a466c3a694011a7a165c362832f0ac209bc4ae8c5916ba0e346ac426f9512322c2d5843113a62d444a585a884d3141483790bb00764302130d1e30b2907f697191e329d64e8c2758585014a15844fb82611445053e37086a10d5a4e8c2654039807245d40a780fb26a645bca7a802906b60de403a83a303fa24ca077c96b17c61c84617816d19e100e60a7802901de36ec1ac803903c3502c2c486e1092e219c6a287088073053ca7a802906f203bc6dd8cd528a2110421a8d610b1a16249d091ed10aa09bc30e8029030600e462c40ef8052053ca7a835b06f209a40f082c1072a340456e92851a0a03bc0a6818b29d6344480742c1a81634141d18cd32a42556c34589f714020a245114269a8163414a2880ef029a062ca75810103d649b413786e119a61c249d08481051a185c62c913116ea27dc6c2414f8a6609a4a41917522de504403b83a318ee4a142d38b590746469c0a789f505822b743758bc11fe10b064fa87210dde3862134c02902ba14cc1bc940b0b0a07ac0a6928525064a4c1d1866b2bd907aeb2891df02560e8c3358932829f32b465b414d81de34140c5819111ea1ad2077ca2519be21d201dc68703d500de3968c9c805300ec160814f006e09a40a6802914222c0425b84dd224a12040778a3d1f490bbe14286ef21510b060a7803b22de58041cf42858dda1bac852426980520b0413482b9050903be5f680ee850b00ec3e594830a7d09a601d802905821f2c3f5814f86fe053c014803b0732520c251414f805200ec1ec941122ea01bc03a8077022a0e641ca9483090e169c5ac940b1a2a1894079c385195a38cc5de9002807700a401d92e301da053c9bc80f322c64aec161802303fb09a4a0540f3807600a40768c1701e6053c9bc85f107320e6c97182b9281634540fe8a5a829f03cc01d802901da305c1cc839b25c6053ca058d151321053e014803b07360e6407980ed0be2305c97191e30572502c68a859505de225a079c03b005203b460b839907364b8c079877304e20ae4a058d150f5e0e1454c8a57149503ce1ec803b005203b460b839907364b8c079940b1a2a0e1426e884a81e700a401d839901da305c1cd92e30572502c68a87af070a2a64425403b806e03cc0a78285224a00ea177c7af153100ee254844309e64de401d843106da37647b6818b1f3d0a16014803701e6053c3b982b91246040408384e70a66502c13c83850f5e2a642ff427985de26020a7c8430a662b62079c029006e0dfc1ca827305720afc0798c9b162a502c8d183850b0a1b8c5398dbd029e31dc6928add1b6103ce29984e71a0a502c1c285850dc620c44c084d129d6479a014c0f307520734014916f006e4494a419297004e054c20d834b01fa0bbca054029875200a401b940b0b0a500c07993790b6629ca102c07700f20d2a014d209281603cc01b937904a21b8c2c283a9068e0d142d983a10e1209d413c86470c86)))) (q (q (ReplayFast.packedGroup 6 0x32aa006c0c50d721774069800d0146520c1328bb10215083e2ee849313c5025e6528701192d003606980c50c9a1ae400695330aa6025a006c0c50b7a1adc35584ff01a600341328151041d09962ab935e841f00041d985dd0bbe187408588a507ba1022085c64d0c76527425140d3818a003e1cb83990945003635b86ab09fe190c387889f0d72177c085800d07ba2b040078afa818b083c06980a3261a0314a41841b2d1e03ca062c5d5041e034c19e80a3261a3534141949b018a4efc1ec420f867a113c06985930002028c21e83e92d1e083cb2c89ab08e633445ce8c5d04b61094497420f887a5a3c15382652cb200041c2847302e62e545ce8b85041e166a239c44f00020ecc2ee968b0926329c0438ada87d30a9c00483e9000200d4355864d0d7218ec2f08283293645f402284b52cb251b423989ab098748a466b44b5808a0a9c00483e9000200d4132965928da11cc914443d854e00241f48001006a19342ee863b0502128c30e949b0fa60e145c4843d12b612c443f855e8963177430e826502e600ec5ce44a98e2226ea19ec0d3014617742f0833d29064c3420d936501e5106ea41834309450cf606980a3286a0cf4b2c85dd0bc24d9400083b30d56190c384889f13c6341c6b49698867b193431d84a3293609f49e7968281a7164c2ea841b014612a41ca835909620cf406984b5129a0f6225ad66b28ae5a9c02283e9000200d42ee861d28da48fc5ba922919961a1466b44b18836028c2548395018a59ac2c985dd0c3a51b425840c58c961934009930d0126038cb3680c48963177430e835907d2000401a800928ae5a9c022923f2452307a254c64d0d7218ec251835ba9360beca77835a8837028c2ab841a8947177430e87d32cbd106e35586430d6e1ac42ee8e8b2a0618743e98b7528da0bec0a989a528fe106c26195ec84ff19342ee863b04fe59fc4eb4493800231342f28ca688e711cc10a820918c111ce64a820718dd09d62ee85e104ea0c040ef444b979a2f845ef86870ad9110666e8c431902331c5e88bde870b0a0c00085dd070910f600085dd171a31345488ca68873000c61880d5170510d600083b30c761784110931e866f0cdcb3e820b18950a9e63382a686b30d645168c3e87d300041f483eb199510c66588c04883f00041d996670bca05d45c243f199b233342d08c4087ab00041d980fb096e37d4a1943a984460c1a1c2cc2d186a2e0c5498c4484cb099461f435b86ce33da1acc147028a30ca19bd67d18e10bd662d8701189d003e007857d177d0a9e61f813b17c90116022804317d109965cb8173194107fe9c38c04829f255cad9832a829305949bd919281e70d0c4ab40eb96b223b430488ee81b302641d040c9951217840ff844717e102660fe80eb0053005c014839701320324364940b0dc203cc06c82f5266d03ce0a5924681b349b400b83770b0a059437087090d9210e42f880a5173e111c4fb85591f690326372884509ea463a04cc0290732005ca05809901c24b8c60b877926b656fc3408cc2813300a4a0583970732005c1bb92e3048a02640648c5f0dc64d72064d2e3048a18648f180170ef218942ca8f8d088e2df204cc02928160e6497182450c32478c1cb801706ee1b241ec859709ce56043bc81f907ba0264180843b0f9603243128c83070a1ebc1d68b59191632b41f890371e9643d45e590e88133059430c8d3c807313e427a8768805303ac00b86c901320bd401c84b10d7a12dc06c802905f60d6c1bb896928161d9443387051dc2195422080f28073005c04c82fb074600a401c896928161de421a8d31075a29cc0a4814e81b30364075c6f928150366014801701320bec1bb80d9002e25a407584b728161de424080f3870a315c5ee8add1f2903ae4b480eb0e9a193a075c9692a32107c9038a7281b3005c21880988053026400b8377022a0c0417a82fb06b600e436480d907b2139c0b2887b0a6e25a435e940b005216143b28705074603ac76a826501e610f495840eb874621ec4b484e7090219a4075826501e703cc2d38b5884cb089c2d29673272d03ae25d92b30c3502ae1c6838714cd026601c83a9279e005c1bb940b0df203ac1ec82651d1603a4055809900421a04161893317f20b441ac4265802e0ddc07583d9075200e4a0586f9279e112a075d40b0df200e41d493cf054e0e54b0480ab1a4e008453994cd178a2b7413280eb27521a0454242a7a8161be41d48039279e11cca0583a900724f3c1ad801706ee0da4364907d2ab2248c4ed958102ca01cc08080290b0a1de4a1382a707aa33ac2d38337092511ce00b844b8d9211261d1863714e5110e15d8c008753005c1bb844307b20ea2223d2e715110ea6a058b1507520e141a182d119c62eca221cd050456005c1bb81650a6e502c3b28384875b2574544435b8c921944320801706b653b4218835b0ca2190432494ed002e1b241d6863707450eb601c835b075a10d69e78a72875b00e41ad92bb0c92194432095a301d6194c00b83770d920f644ed81650896111c69e435b8ca619243288641002e0ddc1ad8969075a10d49d68a72886b005c1ad843185f60e8a1d6c6490ca21904540435b802e0ddca05835b07b219241d4cb150e121b8c1c2435b8c92190400b86c9045611cc37183851a090ca644584ca80730df400b40298df2) (ReplayFast.packedGroup 6 0x31140629435010210c44d540818192596462289ab00020ecc0649659188a031400280a31ba209d49b1800f1bea000c62880a5286a481406980810bba15245a140d3819259646228003192503260648003010216bc64940c9800a00041d980a31ba20314a1a96591855031600280508147001400180810146014400083b30c961adc35885dd0192034c5c18429018a21ac2a481e102fe30d404c83010a764d8c56640d3800a000c04080a300a203242d780d281d305dc0ba8b8d01322e6a069c003000a000432586b70d62177406289a10852152c0f08177171a0c0404c841f0a762cfa051c0810006001402880a3188a0014478800101922e7421485af12ed03260029435240a151a051c00301462dc49dc40a38102000c05196591889028e00280012cb223c466884230b5a25da040c00500020ecc02880811ba250d46114081801e000c04080d30192028a069c403275d028e0028081001e596466d80030146034c0388e8881a7001402885dd0c7617842ef81dd03b6046418088d68193001457a8c228147001400083b32cce09fa040c005001e01440028ccd2cb2336c62080030002177406483f1010211ac2128b9907aa028c1994081800a020466d40c9800a324c66d40c596b21774569860915a9028e00280991961024e2ee88c31182182445f4003acb2024c0078003014616fc28b8af70c861aac387889f0c961adc002853b243a3372051c6430d5616fc387889f080600046858429124e17746838b9c8127190c00780030d5616fc043c70f113e001466c8701195d000e00785df022e5964022800500020ecc6fa8003188a30f421180818bba021c56d891f15bd000e00285d300065964022800500020ecc6fa800f0d6e17742ef86a30a2e24340498081012f108c051408180020ecca5280051bea141c2c98d0b113e001c55f8081159e2b7c3f08ac88127001400083b31bea17742c09205012e227c1ea80930ece021a051cd0719a1020600085dd0846020456d8adf0fd2247c3e193b51991025e0028001076637d490283d50ece2b92040c42308f501162ee861d000a341c66d400f82220016002805f00c2003c3e28045000a1aac32187090d11011600780050d56190c2de870f17ce0112007c0050102003c009d44d009e013402586ab0d6e17749f38e7b1582239446e88df11c218242cf8b62801f025c0028019001e158c0094097910e0012009c081000a018402f806300ca193435c80991ae60d7c2998168801f0204002944d0026026404b84b7001e0e8204bd44d009e012c2ee8cbb28ba237407588a6810300142a88534808b32eca26804f0096177447188f711fe247c45340139c9626ac4d194651889003e35c85dd0bc2005c13493650619001600281fc801b026472589b6800b003400780050c861aac2dd870f113e171459185511311003e006800f0c861aac2dd870f113e17142e48593000200d41d9864d0bba18ec30e80130872011414083a529362e24624820f12b612c46838cd7173a0fac0a28257111a157a022c5c50c861aac2dd870f0bba187444f80450aa62c8c4c440458bba18742e285c90b76004c32186ab0e1e0114a3683590872227c2c98001006a0204180833713c6342c683891b076a130a040c6ab290634fc1848ac11675011632686b90c760d6a009c64d0c761ddc009827d29360e92009c7770ac60204437837d29060622007c00d0b8a028a006c00d096e003c00680450025024e227800119a22e742128d0a808b190cb4886ab079216e42e3889f008a26ac66e87011965004e00786ab0c8600341e485b90b8e227c009804594fe1c045e940138bba18743e989b6801f003425b800d001e1aac32183c9113e1ae42ee85e100264d941868045190a3472022c00d0d56190c1e4800f002617742f093650d720c34b4880e90b72171c1128167246a1474355804509d21dcc15c90ec808b1aac35b86b90d46150c0ff89ab097a3372009c00f001a171c355864307920e942ee861d0fa6227c32686b9002610d4186820f15fe0d948ee82fe8027003400785c70d56190c1e4863b074a056c2ee861d0fa6227c2dc864d0bc2177c13e943b04420b8c1a1941d00262af4274804501264df403985170aa215b41eb84410896310c0b78ca481271774321861d07a609443e980010766529435583c9113e16e42e380350aa602a4a7b83bb0a3a2c3c2b68c43027a3202009c64d0d720d940ff8960801f003425b864d0d72003cb35960904e60e541858c8c801f00342e383a3001a59643e986430d560f24326800f279e0a9400985572a51004e32686b906ce043c60a400f86fa0de400784e9002657b42ab937c8027190c355864d068a43b415295030aa60592007c00d2cb21f4c32186ab0792227c2dc86b70d721a8c2a185170ada309a006c64d001a003c06980a30aa2004c98691dd02c9004ea4180130d56192c32686b901264c341a1841b10e20cb2007c0c50146003c04b80fb2c0215440a44097818a16f400680a3001e1adc35584ff0c861c3c44f864d0d72177c1b280c902165a3c1cd832f060e025c26e89bb08ee51b4aa08ac0812f190c355870f012e227a085c6430d561c3c44f85dd09461874a4d8b890fa611cc17a825313b90326326800f0d720d9435586430e1e17746a682832936515c15c861d019251b41c08cb30d0a)) (q (ReplayFast.packedGroup 6 0x3b241eb41fd8a8a0892058c57501624efc1048711166e27742468d22816315d4133872510c2202c3cd85250c6607f497e80b0844b034c2ba822515ca2a242068a9e844b15d40f5885b239a14ac2068d0a84132ba459d8a9513c107f631981eb1512297c59b8b7507222c1a0f5c66f0e22454454541d195da01ac234854516ee07ac58d418d831a301a035c55700d506ae1c681378672243a093ca271446287c80981d0820b0f3451440ef824e22d2069c66f0cea2daa035c13701a604140358551076615144bf899b132e26340778528826f01ac08540ef901a1f6421689b680d707f403580d38b061752035c5d5020a07f4035800107b212fc26086f901a6540c53982090c6e3a2c1cf40d3a2ce034c6978b1701932dbc1e68b3a80d7000408284bf095e07f499c810503fa130403591df0192566c60d9528819313042a8818301de03245908b4b044a2b42077c2d306ee4bf4132951d01dd034e69281370dde100494e8c9a80d7034c09b840100d504de09b81ab16e9034ea8180d284d3110c8dd40ef930a060c34280ee84cb2764898420980021122058d5eb0162587c242964483fb04142ea81fd0ab615440b283b30a8a16441328d0b19ca08242058269168d08263888209169509965768b77169a2c6c1328807085907f62ea81830aa215140fe8d0885632d242b78b38854f0ddc3b5402b8d3a00aa14ec18b1e4904ae70b8e01062e370a057d529015d02c65818ac3140e10349899148815f540c05780b103120084037812a853315ec5774285956a0dbc4f042838a5620f42068aca84ff2f3c65690f484f30a1417790de81a7034c5394275858e163a139d29701fa0d82137d62316e504162a8810516ea2d1c4db8ae5081a09a45bb85d5081a15142ad8583030614ac5898b371562203424686d10d1e297c1378b610d8e27743308233146e2daa137c5d90d7e197440f91cf03c2288a134c5450aea14ac392886108662ac40c185d4820b1544082899b1376042c4bf840d0baa156c2c1898d1d72265c2c589b283a31b3c0e842678a525914295840d157509962ad96450a56103456241058aa217540828b4b04ce160c13242678aa204145a58ad10baa089459042658e222d32112c55b160611b4205858b168904162ea855b0aa2164c2a2810509a6160c0fe816504121c444928aed12522c6c32c846d0ce259147e28fbb1ee6203437583eb0346069491e87e3102e1a3428694290a221ff410583a70f82270c1dc420980022ad45bc8ae9162e486c1c5840d08da4c2c1588c1d15160f9c53041fd83fa1c445768b1b08da07aeb22880d0fb21f8c8df92ef03d627920fecb7915d22c5c90d846d101a1f643f191bf25de27840f5d31519fd04162ea85510a8a16440f581650ab60824082866b044a591440687e3105607f4aff8ae3143e11b4977422594062bec54e8ac31622281c29486590bb608dc4a24105ac5a0894b228265020a29e455083831f610996405879b2c5a123426f8aaf150e0b2cac4812107061ba418e422595f62a7453a848d0a525624373873883fb04149778a0a83d71644a6e81fd03d603262ad85450192089410441eba77e0b640f5935081931514b22880d0fc6202c2ad820904ca543c8ef812f026e032403b91a684cb58b43cd84110ce209940828a79148a345c23182c70e4229bc60942658dea123426f8a8714b22b8c090873508da2fda112c6f515f6290c588848d0a521b4436085db101a202c424873510560b1453a96310dc658749a842098dea2cec5748b1716de14a432c840d0db608220f5c279020207aa107c26f25050826586880c83ff1b6c58641fda6e60ddc0a4961683c319ac54441db978655e2071c00101c60a620e8c66d2ba506e604493d28357364c6924167931e28820adc6ff130504f6864845b1c3d04de7c6813708563a2c6c641378d0a3e342798e8b1b61045e575846d1631044653a8a4306722c5a085c9b7095226f2082cacb08da2bea075cbef1ef103260c1829d2a06034c06440e99b2a360a069c12f0ef604c2064cb2b030500de0708036806b01e401a40098d5a0022062c4030cfd029616593f681471ab4082409786fa0742049c2670371021e52991808103086c190405185a62422022c1a118a500fe1cc8bb0806f01344c3403580c6254a015c6db0fe9004e1f28876801f00ac1df4009894e1292002c38b1651000e1bc89ea8003000c00780090f9e00140048003008a014400780010766192c35b8df50a8e14ec30c89990b0a1d9c685889e80130024001800500020ecc6fa85cb001d0026004800300021aac32185dd001e17042e596590e1e227c04b8d0a8013003c00186ab0c861704043400381020134027944d00062d8c48340038102177401f800310f2220c304887c80070204026944d00020ecc00280030d62293473d84d3006a00fc2ee80eb012637441e9842100960024009804f02ee06ac04c80368127017c027804d0032000404980ad0a9a10a45c38b930bfa21f201fc08100960024a26804f009a001400083b31806332409b803f084237441e9872c807f020400186b1000a293473d84d3006a004c2ad944d00be006400080ad173a03a42148872806b513402785f900960024026803f000a000401a8bfd18da331466d813704120e9c2fe84530e3d020600280010766028c6e880c92cb2) (q (ReplayFast.packedGroup 6 0x6cc024804b0036006428c401d838a000c2c0801d0032006c0b184ae803b000c00f801d0afe239a00ec1c50032006c0b1801f0006170c02f806117e6232446d801d0392013c9a7401d80be000c0308bf30b86068445b87ff112219ac00e83831155007e00185c30b82006c00c80490096018c03284d3003e058c2c8804d0c4a24740b38f8d0736377c61d86850381059e00185c102d2234a027c04900960e6423d8489113101362698003003e164400c88870036058c2de85c100be0184024804b269e30ecb0b9147072e04748b18c390dde247200fc0030b020712001c16700ca017c24181890352076c45d8019110e02b400f804d0036012402584c3009e3bc46e68f131a420584147809b111e22245368002809f007c027804903224f1a0edc01f009e01240259069087a136c71f8191098506a60c4806500be059c241804f0096007c27e8049117a2324471843d08da390c0c88ffa8313013c025801f09fa239c2bc88d882cf013c025801f09fa49fc0b381890ade15e44654189919215cc46d41678096012400c801b24fe058c7788de503223eda00fc16724fe018402f801b003201240258163031206840d9801f0389059e443806100be006c00c80ad118e059c0d985cb0b8e076c0b1843304ce06a457084bb071d10ce00c801b03b6058c0b3806100be06cc0d0801fa4fa18fc2198517000e007a0edc16700c2017c0d98a05038b2f9c4894167803600640258049031205841a6925300be013c0328483038a0bfc3a7800711c6234c2b4816711610716032805f0906135c4638019015a076c25b84bb04ce24ac0e2838e83b7006c00c804b009206240b0834d24a6017c05681db17ce15a226bc04b00920624929806100ca148c3a78688803f238c44c801f11a5076e443804900962eec0ed816d1be511ee0268049009611ea261c04f009612c68738f4909b643ca0b5c89311321c5c44d416991fe013c00d80190b06160447188eb02d60f34ac386eb1f7d007e05d804f0092244200ec0690036006400e801f0096018c032862502d2234444788cf11922354335860f1f2222a20b4c06300ca1894030805f009e012402584b109ae130c7a08e2b03263ebc7fd858102d1130e2fe84c289af01a400d801900962254470866b24fa22bc2c0812102d63ba2261ce3308b243ba25fd0e50d0a43a225ac68328090bfe37184b48393072453682fe8963013c0268049096112d616c92548963380482d845920b9099e28b8266895f01240258a7285bf17342e896010891041e08382df02c112a62be8ce4894f15f42b98b4c894b339458d44a392722ac2249c37d260e1b1c94783492261121692e83870fbe44dc8d5441b8af2162a063c0c70e6d0f9e3af819e879313f46ab919b255509266178c9f1811059e090843c825301cc03b80790251056e0ad83c881870f9c1c983870836059a046c08d0492030a23bcf791f5605bc0b98e771a6e0c3423b447b9282155223bd379031111ce2a5852c88d718c4a06445b82024b42229c6a11749113e1f781470e55112e13d8cf519f62e3a202c405158d112624b8bfa888706cc2a9816302ca041c96344418452220221ec65f1b9910e60d881af00f510d62ba8198886723a446788950ffe2aba035c06b0bad10c679b8e0d1e7504a60948d9c885b04841c2442b89ba24ea214c56f0e81108e2b984112661107e01c85d087d308641f4441b8c1e181c55543d58b7a0f521dfc6c911fa0efa133c04b24c104c61338130877f0ddc8ee42d18ef21b8c99e95c905a20d0ca878ce2820704c408183be881b468418687788813005c9ce408da5860234063440383d218048da883a87e3183cac340538b02495c0298551177234f21f5c28b20ad053e1a1814e87d34b344be43e787ce247c50d861314390f9e50c8a15142d08fe121823e87af01c495343d58b7200e21e9c79b07090ac62b682b0879327f44f643c78d4e0cb2058cafd016215d457e43bfa61a500c8c043b98716584a12cc36b04b10ed6236842d0fb61a32149c0bb0f0a1f8c977868b05250e16369934083a31c743fe8058811b02340e84381a29208bc8974299817615e472386ef1c3506367e18ef109b63f32097cce909ae344a01cc55100d600e42ab85bb24fa49649f08069273a06340b2812e831b44ac31c870b0d5a1a849f09317136a18fca6e8ec922ea13341fe89192a7e0f1a097c12f031100e60c680390aa21a4a141c6db0b0d063601c8551169903ae1c9898a81cb21648e140b18afa0a6201cc10b0aae00e4058806b0b76151407584970a4a059414186e523d213ec1fb8483124e03942ba818d061a1f22141ca970aea10342958ce50e4a19ec430915103d62a22075c52502ca11a4292921d050620343f18d0b19ca103433d8463016603aa1b3cfcd0dde3e6a01cc0b10a4a01ac2dd8165163615cc7e68b790dde1bac7cd86771fa90006000803880530004014435b800257321acc00112050cf60009514866f000460743338002568a124c00104910c860008b30861b00044b4430980020f9a0f7c00103dd0c0e000918885ff00048f642f580021da2177c001266d099e00093d684cb0004996422580020c0a104c001228507f6000912083a3000432a40c580021af2058c06b0b76074429284690a8a15d4058849703fa593c9df86e50eee34fc27d87c9018a) (ReplayFast.packedGroup 6 0x2fc02783c10a3e11f401fc44d16fe00fa05fc4dd24f2155cade80c324b202fa061c09506d206c430e8f8d2b7a0b0c4a386af017e3154a4a802302fe34b40618d38817f025414280bf13f62abc3078bda817f0dbc57b8bdb13810256558836f13b9022e2c182f4810f4c8415a4023a6f2021c10b8023017e03840a887cb01ae30941868fb5012a048c012802101160474132935b05421a0425c81391f8e170c2e58b051fa213f405841398d163e3a091d5bf042d043634584b8817f021c10b80231f0a03843e58c25061a3bbc69a839b021a048c09c80bf01bf0084adf40bf840e0e647d4859302a20474171833b0f4a1db45568f7f043e10cc1ef851f1f961bbca65402381c20544612830d017e0e6414d80c1004600845d3814f023902fe07087cb184a0c347778d35017e3f2c2e08fd1032a3ed205fc02f184a0c3477780e102a21f2c7c780d504463f1c2c98043027602fc5638bf507f63ef47e08425074e037a05fcfc71f1e3f4c05f828726b5088e2c980430b86172c2028fd11f963f4c09d84d91aa5085e0438c25061a193a0f8c6ef23e601620b7d06102470f847a38317215d04361cd8f9881af03843e592630a01025607081512c2e047401082e126960302043c0871cea34d40bc8fa9006208ac0708399072e3e3c61c8fb5012a035c7e984070955035e11580e11a6a39d4018808702f23ea41cc8f8f072e30e47da809500f2035c777813f01aa1a1c3769199050e0a2401b8f84812b04fc10880d5003204347bf860b04aa1e8c3d487750f1e13bc15b8f850d0e0252086c21704463e147e982890d0e1bb48cc40d79f6a010c06b819515c1035e73a822b1a6a05e47d48397187204fc1cc8f8f01aa035c018802f077a17047e383c51f95035e04381f10455021e73a8d3502f23ea4018822b0266052c0ab8eef1872010c07b80d702461d440868399010e3e3a086c10d045605647e583ef07ca3f1c3788fc0821b06bc11540d7845605647e5814b1dde01dc26984db169e3f0204acac71fa500c60188de3019605ba018c10d012a05e47d4822b01c20e5c0188c391f6a06cc18a814b1ddd00c60868095062208ac0188fcb090205e47d48399072e3e3c61c8fb501aa1bbc18a839107da3bbc9ae8069124100c62c9810d012a05e47d4822b0062172c2e08fc715c20e641cb80d71f1e30e47da868b027e08440ca8eef26ba13c423c8fc082df0c4408680950456378c0b7850d1f96170457081971f6914360868095062205bc6f18041045612041f6c1410b26043404a81791f5208ac0188399072e06c40d78f8f18723ed410886ef07da0c4cace8fd31f0a2fd47de416f9bc608ac97191e31f6a1c1c0cb935d11f23f440b784ed1f8e16c47e5448189a60c44090935d1ddd0f16108844f0dde2cba1dec5c323c61c32184c5c92c810bde193915e85eb1b848f442ef843e012a16ac6ef0c21017e113805e84773b2c72b81931b5507268678f310326387a0bece8102e205f47f9418ba162064c70b41739f6e376c0c98ee882df007c4d3801701324c148d0882081573dac0c58dd6810f08444bc40299f5234d40bc8e74803f269c37c86e1003e0a1c24b95af010e4a9400b809906120bd417782d505ae02ac7cf8bb702e639b40be817902de3ed46968f6f292a073401441739f3e0c340e48f6f14e605cca4a8d2c839328444cc82f6810f1b8424b816505ea005c9524029892e1b2497191e300521564043851b192212ccb20823b0bee3682043c6c9099a0f141de8086805307243f684ca803f1b8400f89a714262a9c93d92fd002d007e3708a1324f61a044d3834d0dc21be42c281650052005c2068a7d05de0e0c16b82d51f3e2edc00f8481147a3ec2282d2fd06ee58ec8d084ff92620992279c66f0ce22c6a20dc10b137613cc4c6840b1d221c5c4d38583083513ce725898d081619c4748939d24fa2524034841b1362258c4ca81e909d7163c0908579079a00aa20dc9b30836265a274c6070b0d0b9672982e51c9d0b7e2a8857f232e53fc16f44df8b9200e226bc56f281904c609892ed261a4e9a261d191065912be6cc8a771db112862a2883d256e2b2a0c6c56f0319127609083391e511266a4191e8890f3ed48fe8f6e88f742fc83383171ebd10f635386a1065d10e610b8c7c84cb0d0cae4832b0dca543a083c06905a1031637195c880bb1eec02e40918df653fc29e8723093203140488002803f007c13240e381c60aa2001c003020d10ce0018438877f000c1df44178006200211fc003047d0ca60018aa481cb000c07242ff80062e42147c0030651099e0018ab28493000c6dc40878006021a11dc003126d076e001894e83a7000c0e941c980064f8a0e2c0030939070600186208353000c4d74051800601420c4c003120905ae001823a82d3000c4804009800600220b3c00311f5036600194d880f7000c2504065800623ca031c0031189018600188b880bf000c8e5404f800622ca026c0031149012e00188a28093000c450402d8006227200fc003082d0076001888a8037000c016401980f6000e02f8065003a121c00c81c503920184443805f003a06cc001806300360b0c06c401b8032071417f81c900c2017c00e81b30092012c1248a73266a494c00d82c50e9e1ad40b585ab11ba2334477858f1159006e001853324a50066030805f003a))))) (q (q (q (ReplayFast.packedGroup 6 0x13740e482238522428486880e38dda298204bc6a50d661aec356849706420cba01bc4330a3e0adc01f81af073600dc04b83d5076e4e9c6de843c812f0b0c1cc81730476012c01f81af07360b540b284e70b2e1544111843d012100de07184330a3e0adc1cc81730476012c01f839b05ae1334264843d07aa15440b28037012d0b5e219851f05860e640b9823b009600fc1e082df02ca0b560e4818f1f3d038e219851f056e06bc076839b065609b416a83f505ae0edc1ea80e30dca13ea071c23b0aa205941ea839902e6012c01f80ed280e2dec07142d7892e028a16ac4cd24b6028a079c2b7009600fc1cd821f01e610cc28f893104da0cb435d8577271d0b0e0b9810a856f012c01f81af0736520c08e80b505e60caa148cbab14ad05ce01f81af07361be403486e302e6086405a826d064105ce371817284db1a841e341c9839233fa11dc03f035e0e641cd950505b20d84b1c95bd098602d2111d1912a8508063a58fa883930e1c1c98ab8831f2bfcaf0871114c20db455a417380d236f468a413b80520f549ce8097812e3e7c7db84a92bc103ce025803f035e0e64076839b0dca1b8c498832b2322501c8ed802716f6143c13880e307aa042c014c0291d8a33e43a540e3812e3e7c7db8aff2bc215ec673409792da3eac0cb8dd88127072411d81791b0633bc0c98d1a80c303cc0b9404da61a1f34968404b8d9200fc1cc839b0126025c08c80e3261a013402583d50b82170c95892ab16fe114c0a4836101e6164462a87090e0e3e5461d955d05a9012e071804d07360e64030851f00960bbc4a393e905a61c2c04f406181c601341cd83990126025c98681190d9200fc03092b116fe114c2e68149128e0d84385843301e60fdc09d406181c601341cd83990126025c9868119007e15440a4961701e6018209dc4fd097a12c44cb40f3929224fc1c6895881c70e6c1cc8093012e00fc27f80f2809b0e6c1cc8093012e046402685510292585c2e483d5261a00fc07680e30d5e251c16186c72346187408b40bf96ea02fc544411782e6377c22386851faa379c0c98ef281c70e6c1cc8093012e046402685510292585c1ea930d007e1c2c0ad8061a6b605ca026c04d07360e640498097261a00fc1f481190d924ac49558b7f098e114c0a48307128e01842198a8529d209c400e80e302b64d6c2c8817281c73154384864720ed030e0ad8f9e809b0e6c1cc8093012e4c3408c81af01da147c02a804b0b820134177894727d20b4c3858419022e065204bc6c923021aec1d785c70999024e1cc82e3007e06bc2c980ed0736017c049804d25820f7c28f80971482460418286af05ae479c13892d107aa15443858165021634a40ca815b1c763ecc37682152995025e07681af00be0e6c049804d0a3e0ff41e092c1260e0afc1d98399007e0aac260809707d24c3406180e3017e2592071c94916ea26b44b78963136224fc1484097812e07e413240c38b9a0e6c01f839905560fa49868095812a02fc544860d0e222a3c5388a8313e6160453a88290ce62f5c1da40bf991602fc3428447195902fe23d8bcf0dde415418c8f2e812b2dd45458c8b0d0a2ad45b795dd144d024e07681af00be0e64171803f0b260e6c04984c10976038c2198c6b0402251c13286af05a64c340c78095197209e44f88a69070e432c85090d107e6532a04ac39b012a0a1409d8c550e1616040b280bf0185063e1cc8433128e0b4c35782e312ce10cc100839b0b26042c0348c550e1616044db83db0b86059425f8f9518760f945e794ca81c700fc54240c38e0e30ec136861081270e641cd8305186e063c1e18432807f024c01f810a812706bc027851f01861b2415c82bb073203b41cd86f90d02455c93e81070d5a4fa41ea816b098e457c1e186690126038a01fc1af009e147c1cc80c32a460f7c15c82bb0b2603b41cd803f07aa17242ab855126be059408b82b7044605944ef8ae7013634aa15bc1651a563e9c7d28f93028e1a1437785151f5a1ff402f88810f823e847d184250989088e7cf87011f5500fe1cc80c32a460ae401f8117850a04ec04a403f835e013c28f83990186548c36482e307be164c076839b007e429c86d8fa90dde532c0b282152562017c870403f873206bc027851f01860ae415d839b0446187413c8b75022e11f41e0803e822f371ca9186c90c221bec89d92b1061a51645548b5d21a243641dc81168447147c36483c326e64ac49558149280e16440ca413b8e225a52061c3990276088cb00948301860ad61ea8194818706bc111811d01fe03b4061805f038a0a8626386c50c39088e09d80ed057606bc061806500be07141cc839b099206bc44083d5042e3eac7c98fa51f4e3e847d18d65074e0f3a0cacfab1f3e0654773421787fe4a540a7c6a705f104ee15c83990275030e15c8399018604ee21591bd0273042c091d2e50b321c44530837113c1030e0d7804f0a3e030a06bcb7500fa2982061c39905720aec0d780ed073609e45ba8a6101ae580403e8167027101f6b0080c3282a01f206bc39b073209e45ba81af01da035c09181391f4a1a147d6413992321724264412396ea520c08e80211f5a1a147d285c30b92481c29e86110e0d035e15c81af009e11f42ab83c1089a1324a38952e81875804273807d8a1e32a4342807c817f06bc26e855724f2) (ReplayFast.packedGroup 6 0x98201fc03f0739016e67d8d4e809b0c9c040403f873e005600a80ed182e00fa025cb4715621ffc589403f802a00fc06b83ad073602d468a403f81da00543e58399009a5054188801500c601341cc839b002a00fc02582a700c201f4407831100be03b465c809f017e0a4410f92af05724c0402d812b249e02ec58840bf87320c4402f839b1972027c792904f01ee04d41cc9415069a0054076839b02261d1c3a487710f7202fc98080cb04a20dcc00b818a8197143c8859025155a35aa05fc399282a0d341cd82b90a1e442c8128d6b04b60dd204fc2e714c21bb437780bf062e3d140e28f4a80fb0c4402f94150482091c1ae82970a1e0a447ca8a6119721bb405f831701963d2a030c399009a005499a929525c658e202fc45b02e5013600a91e3234e03b400a81b3029617c402682b900960c441cc839b04fe01848c0805f0d5e0a148ab809e80c30c441cc839b14c210ac148807d19710136030804b06220e6c026915d209e07a40718b6b0e2e2dba071c01516a9035e00a940a809b00541cc839b009a0c44076915d182e32e2026c061009600fc188801507320e6c06b80e307d2013418280f31e1a07a455740e385ce28ca06bc01501da305c188915d00c2035c01f82e70096038c18b80bf14c1038e1738f0d0196038c7a540cb840e0b9c09f81c51e8a1bbc1a087a50eda3ba4a078dc301963c1ca588aad04a2442c68d40cb844e58e412882711a3605e4065897a81af0b2c025803f062200541cc839b07d2013418280f31e1a081c0788f4b038a3d1456e80d71e8503c6173813f03421bb41a087a923563ba43da940f0ebe370c07f8f4502b20bbc49e83df01e2346a07fcb590b3a0662079c2e7027e0c5c05f80f320ca08541a087a50e862e02079c1c520be2b7464580d78a16075ca8340bf8dda1bbc83281c520bd018600a805a80970054025838d00b73164511404b80960c441cc839b00b60e0c0308f2308b64d741b180be80c3047c0c88cb90536385202fc39906220e6c026805f1971016e188801507320e6c02d91810ed61abc8ab806080b70e0c15c80150732502c8de84371792128a025c03f07320e6c025805b05ce035c15391bd0722299206bc39b0732012c01f805b05ce005406b91570d5e46045308383145e1c5c51840d786220054030c82109720e0c030405b80960c441cc805b08b64d741b18383017d016e1cc804b057200fc09f831506220e6c65c805b0536017c6e0807d1e0a0834773910b1a3203c43d485ed0dda1bbc79f81c51e71012e18a803f06220e641cd80d705ce012c63492cd1971035e1cd80d7054e0e344f440d787060e344fd40bf802a49b441084b900c31c5c38a8ab6807f00fc025c01501da305a01fc06106220e6c01f805f00fa0e6402580bf1ca60b9472d8a61038a1bb473040bf86220e6c01f80f3017d0186188839b007e017c03e80bf0732012c283806101ae53946bc8a6101e60b92030c061002a16c44d340f3862a0644734929f1b4d035e75783151cb102fe1cc839b1d5a017c03e829114c21bb43778ecd038a3b1a03ed2cd0572506a030c39b0732012c01f831100be00541cc8061282a018e5d191bd2815018626e82b922b9017e10c839b037d012e7558eb7062a395201fcd67007e3a6c18b8e56807f0c541898e50806f0f840b74015809606bc1cc80ed00c610cc28f807d2c02520c08e80ff017e017c00a82b50541005603184330a3e012c03e9601073206bc08e80fd06c203b405f888100ca017c01f8021018203fca41803715fe187436284c707aa01845318b5b002a30ec6ef80bb08e211b46f287bd1bb902fe025807d035e04740318027086602fc061c6c5078654e430d40bf835e012c03e811d00c658041cc80fd06c203b401f8021018200dc01381f7012f341c04acfad17b6298a03ec0630866147c01b803f07360aac03e80c3012e0ecc1e183c107fa035c034805323464d748ae8165017e03cc04a83d5022d025604a85cc81e705944a489a917b5035e0318433012e0ff41cd80c300fa147c1cc8037009600fc085815b031e09e48648cbf21a1025e03e80630866147c264855102ca0f54191870b0732012c01f8096818701f403184330a3e0e64025803f035e03b402f84c907aa15440b283230e16025e16a810a80fb018c219851f007e06bc076807d00be053c99a963880fb00dc031803f073203b498084330a3e012c1cd807d258e451c35386af0d760b848f3845b099a03cc1ea855107862d04094938f021602c485e8cff16ea024c1c68223151901f601f963900c70e6401b804b007e06bc1cd82bf043e086411380c3012e01f435d806306bd030eb009483023a03f41b0842b19722a240618069000e09e44f88a69070e3e7a03ec39b044e086410f82bf073200dc025803f012e03cc06b85cb0b82145c9ae813919722a240ca822300fa299206bc399073600fc0258037057e087c10c8227012e03cc06b91e706c2116c085812304f232e467f8a61151a0e4c14840d787360e6401f804b006e0afc10f8219044e025c1ea85c901ae042c2cc92e5044733fc38883930522298206bc27901ae06540b9c36105c24b42079d1a924ee297204bc42b012e01a49ae8cb91512001c13c8a6113e229a41c38290812f056c1114037809600fc1cc839b047605cc15b82c301e6025c01b82bf044e)) (q (ReplayFast.packedGroup 6 0x44ac0c7400b813a0d1402f8397013a01c4078800b025a01fca4a8f9f0452086c1cb81c922561c2c31c80970d42530a005c397013a0d14114821b00e2005402d9297006e0084005807f01b603043438094813b0d1411492e3044201c403c8397002a116cb0080bd01ba28ec57c80f101be0274a0780e102ca014c0ad809281bf442ca998445039649fc19b40dd872e0d1405e845b04364b8c1108071002a2a2406e80df221654cca7d93790106110c22281cb066e090411e8b8b039233fc1f58e1e81bf00541cb821b068a116c05e8a8901ba088480b9601045201c403c809d133e32f4a0780df04aa04d44df40dfa81e580422d94d101e228ec06f40e1a35204d467f40df951232f480b80dd04aa26fc432817b20b1037683a8f170632411205ed60104524b8c1108071072e005405e899f08564b9409191a929a203c421340bd802a442ca9994fb0106110c22281cb066e09045c5818e80bf08a40388397002a017c096807f017a03567c68afe817b3e3406d405f869608a4af68397002a267c02f80bd252e00dc005807f01aa036e2238f9e81ab362434390d880bf10ac972805f18e6122202dc0150179009e06a839700b619ac371939d002e0f541009297290603f4013826080b70e5c06a805b23b6502c0d880dd01b6508409d40dd868a0e5c06a940b0866016c8ed8015252e520c28f800b1f3e30ec0e4803b00ce509c4a1869b1f5903561cb91db002a035467a933d031d03561cb91db0855016e06a805b072e476c0c740d58cd64d6a02dc397068a03848ed801501aa33d4033805b0392326206ac0e101aa036e1cb81b3002a08047c48f9f017a0c2402a85bd03b611047d28fa71f560374345870113be34ac7d08fa301361ef206ac0df252d02f61008f8900aa3e9c01d8fac80ff0e5c00a80710442086c1a2829f095a51ac215807f0df21a04046407fa79e0054adf8021023a0804184807e813b00541a5821b27120a7a03fcf891f3e04347d24067847a0a0431e844a80870904407804301ce0904a7d803f277e055c11092c10695015e06d81791769010e12093ff04f600fc0dd835e806f45bc139402f849e027a016c07f282a3d1c5ff803726f2347c0168f3b008600bc72e817900ce015c4b3895518f60bac784405786be4a54961402f805a00bc1d04037806e005435a4043a582505422583d7058100de79d8f1d005a057c1a68dcb0d6a00dc02b804280ff00b400a92850d69019e7958f3b1cba1dac173895480af00b479d82571a3e442c9e786b48087033c017952f1cba347c0bc807f13260274788873b0f720dcc17182eb28363c2201bcf3b04a23c746e580cf005e39747a3828d00ae039ca9980430cce019c795813f05ce0844157878d0f4e45cc188803702aa07ec41c81e514c5019e79d8f471b960a3412880cf02ae07340338229068a08847b181e51e121a1c17589e680cf164c21080d902ce0f7c7ab82b31069010e0178e5d00ae372c78e8f47051a4b04ac0804300420424033824903aa055c36483b701b1015e6e58f1d1e8e0a3479d8d1f19ea05e4997894880873cec49181611a3e33d40bc8b6d129100beb0080fb028a010c79d80151e3a372c01780f51e5500be7a38dcb051a2cd468f80431e76095c06a8211055e00bc7ab843b032e3d82021c043166a347a021d60106023c2417d8f2b002a3c7412a8377022a010c6e5828d1e8d010e00a8f1d0422580417181511b96033c15787890e7a02f40178f5708764f74b208f611eba164c2bc805703e100be3c592310f2200bc6e5804329c2113c7a684bb1eb903d6b0082e3002a3c7406788251e123d1c59a820b04a60a3468f80a1032e0abc2108f610f1a1e243c5843b0ede1cf49188f57039e02f4a7084590bc603d47a64057802a3c7406a85070266015c0a3872f22ea3cac07d94ef05c61b2417e8f3b1e123d1c12b81451b960a3405082af032e10843c6878902923d843b7873d256210ec0e780bd1eae178c22c80f581ea3d420a2c0e10371028606a828d12a20282094c4a9094a15e459e409189921704192870b012213242e585170b820054094927f244a14f43a9953319f6165c09181450952053c21881931c422e84676414f959615e45624145871e15c486b868b15c904a626483af064a145c28f8091025217040b285cb028a32241af4145aa6602c41c781399a162bb209ac093007e22143b141298b96170409486fd06ca19043248c8904821c3c1998123040104a62e585c1025202c40c78faa8253001c38783db141255747d58fa91f4a3e8c22b8af08123132428f85170b820c941d786c9099e024435981290e1605940ac86c9067a172c2e08015036200644ec83491f1a0c2c1588439025712e47db41298992147c0ac81b100320d2415341199d920f72021c04318c5045e0a2922a81df008401386e501dd02a6031853a814f4d4c04494f501f60a3a00ec6c90936199c36492b9003a090c11f8119051d007633392b904fa0a040ea80a7015200740b54113891a294207fc97f083626da07bcbf503b60cc2079c2f7044a4a5a078c5c3002d03b67c7868b1f8d038e07180cf0ea9038e70480d519d9035e831908b051638c2065c37f007d030e37c840c817f16644de40b582fa35da04fc87b06b5020603c80c280fb1b04176403580e200d2031c5c509bd018616e80270202) (q (ReplayFast.packedGroup 6 0x30600f808b00d2001c05e80c10b024e7420f8a6b14ea27cc9ad81af262e000c14c40c1803e022c05e80cf018229d40418a9c819f29ec55180838dc60b649a894dd09a2020c13040c18af2001c208940d101a1f8c41581272bfe4bbc5578a8708d2537437182d926a201ac2cb8260817b49f4936866b0b0229d453c8a87014f0fc453d408b803e022c93e926d0b02029c5578a9d154202d61f88aa2814f455c350926d000e007c93e858106220f542ad868125fa46f49aa824710a253748ef8ec907ba02a405a811116222bec30781211e5e029cb3982a8816b02b45998a4513a22c8430782c70672025c3618acb19aa2cb2056c121015a0f345a2855d14b21bd4246940d0672202c5f58734815b3d3c3778f2681530e54a90408b803e022c0348a0b140e049c8098579105a20249098a0d0a22160493f89fe81170e34188801f01162abc0348b3302422c442bc80bb01522964055c38507ce1e7a054c2d306ee040ca8e8dc281170e34188801f0c1e07a4aeb8403105e1e8405489c9026e28cc1be83b101160b14249861d20c9022e1c6831f100a047c0458aa08153575c4169213071a100c03480a901560de44da803f07aa00ec01b80b4815727344e88275138902a69609317139a27442ad83cd0125007e38b87130152007c168895d01562a9c96092fd13aa31645aa838d080502ae38980a90e2e007c168895d015649f45aa95df18b102ae38b87130152007c1688e4b0132040c4ae8383069a2c9c09086c91616007c5938ee916aa0f641e683f91e8102a638b8a4b0e262d54307809f18b2392c00b939d0356257204fc71324fa005c725409d8bb2196c12f87310d0e205497f40978ae6152c95b8807237d025604a87b3101a108a04ac2370525024e05d867308ca119c34287832366214a048d62116ed023e04785170aa215fca7f84fd160a1732047c5510afe4fec8cb845b234a173c8f7408785960e0c246914d09ae1234ac4408588220f342b58a3f2819020e9a280752685012602480d6810335d4860817b1d6901ee0558f9480cf31940c2829c80bf04842b78ef080b7543c8d0810280af0b24660823306d61eb202ac055051a267202ace1b1b660ba46fe404d8b02005a00cc07900e2276400c81a9075101266478e070512384201dc1570005009e0678211004d00be51580bb163500a685b817b1d5d009e1469298804311547cb400b828e04fc76b4003872e0084001910b2a66002c06c893d01ce020c22180270782199cb13907f19120594024835e804f0084001893d2a66002c0b340038016009c0109601072e00541a5800301e2005c1ea85c1036210cc014802f272247e499e812319fe129405d8da919da05ec712402f802e0f540b284e72b0214dc2c0853918f610ac252802f284e114409c86a902d2109c5b08a5f08ea2772017ccff0392578a014ccf500ce015c04a8cff039212940c795e28007002c1a58027004258041cb8015273a000c13d80670086139c0ee866510d204040e480928007009c005803b00b610cc1ef834b273a0084b008397002a017c0b284e718f610ac0198003085612940148e1f0d2e117c8634029839257541524003872e05949ce9581036221ec00a86410c92194c047802f013e000c14f8101021202a4193804d12ea024c29d8055025e085c07b8a3b00521c0459c405f80160d2c9ce8027072e0054a0a939118f6048c2528cff01761cdc704886d13c9016e005805f069500ee02d803b036257b402fd39d2815016e01d81b1002d015ea0a82c08077002c01380212c020e5c00a81b300320eec1fa888107be0fdc01d94d1012100ee2c99601072e00ec02b92e500862bfa01dc833072e038c51d802900b6065c7148e230076382202dc833072e387c8b090c921a243148658eb7027a01041098b5e8053038c2579081219e3afc8718e27042605046af4027a71200860139379004e039c01481db00160bfc06c8397039a005402d8021012a072c9af85572ab9008600a8021053e009c073802908820bfc1cb812d00be2bfc4b68a6316b601ec843908508b2382a03dc68b1c5a0a2c82e405f872e017a010c05b004e039c01481db00160e5c096801502aa0d2c418818f072e039c09681cd279201ec94b8f9f0042072442b952e80b7009c073802903b6002c1cb812d039a0054135805b28360c3c0db94cf279209dc8e881ad054a1914079818f00f706541ea809080b7009c0738397025a005414f805b031e017e67f81c91c3e0fac8b0405b804e073403480e70052076c005807b069618749ce80a30bde0f542634029804e002c06c80e7072e04b40e680150052016c06a808500be01fc18781b7010101fe9bc829e80bf039c1cb812d01aa01fa02dc397004e0734005802901ce04b400a80d51476025c02d8015004e002c1cb81cd0052017c073812d01aa108406c83df0b260a1c7d28f7d1f12082c0438834812f039c1cb812d039a02169bc8245072e28ec06d939d1f123eb401d85c11f4d017e01380e7039a0e5c005802901b204b400a935f2a0602b40e58085054a017c04ad33d040901fe51d805a80bf3e34504805b821e3e7a014c0d901ce0c240b383fd015a008408e8090804f002c013834a80170e5c1a2809d0016017c184805b133e10ac01b802880b70d1404e80710442017c078800b072e0054096842b0396) (ReplayFast.packedGroup 6 0x1ccc028875b0f62066492f81a102ee0e947ae939b1ec5014624784910c26195c35f88150f3646cc2f492f72bfe06d410181ec805b1c4455c83830596048436989e52d2a08cc1ab91350f621e6c90a831d0dde1384271869908ba0d4a00cc0110e22001c188801f00262d340478b3d02420ddc97e810b00b633fc1c6801913ca12940178129267e0f9c3c3401985a647941bd957516d2057430980510d5a0b4c2a8802f2a3a00b46e78dc102ee05fc5b39431003236dc670932b02d654ca009c711000e004c55c80572582014a02bc0110e22001c0098ab900a64bf467f838d13ca100c5b940538e22001c0088a650216015c02980131572007c28b806306d2166403e8015008501f620f806b262a156c2348cff005e129497787df0fce47343b0964502ee066a031c711000e0044532810b00ae014c00f8339058e004c55c84a500c60de44f289f9012e02a45b440638e22001c00f801114ca042c02b80530a2e0c44031806b007200fcaf6820509064a1c5b486270c263eb48b78d0280c7015c388800702160044532833900262ae4292801f007600fc01d80150e220de44f294dd20d63e5413f868b2c02442c0ec90ab18f2018c6bf40578e22001c085801114ca0ce4163801315721494188801f29ba015c00a803b007e0de44f289f916d2335409c82ad0a96026c6b88d5d00c645b202bc711000e299400882c70672042c1c68a2b00262ae498a89e513f22da429294dd19aa04e404b8b1a80a714940588b3d058e1b0437a86d3024212341c28799239a11ac42340138a4a00443888007124a007c38b834d0706015c28b805314ca0ce4043841f00d6156c23484a509e6104419c838305960d34369810b2bc2059488887b30f621f8c3c9879b08c6118403e8385063602dc0c2820300263dd2043c0070216059401d8f9480a71c4400380b50e22001c5b9866d0a4a0d34008816500ae014c1c1808b010e104458d408b8e22001c5b9860f02161b2424b801f0a2e53541be82b90c3a3f3c7c68fd50dde018c2e18f9d2556132c69d8153069253c2043c34d13ca5a5411983530d32456202bc38305961bd429286d301622cf424680870f7e1b9c3f886dc80a700441888007069a08e4aef826e8023001c3888b73000e1c445478011157214149df82d913ca014c5a68711000e2994307801f0756129459e812910a60f34413882d103a484c97f851116d21fbc57640538e22001c2828a650d824efc4f2860f003e1494029810b017e53740458517243e2da430e81df00ae33040e3806310463e0481f90410f2e556437782f102f63552045c711000e022a02bc711000e27945328b690c3a077c0e38bd52045014e38880070cda183c045801505561c4400393bf13ca1414532801f0cb6145c90f806b16d211a4660883f0d19004633680070e222a3c00f805300222d3404980a705720af415d89e5021611cc5768517092e155c943816b16d2015c53240a7814e024c3888007169a183c00f83a3068a0d1c1a6810b02ca145c01c806b02ce04e42a58fd30b4a0702053c0930e22001c5a6834d003e00540858165014e2794b0d803b0a2e02b41b380b58ae62c6a056c3d50b8603b47c6854b0c3a02a69438aec814f0d34003871102162d3433685db0cb608ccb4984a50822129ca45873f2c51024e3888007169a022e59e83f1163500460038711151e007c25280110f6620acaff8b3d00c307bc1d540118e22001c00f8a8f00a6042c37b834d002218ac31a823313ca0ae4b0d8a65031e0b241d586c10e22001c252860f003e2cf409483cd0b1607fc345846d0f2a1544576866703a6213430e908e80231c44003801f094a149437b834d0cda183c49489250e2e01841a181ef007e2cf40948369079a17ac1aa8aed01161a7416782cd0aa6103c209911f002244ec377881307ba153c85a408b896a162a030c10b069a29940c792ca80a71bdc1a68007003e1c4467f81c9046e014c0458a650592129403093fb0272196420595950f6656d41a7408b800e33fc1a681c900a607bc030c711000e2cf430784a50252214c1e6805f905a484c04940538e220d3400381c919fe2d3404a8b1a80571bbc6084007803e01a400f802b00a6160402f83d5000e029c1c18311069a1be48ab86a1166604c409081651dd1001e029801f0056017c1ea83830b02001c1a6860f2bba01848ab8453274e05947dc8fb30b4a100437781a91f2901860308a0d07e2281a02fc581017a018402f80a680c3282c57d808b1641017e2c0805f020e0182053cb45143e2c44045c387012901860308a0d1606266c52383872bfe48cc88840618da20fc45038a430d820b24214405f950e029c53a4053800e007c015834d273a107c0d8935d035e017c5438a790c1e014c53d81650ade06341b384411fa9017e9ce801f000e107c9ae81a124fa00ac1a68053069a05940308a0b00be2832030c3830596577c8d58b4516661ed42b793e48057007c030808b12e200ac2c080ff0e161ab4924402b80d2001c188802b24fa4bf48de9355048e156c8ef94f51d9202a44c6899707ba02b2015c069132e2634501802b07e226ca015c57902422d1450681e9079a00ac2c7408b817a01a44cb896500d24e742c08083155e02d454e4061803e022c03480bd018229e4550939d0dc60b649a8858109a20184a7a959f03f1)))) (q (q (ReplayFast.packedGroup 6 0xb401789bb009a15e400f8a8a809b4e74168804c803f001c0168a27071a007a017ca2709a62dbc5a580830c0607a4545402d800e004c00e8ab516de014493e92fd013e16045a595870d0a021200fc311000e007455a84d301922dbc090801f144e017c2d1401f802649f49aa92fd23be027c7a08581023100760288007122e246c009801f05c62dbc0168a2724fa49b48ab866b0ab62cec3658a8b05960074090802f169616045ac8b170192067405980b70e5227841198053069e0dbc4dd40538f661ec4415879b242a214c18e8ad709c500be0038013005a289c3358a8b24da2cec00e82cb22ae1b2c93e855b16de245c48d802e805b001c0298b3b16de014400f801305a2007454582cb0059014e0038b6f00a2007c3648013162e007404a8b4b0b0a56ac24f81ef060618e4545919b12e657742f98d0680a3001c3368b6e803f004c003801d003e2a2c9ce866b144e2c5c04a8050803f001c5308013003a0b2448b891b003e289c93e926d22ae156c59d86cb16de00bc028cb4b0b0200de00b89ba805f0484089848d0f7e079c3ac87f1033e066436e84e5019a16d408b401f8622001c5308013003a0b2400f8b3b16de00b640295dd03d200b43ce401f800e004c00e8b17012a2d2c2c2808f24fe2d642428ae8803b0e0c1c38a8b0cd6289a00cc38b0c59004e0038b17003a001c0858013003219bc389801f16764fec5a5802f277e2ad41c58095144e0ae45b7961b0daa063c3db402f800e278432d801900261c4c00f8b3b27f62d2c208810b0afa007448b891b0cde1bcc5d48b6f0bb61b541c0914b144e2ad49c892fd06d25374530802f101a105429784951396487c57b8b650c3a077c0e3809d207e08d411881d0805f001c00c810b0afa278433786d522962ad437980130e26007c59d93fb1696104432d85db0702289c97e8a61247a28d494389e2803f0064003857d003a1bcc36b802f16961044a06880d0e4a2184afd877d003e2ad41bc89e116de196c0ff402f8032001c00e80130e2600bc55a93bf0a0a27845308b6f006e1c6c4f14037ac3252e451a402f80321b5c003810b0afa0074337914b000a2784530837d0021007600c8007021619bc545801d1676242c42d91cd0af612940179571169500be0038713175200643378013021600745458b3b121621843af8391024215ec0cf913f0342068c0d2885d242a129401784690db200dc028805301921392029c0190cde242c42e879b10be1f8c91e81210af60e4436c8013000e245c48d8ba90d221a7426a9203063a1184103928d0c5248a45b286150bcd01465458b3b1216217490a81210af61b6406484e2806f141c2df848b122900be5458b3b1216217490a879b024215ec1c886d90842245c48d806b0a0e4bb436e891509c62d2c34e83cb08b2154c901831d1eae081c02e854e803b00640038a8b07221b6400984210cde1c4c26993fb169615d4381885f10b648f43f19137250e2d942528411005e11a43f292ef08c202cc513801d14c2444455a805113c228d41e89132805f0064337800700261c4c9fd8b4b0aea2a2c1c886d90e06216c9438b650de6217c25284112a8a08b42ab8ba9139621843af913700d6068400a8199033648dc08f80b3144e00745309111156a014424482a522164e9200ec007003a4bf455a401d80320e4433786d9000e004c38993fb169615d4381885b226e2ea416589ef24e61f744f08369144e0ae44e58557003900b634391b08027001c00c8037156a00b409c866f0e26042c01789e106fe11cc58e8b4b00262cea017c007003200dc55a802d09520e2c1be8a6122224844431802e806f00642548007005a042c09c837913c20ddc389803716760eac5a58097162d00de00c8007005a042c09c837913c20da458b800716de1b5c269809b0cb211b420580c909d20a0c28889e30c0a1a1c3ef87d70efe10bc12e83b32bed00b600381390cb2006401b8b3b094a102c016857b0cde1bcc00395a110be07fc5b74037800e04e4085803716961c4c030808e806f00640038575256e1c9443081eb003e00be3178b6e805b0e44545801f87160e4c55a9391144d00660038b78802707bc0474011868600fa003c711000e006453280110622007c0098b4d011e2cf40908129005e00b467f838d015500b601680190e22001c0098b4d00220c4400f8037041e06241ea841c806f1c440038013169a042c01784a50022006453283390622007c0478b3d024200dc01d935d1b7d00be0088311003e1c440038013169a023c09484a50032299419c8b3d024202cc017810b006e005401d935d1e2a3cb434580f1093900de0088711000e006453283390622007c0098b4d011e2cf4090803700f6477c0338ef6806f0044188801f0e22001c0098b4d011e2cf40908019005a042c02880bf006e08141ca9403053e16dc10d916b16e64a743438f54806f0d8c01f803725f257b401d907d1a8d01461bc81e4805b1c44003801914ca0044188801f00262d340478b3d02422ae41c183850f3244dc88889bc8033004438880070622007c0098b4d011e2cf409086fb0d92006455c855102621bdc1c184a509e604a489d810b005a014489a819f0c5618d43ae81ff04dd01461be86c90242249401780bb01720ae4a6a8b6900a2141c958801d28b24fc407c40518c261afc2ec83830242) (ReplayFast.packedGroup 6 0xc44af87fb1016204490a875719aa2b948a9809b08d206040d0818714aa01aa018c9b7168e152c66a8ae4805f002c544802f16ee1de4ac1801300b602644db402f966e002c5448b6b0db6141455883430af60e2c069870310b644dc01f8027936e0df48a089dc803b0784005cb37062200bc5bb801316ae1594013801d0015009e0098b571562009c5ba4005800a26da017c391166e2dd40178a5f085a1e6c42e94bd162500be017831116ea4bf4b10402f966e288c2bd86df229221843af8391024200ac0cf4029802e26da013ca89069a2cdc28480910596048436f80270052138a015c0bb162500a69878b12804f15941c181210fe21fe489b87610f4246ac0528357033e4bdc511822d13ba02cc0f182b90545009637f940a801b0034a05927d273a4a94012401d803a455a010c61f002e026406140138056004c013866b0d0201cc03c8d7d0489004e0158029004e455c335927d003a160434086f900260e8c01084330362576c10e802e802700ac014802722ae19ac93e83d5274e00740098031074210cc1a4803a8063054c17d834b06fe086c9074021800e2dd40b2928b0dde0082015c029004e455c93e83d5274e1ab435084c7003a00ac02782b90236054c065402b87fa00540354029804e19ac93e85c10d02455c00e83d50b021be428f852100524de40278329005601c410d802f895a0232015c3a1246a0bec0b2822b002500a6290851f004e49f42e08329006a013c122402780d2001c013939d0b022c4c59b8a2316d62d1c20881050fbe473426b402780d20096003800b80162cda00ec025000e0074371800b80162a22012c0250d5e1a04123934b0a06160401380892506552c03894dd0359009e01285030b025374123868104d1009600e86e3000e009493e83ad0017288c589800b16d5009600389b7000e2dac37183ad003a1b8400b809925fa4be41d891d5144500763708007166d002e0f4867909d5000e2a880270016155c09c810b000e2dd42a28b770aea4adc40887572422000c1b4927315620de44ee809b03020684012801c8007001c0138b7716ea1b342a8800b0aea042c2ab8139256e1c94430914914460f540158029004a4bf40d78003007d00761b485510aae0f542a280390a0e12dc5bb8b47166e1b34250848d1016007490a8ab109c20de405789dd01d2026c0c38d4a8057009c2a880b10216155c1ea802900564efc8ed964f23ba54a4126803f141e00ec496402b87aa154401380b10052155c09c810b000e2a24017801526ba00ac0218f3d26be04844e78d7a805f2a242a280390a0e2d1c39c8b368057154401383d5016200a4a0a810b000e00540d8804325ca0b4c97e963f19fe4c0402440298216001c5ba81651f5630a40c784770b8e0d9c1a1812a804f155c2a88069000e0f544db8007166e4e740038a8924fa2dd42a28b4715ca288c5b587390ade4adc3759250804b156428b80388003145c2c18025000215fc00384a516ea063c5a38b77156219ec36687b6800315fc00580250002160c1ea8007094a297c5bb8411004e00ec01f837900521b943ea402980762a244a583911f2a42bc885960118f1009e003855b0b0612945bb8b750d9a009c5118247004a297c00083d500d64c54014802f1512252c1c88f6f00563faa017c6e523860b64197802baab251448b7814c805311a452f802915121b948e182d9065e5564a28916f008900a636683910d3e1f9442e818507a500962c1857f0ab6001c2528b75168e2ddc20886cd004a4bf467f8027a46e03ac0d0846900d500965bb867b0d9a2ac404887b706d20042000c4ed00020c34a41930d10f6001c6108b75068600aa000c0010afe002e0038b46800315fc0008a4f09da047c2c183d50ab6002c0d091e7000e00945bb802319c90096073846f16ee0e2c5584023882210d43ac8761239a218c29786952bf5002e2bf800109da0f5403584c9087e0092000c4f709da13e427a857f07aa134c2c9800100d60b6c1158ad902ca53d41ac8d05001634040a18027004634440b881751a19009e11584d3163e1bbc1f2851310061eac01391ef00ea00a418981fb140100a69de833f0bea08343a28e971aa205b47eb4027862204949de833f0bea083410880650e8a407a005c3d5000208ac27692a300d60f542bf84c9004a0ff423f8266800313b41ea800100761b2496c40018002170c27b84ed07aa134c61c80150b26002c0118e7302f634ca011c6ef00b2200c41b80070e31002e0118fc7008e3f2c7c78d351cea30341f186ef042200c40de4001829600542e184f709da13d41ea857f09a605949c4845b00020c44104803b03624efc136941b0016001c2c9854b16ea009c01486eb0dde02045fa84c8805300a46b7817b1d6100a606880330052188c6798d0d1ac6362c0208459027e08446a0402982f63a8c7638e951b5e084412a80a0804f009c3778ed102f6363a013c0291ad9002e00385c30016424488790eb1c8242dc036828d17b1002e5d780470066068406883e3005e42ec81e90971c8a43c46cb800b04aa009a017c5931472002c0a08eb2804b132422480251d925404115402da9ea058c08088b4803f0b241c58350803b1fcc4af400980121c9c29d4013936e001e0098007003a2ad400f8b3b00d21b849528417006d007e0038b1709a6001c00e8ab50026)) (q (ReplayFast.packedGroup 5 0x591440892110ec22d5c0d380030dc200240cd80b30176288c93d8729002e277497e92c91561002e98480018006002c00083bf001600045ba8005168e000c558806916ee1b34008836901a61eda000c0030a2e000c52f8b7500161b940048005136e000420f80ef093200ec00a81b1035e42f41b3816529ea00b401e82d9277e0764044832d13ba26e45798055080a2fd404d8a231ab62b92005c0031626145c0098b7715121a7c42d91cd072200240028b47136e0004b22841f0a8a06841e4811f004500260028b470ae62c4a002c003000a00245ab806916ee15f45894009800a159c5894005800a000c00681ef0afe00a2002c0050012002c0014009962600145bb80091446003c55880e502be031a007c0091446000c0f78a5f000a2ddc16485270fb9002600181ef14be00145bb8b13001e27740048ab10716096457293fb281500260048551000a502a007d3bf000a2ddc558838b000607bc52f8b6b0c5e216c89b8aff003d003600180050017023ca05400580061b842c2927b14460014544838d23c22922002d5ad00070014511800d16ee19f459b857b0dae0e4c381885f0f0a000c0f1800b1512003c55893bf13ba08bc0158294801f0014511800d16ee2cdc2bd86d70006078c015884e801b002c54480132b8e002c544804d136d000e0058a8900062ddc00980c500524e72001cb370af62cdc36b86ff000a288c0058a8916d626dc0068a5f071245241c98ab110be4efc001923d0f0227745ba86a12b222d84a05800b1512001451189b7001e4efc4ee822f01460064195834522de00ec00d86632a5203a40c18d04803726dc97289dd2a5a54ec0e194dd04c61c6c5724019aa1e4d142cb94df00ea01bc01c8168801f0b649df86fd0496470c32086492a7601c41a2846f03fa0caca878b15002a31fa006c00b15120d0c59b86d7000a288c8a4850510b62ac489b802704ca2902001c00514460e4c0058a8905b21344196833516ea476c1cb950f136e121c00187d0800b2cdc017801d16ee00345588b6b14be19d4002400d80322cdc017800b15124efc9b0815d02be00c400681f303ea003c00d400d96ea00644db800b15124d840af93bf272200940068015072a5064195950f268a537c03b8039234e361a012c00b15120b649b084d10d422cdc017801d16ee00649df8031136e057c5b584ad053e555c03f95bf00e601bc589941307b645d41e682db030612cc20f80248063277452f8b6116d62dd4ac8881b103258ac5894019966e00745bb802f14be002c5448b4700322ac49c893bf26c22dac069836929ea502c0188d072b0e2c4a018c9b713ba2d1c24686d70af6) (q (ReplayFast.packedGroup 1 0x12c5118681004100264db800b16ee000c544800500024ad4204400380062c4c00486e100020e0c1c68ab11446140c20b8016801300145a3800113ee) (ReplayFast.packedGroup 0 0x389b700022d5c002800b16ee069c0018a890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34588 : (runProg 6 (evenMask 217) (s34588,get4 s34588 0) p34588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h62 h64 h78 h79 h95 h96 h103 h106 h115 h120 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34588 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7458 u95 95),(R u1 Z7 1)⟩,⟨Z970,(R Z5261 u103 103),Z970,Z970⟩,⟨(R u68 Z1860 68),Z6222,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,(R Z6962 u95 95),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4039 u78 78) u124 124),Z7649,(R u65 Z202 65)⟩,⟨Z1126,(R Z5496 u124 124),Z1126,Z1126⟩,⟨(R (R Z2077 u103 103) u120 120),Z6482,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u117 Z2847 117),(R Z7073 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4697 u115 115) u124 124),Z7806,(R u65 Z424 65)⟩,⟨Z1331,(R (R Z5728 u103 103) u120 120),Z1331,Z1331⟩,⟨Z2239,Z6737,Z2239,Z2239⟩,⟨(R u64 Z3221 64),Z7199,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4850 u78 78) u103 103),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1564,(R Z5966 u13 13),Z1564,Z1564⟩,⟨Z2430,(R Z6852 u95 95),Z2430,Z2430⟩,⟨Z3531,(R Z7318 u13 13),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z7509,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5306 u115 115),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z6276 u13 13),Z1924,Z1924⟩,⟨(R (R Z2715 u115 115) u120 120),Z6995,(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩⟩,⟨⟨Z251,(R Z4272 u103 103),(R Z7688 u95 95),Z251⟩,⟨(R Z1177 u95 95),(R (R Z5557 u62 62) u126 126),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2123 121),Z6550,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z7112,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4727 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1369,(R (R Z5794 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u106 Z2281 106),Z6761,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3325,Z7236,Z3325,Z3325⟩⟩,⟨⟨Z758,(R (R Z4884 u78 78) u115 115),Z758,Z758⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6034,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2463,(R Z6885 u13 13),Z2463,Z2463⟩,⟨Z3579,(R Z7354 u13 13),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,Z7562,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5369 u103 103) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1964,Z6334,Z1964,Z1964⟩,⟨(R u117 Z2741 117),Z7023,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4496 u115 115),Z7728,(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),(R (R Z5660 u103 103) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2180 106),Z6630,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4776 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R (R Z5821 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2346,(R Z6784 u95 95),Z2346,Z2346⟩,⟨Z3412,(R Z7258 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z859,(R (R Z5071 u62 62) u126 126),Z859,Z859⟩,⟨(R u106 Z1749 106),Z6094,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2487,Z6907,Z2487,Z2487⟩,⟨Z3633,(R Z7379 u13 13),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R Z7601 u95 95),(R u68 Z161 68)⟩,⟨Z1100,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1100,Z1100⟩,⟨Z1998,Z6406,Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z7051,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4604 u115 115),Z7764,(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R (R Z5699 u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6714,Z2212,Z2212⟩,⟨(R u121 Z3037 121),(R Z7173 u13 13),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4809 u78 78) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5858 u62 62) u120 120) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2404,Z6823,Z2404,Z2404⟩,⟨Z3467,Z7287,Z3467,Z3467⟩⟩,⟨⟨Z916,(R (R (R Z5190 u62 62) u124 124) u126 126),Z916,Z916⟩,⟨(R u4 Z1822 4),Z6162,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6927 u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3683,(R Z7425 u95 95),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7475,(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z5281 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,(R Z6238 u13 13),Z1865,Z1865⟩,⟨Z2668,Z6972,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),(R Z4148 u103 103),(R Z7656 u95 95),(R u65 Z212 65)⟩,⟨Z1134,(R (R (R Z5504 u62 62) u120 120) u126 126),Z1134,Z1134⟩,⟨(R Z2082 u120 120),Z6502,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2878,Z7078,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R Z4708 u115 115),Z7823,(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5734 u103 103) u120 120),Z1337,Z1337⟩,⟨Z2248,Z6741,Z2248,Z2248⟩,⟨(R (R Z3259 u95 95) u128 128),Z7211,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4854 u78 78) u103 103) u115 115),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,Z5982,Z1568,Z1568⟩,⟨(R (R Z2449 u79 79) u103 103),Z6861,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3545,(R Z7333 u13 13),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7518,(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z5311 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,(R Z6284 u13 13),Z1942,Z1942⟩,⟨(R u53 Z2724 53),Z6999,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z270,(R Z4328 u103 103),Z7695,Z270⟩,⟨(R Z1181 u95 95),Z5571,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2163 106),(R Z6570 u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2935 121),Z7116,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4731 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1377,Z5801,Z1377,Z1377⟩,⟨(R Z2318 u13 13),(R Z6768 u13 13),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3351,Z7242,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4889 u78 78) u115 115),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1689 65),Z6046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6891,Z2467,Z2467⟩,⟨Z3585,(R Z7358 u13 13),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7575,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5399 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,Z6354,Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z7034,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,(R Z4520 u103 103),(R Z7735 u95 95),Z334⟩,⟨(R u57 Z1242 57),(R Z5676 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),Z6646,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7141 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1431 96),(R Z5834 u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2352,Z6789,Z2352,Z2352⟩,⟨Z3418,(R Z7262 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z885,(R (R Z5113 u62 62) u126 126),Z885,Z885⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨Z2495,Z6912,Z2495,Z2495⟩,⟨Z3642,(R Z7386 u13 13),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3950,Z7633,(R u68 Z165 68)⟩,⟨Z1105,(R Z5428 u124 124),Z1105,Z1105⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z7057 u13 13),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4632 u115 115),(R Z7780 u95 95),(R u68 Z372 68)⟩,⟨Z1302,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1302,Z1302⟩,⟨Z2220,Z6718,Z2220,Z2220⟩,⟨(R u64 Z3065 64),(R (R Z7179 u13 13) u95 95),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4817 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1500,(R (R Z5862 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u15 Z2411 15),Z6827,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3475,(R Z7295 u13 13),Z3475,Z3475⟩⟩,⟨⟨Z935,(R (R Z5206 u62 62) u126 126),Z935,Z935⟩,⟨(R u4 Z1831 4),Z6182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,Z6934,Z2582,Z2582⟩,⟨Z3691,Z7432,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7481,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5294 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6252 u13 13),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2675,Z6979,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z4220,Z7674,(R u65 Z219 65)⟩,⟨Z1151,(R Z5521 u103 103),Z1151,Z1151⟩,⟨(R u57 Z2099 57),Z6518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2917 57),Z7087,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4715 u62 62) u120 120) u126 126),Z7834,(R Z462 u42 42)⟩,⟨Z1341,(R (R (R (R Z5745 u62 62) u103 103) u115 115) u126 126),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z6745,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3269 64),Z7223,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4868 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1572 15),Z5998,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6870,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3550,(R Z7341 u13 13),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,Z7529,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5336 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1948,Z6302,Z1948,Z1948⟩,⟨(R u53 Z2731 53),(R Z7006 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4356 u120 120),(R Z7702 u95 95),(R Z280 u78 78)⟩,⟨Z1205,(R (R (R Z5582 u62 62) u120 120) u126 126),Z1205,Z1205⟩,⟨(R u106 Z2169 106),(R Z6590 u95 95),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2939 121),Z7123,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4757 u78 78) u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,(R (R Z5808 u115 115) u124 124),Z1391,Z1391⟩,⟨Z2322,(R Z6773 u13 13),Z2322,Z2322⟩,⟨Z3357,(R Z7248 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1706,Z6070,Z1706,Z1706⟩,⟨(R u64 Z2471 64),Z6897,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3593,(R (R Z7364 u13 13) u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,Z7582,(R u4 Z152 4)⟩,⟨Z1076,(R Z5405 u124 124),Z1076,Z1076⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z7040,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4538 u103 103) u120 120),(R Z7739 u95 95),(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R (R Z5685 u62 62) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2188 106),Z6666,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3002 57),Z7158,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4795 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u13 13),(R Z5839 u120 120),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u106 Z2375 106),Z6802,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3427,Z7274,Z3427,Z3427⟩⟩,⟨⟨Z895,(R (R Z5163 u62 62) u126 126),Z895,Z895⟩,⟨Z1789,Z6130,Z1789,Z1789⟩,⟨(R Z2503 u128 128),(R Z6917 u13 13),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3649,(R Z7392 u13 13),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3987 u78 78),Z7640,(R u68 Z169 68)⟩,⟨Z1114,(R (R Z5452 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2040,Z6450,Z2040,Z2040⟩,⟨(R u53 Z2809 53),(R Z7062 u13 13),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4660 u120 120),(R Z7787 u95 95),(R u68 Z379 68)⟩,⟨Z1314,(R Z5718 u103 103),Z1314,Z1314⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,⟨Z3072,(R Z7185 u13 13),Z3072,Z3072⟩⟩,⟨⟨Z665,(R (R (R Z4824 u62 62) u78 78) u126 126),Z665,Z665⟩,⟨Z1517,(R (R Z5867 u115 115) u124 124),Z1517,Z1517⟩,⟨Z2415,Z6835,Z2415,Z2415⟩,⟨Z3493,(R Z7300 u13 13),Z3493,Z3493⟩⟩,⟨⟨Z942,(R Z5219 u124 124),Z942,Z942⟩,⟨(R u4 Z1837 4),(R Z6198 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,Z6942,Z2602,Z2602⟩,⟨Z3718,Z7442,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7499,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5300 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6266 u13 13),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2681,Z6986,Z2681,Z2681⟩⟩,⟨⟨Z243,(R Z4240 u120 120),Z7680,Z243⟩,⟨Z1158,(R Z5535 u103 103),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6536 u95 95),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2926 57),Z7096,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4722 u62 62) u124 124) u126 126),Z7840,(R u106 Z476 106)⟩,⟨Z1358,(R (R Z5751 u103 103) u124 124),Z1358,Z1358⟩,⟨(R u106 Z2270 106),Z6754,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),(R Z7229 u95 95),(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R Z4875 u78 78),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u96 Z1646 96),Z6014,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2458,Z6875,Z2458,Z2458⟩,⟨Z3574,(R Z7349 u13 13),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,Z7550,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z5356,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1959,Z6318,Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z7012,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4414 u62 62) u126 126),Z7721,(R u15 Z296 15)⟩,⟨(R u96 Z1210 96),(R (R Z5586 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2176 106),Z6610,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2943 121),Z7131,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4764 u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R Z5813 u120 120),Z1398,Z1398⟩,⟨Z2336,(R Z6777 u13 13),Z2336,Z2336⟩,⟨Z3376,Z7252,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4900 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u42 42),Z6079,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2481,Z6903,Z2481,Z2481⟩,⟨Z3603,(R (R Z7368 u13 13) u95 95),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,Z7593,(R u4 Z156 4)⟩,⟨Z1091,(R (R (R Z5410 u62 62) u115 115) u126 126),Z1091,Z1091⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z7047,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4548 u62 62) u103 103) u126 126),Z7757,(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),(R Z5693 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z6690,Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z7164,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4799 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6809 u95 95),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3462,Z7280,Z3462,Z3462⟩⟩,⟨⟨Z911,Z5182,Z911,Z911⟩,⟨(R Z1815 u115 115),Z6146,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6922 u13 13),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3675,(R Z7414 u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4028 u78 78),Z7645,(R u68 Z173 68)⟩,⟨Z1122,(R (R Z5479 u62 62) u126 126),Z1122,Z1122⟩,⟨Z2055,Z6466,Z2055,Z2055⟩,⟨(R u53 Z2819 53),(R Z7066 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4681 u124 124),Z7797,(R u65 Z415 65)⟩,⟨Z1325,(R (R Z5722 u103 103) u124 124),Z1325,Z1325⟩,⟨Z2234,(R Z6732 u13 13),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7192,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z669,(R Z4843 u78 78),Z669,Z669⟩,⟨(R u96 Z1528 96),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2419 15),Z6844,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3501,(R Z7304 u13 13),Z3501,Z3501⟩⟩,⟨⟨(R Z966 u115 115),(R Z5232 u124 124),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u68 Z1853 68),Z6210,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2610,(R Z6950 u95 95),Z2610,Z2610⟩,⟨Z3724,Z7451,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3730,(R Z7459 u95 95),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R Z5263 u103 103) u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z6226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6964,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4040 u78 78) u124 124),Z7650,(R u65 Z206 65)⟩,⟨Z1127,(R (R Z5497 u62 62) u126 126),Z1127,Z1127⟩,⟨(R (R Z2079 u103 103) u120 120),Z6486,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u64 Z2873 64),Z7075,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4699 u115 115) u124 124),Z7810,(R u65 Z427 65)⟩,⟨Z1334,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1334,Z1334⟩,⟨Z2240,Z6738,Z2240,Z2240⟩,⟨Z3237,Z7200,Z3237,Z3237⟩⟩,⟨⟨(R Z677 u13 13),(R (R Z4851 u78 78) u103 103),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u15 Z1565 15),Z5970,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2433,(R Z6853 u95 95),Z2433,Z2433⟩,⟨Z3539,(R (R Z7323 u13 13) u95 95),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7510,(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5308 u62 62) u120 120) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,(R Z6278 u13 13),Z1935,Z1935⟩,⟨(R (R Z2716 u115 115) u124 124),Z6996,(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩⟩,⟨⟨Z253,(R (R Z4306 u62 62) u126 126),Z7691,Z253⟩,⟨Z1178,(R (R Z5564 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z6554,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z7113,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z517,(R Z4728 u124 124),Z517,Z517⟩,⟨Z1370,Z5795,Z1370,Z1370⟩,⟨(R Z2293 u124 124),(R Z6764 u13 13),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3331,Z7238,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4885 u78 78) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6038 u13 13),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u64 Z2464 64),Z6886,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3581,(R Z7355 u13 13),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,Z7567,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z6338,Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z7024,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4504 u124 124),Z7730,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1231 u120 120),(R (R (R Z5661 u62 62) u103 103) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2181 106),Z6634,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),(R Z7138 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4778 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1421 96),(R Z5824 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2347,Z6786,Z2347,Z2347⟩,⟨Z3413,(R Z7259 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z864,(R Z5084 u120 120),Z864,Z864⟩,⟨(R u106 Z1752 106),Z6102,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2489,(R Z6908 u95 95),Z2489,Z2489⟩,⟨Z3635,(R Z7380 u13 13),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R Z7602 u95 95),(R u68 Z162 68)⟩,⟨Z1101,(R Z5416 u124 124),Z1101,Z1101⟩,⟨Z2001,(R Z6414 u95 95),Z2001,Z2001⟩,⟨(R u117 Z2785 117),(R Z7053 u13 13),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4608 u120 120),Z7766,(R u68 Z366 68)⟩,⟨Z1288,(R (R (R Z5700 u62 62) u115 115) u126 126),Z1288,Z1288⟩,⟨Z2214,(R Z6715 u13 13),Z2214,Z2214⟩,⟨(R u121 Z3038 121),(R Z7175 u13 13),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4810 u78 78) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1497 u95 95),(R Z5859 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2406,Z6824,Z2406,Z2406⟩,⟨Z3470,Z7288,Z3470,Z3470⟩⟩,⟨⟨Z917,(R Z5191 u124 124),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z6170 u13 13),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2560,(R Z6928 u13 13),Z2560,Z2560⟩,⟨Z3684,Z7428,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z7476,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5283 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z6242 u13 13),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,(R Z6973 u95 95),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4182 u62 62) u126 126),(R Z7657 u95 95),(R u65 Z213 65)⟩,⟨Z1135,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1135,Z1135⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R u64 Z2879 64),Z7079,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z436,(R (R Z4712 u120 120) u124 124),Z7824,Z436⟩,⟨Z1338,(R (R (R Z5736 u62 62) u103 103) u126 126),Z1338,Z1338⟩,⟨(R Z2263 u42 42),Z6742,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7217,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),Z5986,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2450 u79 79),Z6864,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3546,(R (R Z7334 u13 13) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7520,(R u65 Z33 65)⟩,⟨Z1018,(R (R Z5312 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1943,(R Z6286 u13 13),Z1943,Z1943⟩,⟨(R u53 Z2725 53),(R Z7002 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4336,(R Z7699 u95 95),(R Z275 u78 78)⟩,⟨Z1182,(R Z5574 u124 124),Z1182,Z1182⟩,⟨(R u106 Z2164 106),(R Z6578 u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2936 121),Z7118,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4732 u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1388 u95 95),(R Z5804 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2319 u13 13),(R Z6769 u13 13),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨Z771,(R (R Z4890 u78 78) u120 120),Z771,Z771⟩,⟨(R u65 Z1692 65),Z6050,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),(R Z6892 u95 95),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3586,(R Z7359 u13 13),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,Z7576,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5401 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z7037 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4524 u103 103),(R Z7736 u95 95),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R Z5678 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2185 106),Z6654,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R Z7142 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z577 68),(R Z4791 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),(R (R (R Z5835 u62 62) u124 124) u126 126),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2357,Z6790,Z2357,Z2357⟩,⟨Z3420,(R Z7263 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z887,(R (R Z5144 u103 103) u120 120),Z887,Z887⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨Z2498,Z6913,Z2498,Z2498⟩,⟨Z3644,(R Z7388 u13 13),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3954 u115 115),(R Z7634 u95 95),(R u68 Z166 68)⟩,⟨Z1108,(R (R Z5429 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨Z2806,(R Z7058 u13 13),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R Z4636 u120 120),(R Z7783 u95 95),(R u68 Z373 68)⟩,⟨Z1305,(R Z5706 u124 124),Z1305,Z1305⟩,⟨Z2221,Z6719,Z2221,Z2221⟩,⟨(R u64 Z3069 64),(R Z7182 u13 13),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4818 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1505,(R (R (R (R Z5864 u62 62) u115 115) u120 120) u126 126),Z1505,Z1505⟩,⟨Z2412,(R Z6830 u95 95),Z2412,Z2412⟩,⟨Z3488,(R Z7296 u13 13),Z3488,Z3488⟩⟩,⟨⟨Z938,Z5207,Z938,Z938⟩,⟨(R u4 Z1833 4),Z6189,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,(R Z6937 u95 95),Z2585,Z2585⟩,⟨Z3692,(R Z7435 u95 95),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,Z7483,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5296 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),(R Z6254 u13 13),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2677,Z6980,Z2677,Z2677⟩⟩,⟨⟨Z225,Z4228,Z7675,Z225⟩,⟨Z1153,Z5525,Z1153,Z1153⟩,⟨(R u57 Z2100 57),Z6522,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z7089,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4716 u62 62) u120 120) u126 126),Z7835,(R Z464 u42 42)⟩,⟨Z1346,(R (R (R (R Z5748 u62 62) u103 103) u120 120) u126 126),Z1346,Z1346⟩,⟨Z2267,Z6746,Z2267,Z2267⟩,⟨(R u64 Z3270 64),Z7224,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4871 u78 78) u115 115),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1573 15),Z6002,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2454,Z6871,Z2454,Z2454⟩,⟨Z3566,(R Z7343 u13 13),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R Z7535 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5338 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,Z6306,Z1949,Z1949⟩,⟨(R u53 Z2732 53),(R Z7007 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,(R (R Z4362 u62 62) u126 126),(R Z7703 u95 95),Z281⟩,⟨(R Z1206 u32 32),(R Z5583 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2173 106),(R Z6594 u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2940 121),Z7124,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,(R Z4759 u78 78),Z546,Z546⟩,⟨(R Z1392 u95 95),(R (R (R Z5809 u62 62) u115 115) u126 126),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2325,(R Z6774 u13 13),Z2325,Z2325⟩,⟨Z3359,Z7249,Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R (R Z4896 u62 62) u78 78) u115 115) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1712,Z6074,Z1712,Z1712⟩,⟨Z2472,Z6898,Z2472,Z2472⟩,⟨Z3594,(R (R Z7365 u13 13) u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,Z7584,(R u4 Z153 4)⟩,⟨Z1087,Z5407,Z1087,Z1087⟩,⟨Z1975,Z6374,Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z7042,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4540 u103 103) u120 120),Z7749,(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5687,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6674,Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z7159,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4796 u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u13 13),(R (R Z5843 u115 115) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2376,Z6803,Z2376,Z2376⟩,⟨Z3428,Z7275,Z3428,Z3428⟩⟩,⟨⟨Z897,(R Z5174 u120 120),Z897,Z897⟩,⟨Z1790,(R Z6134 u95 95),Z1790,Z1790⟩,⟨(R Z2504 u128 128),(R Z6919 u13 13),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3651,(R Z7393 u13 13),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4004 u78 78),Z7641,(R u68 Z170 68)⟩,⟨Z1116,(R Z5457 u103 103),Z1116,Z1116⟩,⟨Z2044,Z6454,Z2044,Z2044⟩,⟨(R u53 Z2810 53),(R Z7063 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,Z4672,(R Z7788 u95 95),Z384⟩,⟨Z1316,(R Z5719 u103 103),Z1316,Z1316⟩,⟨Z2225,Z6726,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7186 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z666,(R Z4825 u78 78),Z666,Z666⟩,⟨(R Z1521 u32 32),(R (R (R Z5868 u62 62) u115 115) u126 126),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u15 Z2416 15),Z6836,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3495,(R Z7301 u13 13),Z3495,Z3495⟩⟩,⟨⟨Z948,(R (R Z5220 u62 62) u126 126),Z948,Z948⟩,⟨(R u4 Z1838 4),Z6202,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,Z6943,Z2607,Z2607⟩,⟨Z3719,(R Z7444 u95 95),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7501,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R Z5303 u115 115) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6270 u13 13),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z6989,Z2692,Z2692⟩⟩,⟨⟨Z248,(R Z4244 u124 124),Z7682,Z248⟩,⟨Z1161,(R (R Z5538 u103 103) u120 120),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6538,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),(R Z7098 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4723 u62 62) u124 124) u126 126),Z7844,(R u106 Z482 106)⟩,⟨Z1363,(R (R (R Z5752 u62 62) u103 103) u126 126),Z1363,Z1363⟩,⟨(R u106 Z2272 106),(R Z6755 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3317,Z7232,Z3317,Z3317⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R u96 Z1649 96),Z6018,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,Z6878,Z2459,Z2459⟩,⟨Z3575,(R Z7350 u13 13),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,Z7555,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5359 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,Z6322,Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z7013,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4472 u103 103),Z7723,(R u15 Z301 15)⟩,⟨(R u96 Z1213 96),(R Z5654 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2177 106),Z6614,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5814 u62 62) u124 124) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,Z6781,Z2342,Z2342⟩,⟨Z3378,Z7253,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4901 u62 62) u78 78) u124 124) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1738 u42 42),Z6082,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2482,Z6904,Z2482,Z2482⟩,⟨Z3613,(R Z7371 u13 13),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R Z7598 u95 95),(R u4 Z157 4)⟩,⟨Z1093,(R Z5411 u115 115),Z1093,Z1093⟩,⟨Z1986,Z6390,Z1986,Z1986⟩,⟨(R u53 Z2757 53),Z7048,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4592,Z7759,(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),(R Z5694 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6694,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7165,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4804 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R (R Z5852 u62 62) u126 126),Z1481,Z1481⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩,⟨⟨Z913,(R Z5186 u115 115),Z913,Z913⟩,⟨(R (R Z1816 u103 103) u115 115),Z6150,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6923 u13 13) u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3677,Z7419,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4031 u78 78) u115 115),Z7646,(R u68 Z174 68)⟩,⟨Z1123,(R (R Z5486 u62 62) u126 126),Z1123,Z1123⟩,⟨Z2056,Z6470,Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z7070,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4683 u124 124),Z7800,(R u65 Z418 65)⟩,⟨Z1326,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1326,Z1326⟩,⟨Z2236,Z6733,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7196,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z670,(R (R Z4844 u78 78) u115 115),Z670,Z670⟩,⟨Z1531,Z5954,Z1531,Z1531⟩,⟨(R u15 Z2420 15),Z6845,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3505,(R Z7305 u13 13),Z3505,Z3505⟩⟩,⟨⟨(R Z967 u115 115),(R (R Z5233 u62 62) u126 126),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u68 Z1854 68),Z6214,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,Z6953,Z2611,Z2611⟩,⟨Z3725,(R Z7454 u95 95),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,Z7470,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z5264 u103 103) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z6234 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6967,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4042 u62 62) u78 78) u126 126),(R Z7653 u95 95),(R u65 Z207 65)⟩,⟨Z1128,(R (R Z5500 u115 115) u124 124),Z1128,Z1128⟩,⟨(R (R Z2080 u103 103) u120 120),Z6494,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u64 Z2876 64),Z7076,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4702 u62 62) u115 115) u126 126),Z7812,(R u65 Z428 65)⟩,⟨Z1335,(R Z5731 u103 103),Z1335,Z1335⟩,⟨Z2241,(R Z6739 u95 95),Z2241,Z2241⟩,⟨Z3254,Z7205,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4852 u78 78) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z5974,Z1566,Z1566⟩,⟨Z2439,(R Z6854 u95 95),Z2439,Z2439⟩,⟨Z3540,(R Z7328 u13 13),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R Z7513 u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5309 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z6280 u13 13),Z1937,Z1937⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z6997,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩⟩,⟨⟨Z254,Z4310,Z7692,Z254⟩,⟨(R Z1179 u95 95),(R Z5568 u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2126 121),Z6558,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z7114,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z529,(R (R Z4729 u62 62) u126 126),Z529,Z529⟩,⟨Z1375,(R Z5798 u120 120),Z1375,Z1375⟩,⟨Z2295,(R Z6766 u13 13),Z2295,Z2295⟩,⟨Z3337,(R Z7239 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4886 u78 78) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6040 u13 13),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2465,Z6888,Z2465,Z2465⟩,⟨Z3582,(R Z7356 u13 13),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3831,Z7568,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5388 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6342,Z1966,Z1966⟩,⟨(R u117 Z2743 117),Z7027,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4506 u62 62) u126 126),(R Z7733 u95 95),(R (R Z332 u79 79) u103 103)⟩,⟨Z1235,(R Z5662 u103 103),Z1235,Z1235⟩,⟨(R u106 Z2182 106),Z6638,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7139 u95 95),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4779 u78 78) u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1425 96),(R (R (R Z5830 u62 62) u115 115) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,Z6787,Z2348,Z2348⟩,⟨Z3415,(R Z7260 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z879,(R (R Z5086 u62 62) u126 126),Z879,Z879⟩,⟨(R u106 Z1755 106),(R Z6106 u13 13),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2491,Z6910,Z2491,Z2491⟩,⟨Z3637,(R Z7383 u13 13),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3891,(R Z7603 u95 95),(R u68 Z163 68)⟩,⟨Z1102,(R (R Z5417 u62 62) u126 126),Z1102,Z1102⟩,⟨Z2002,Z6418,Z2002,Z2002⟩,⟨(R u117 Z2786 117),(R Z7055 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4612 u124 124),(R Z7776 u95 95),(R u68 Z367 68)⟩,⟨Z1299,(R (R (R Z5703 u62 62) u120 120) u126 126),Z1299,Z1299⟩,⟨Z2215,Z6716,Z2215,Z2215⟩,⟨(R u121 Z3041 121),(R Z7176 u13 13),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4811 u62 62) u78 78) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1498,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1498,Z1498⟩,⟨(R u15 Z2408 15),Z6825,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3471,Z7290,Z3471,Z3471⟩⟩,⟨⟨Z924,(R (R Z5192 u62 62) u126 126),Z924,Z924⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,(R Z6929 u13 13),Z2576,Z2576⟩,⟨Z3686,Z7430,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z7477,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5290 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z6246 u13 13),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2670,Z6976,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4183 u62 62) u126 126),(R Z7658 u95 95),(R u65 Z214 65)⟩,⟨Z1137,(R Z5507 u124 124),Z1137,Z1137⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,Z7080,Z2882,Z2882⟩⟩,⟨⟨Z440,(R (R (R Z4713 u62 62) u120 120) u126 126),Z7825,Z440⟩,⟨Z1339,(R Z5737 u103 103),Z1339,Z1339⟩,⟨(R Z2264 u42 42),Z6743,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7218 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R (R Z4857 u62 62) u78 78) u103 103) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),Z5990,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6865,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3547,(R Z7337 u13 13),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3791,(R Z7522 u95 95),(R u65 Z34 65)⟩,⟨Z1023,Z5313,Z1023,Z1023⟩,⟨Z1945,Z6294,Z1945,Z1945⟩,⟨(R u53 Z2728 53),(R Z7003 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4344,(R Z7700 u95 95),(R Z276 u78 78)⟩,⟨Z1186,Z5576,Z1186,Z1186⟩,⟨(R u106 Z2166 106),(R Z6582 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2937 121),(R Z7119 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,(R Z4752 u78 78),Z543,Z543⟩,⟨(R Z1389 u95 95),(R (R Z5805 u62 62) u126 126),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2320 u13 13),(R (R Z6770 u13 13) u95 95),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3353,Z7245,Z3353,Z3353⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4891 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),Z6054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z6895,Z2469,Z2469⟩,⟨Z3589,(R Z7360 u13 13),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,Z7578,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5403 u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,Z6362,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z7038,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4528 u103 103),(R Z7737 u95 95),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5681,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2186 106),Z6658,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3000 57),(R Z7143 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4793 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R Z5837 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2363,Z6791,Z2363,Z2363⟩,⟨Z3422,Z7268,Z3422,Z3422⟩⟩,⟨⟨Z888,(R (R (R Z5146 u62 62) u103 103) u126 126),Z888,Z888⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨(R Z2501 u128 128),Z6914,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3645,(R Z7389 u13 13),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3958 u120 120),Z7638,(R u68 Z167 68)⟩,⟨Z1110,Z5430,Z1110,Z1110⟩,⟨Z2033,Z6434,Z2033,Z2033⟩,⟨(R u53 Z2807 53),(R (R Z7059 u13 13) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4652,(R Z7784 u95 95),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z5707 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2222,Z6721,Z2222,Z2222⟩,⟨(R u64 Z3070 64),(R Z7183 u13 13),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z663,(R (R Z4822 u78 78) u120 120),Z663,Z663⟩,⟨Z1506,(R (R Z5865 u115 115) u120 120),Z1506,Z1506⟩,⟨Z2413,Z6833,Z2413,Z2413⟩,⟨Z3489,(R Z7297 u13 13),Z3489,Z3489⟩⟩,⟨⟨Z940,Z5208,Z940,Z940⟩,⟨(R u4 Z1834 4),Z6190,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,Z6940,Z2600,Z2600⟩,⟨Z3694,Z7439,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,Z7484,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z5298 u115 115),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R (R Z6258 u13 13) u95 95),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2678,Z6982,Z2678,Z2678⟩⟩,⟨⟨Z228,(R Z4236 u115 115),Z7676,Z228⟩,⟨Z1155,(R Z5528 u120 120),Z1155,Z1155⟩,⟨(R u57 Z2102 57),Z6526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z7090,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4720 u120 120),Z7837,(R Z466 u42 42)⟩,⟨Z1347,(R (R Z5749 u103 103) u120 120),Z1347,Z1347⟩,⟨(R Z2268 u42 42),(R Z6748 u13 13),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3272 64),Z7227,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4873 u78 78) u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1643 96),Z6006,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2455,Z6872,Z2455,Z2455⟩,⟨Z3568,(R (R Z7344 u13 13) u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R Z7536 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),Z5339,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1952,Z6310,Z1952,Z1952⟩,⟨(R u53 Z2735 53),Z7009,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4368,Z7714,(R u15 Z289 15)⟩,⟨(R Z1207 u32 32),(R (R (R Z5584 u62 62) u124 124) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2174 106),Z6602,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2941 121),Z7126,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4760 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1393 u95 95),(R (R Z5811 u120 120) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2328,(R Z6775 u13 13),Z2328,Z2328⟩,⟨Z3373,Z7250,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z6077,Z1724,Z1724⟩,⟨(R u64 Z2473 64),(R Z6901 u13 13),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3595,(R (R Z7366 u13 13) u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,Z7586,(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5408 u115 115) u120 120),Z1088,Z1088⟩,⟨Z1976,Z6378,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z7043,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4544 u103 103) u124 124),Z7751,(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5688 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z6678,Z2191,Z2191⟩,⟨(R u57 Z3010 57),Z7161,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u13 13),(R (R (R Z5845 u62 62) u115 115) u126 126),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u106 Z2379 106),Z6804,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3430,Z7276,Z3430,Z3430⟩⟩,⟨⟨Z901,(R (R Z5176 u62 62) u126 126),Z901,Z901⟩,⟨(R Z1813 u103 103),Z6138,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2505 u128 128),(R Z6920 u13 13),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3671,(R Z7395 u13 13),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4016 u78 78),(R Z7643 u95 95),(R u68 Z171 68)⟩,⟨Z1119,(R (R (R Z5462 u62 62) u103 103) u126 126),Z1119,Z1119⟩,⟨Z2052,Z6456,Z2052,Z2052⟩,⟨(R u53 Z2817 53),(R Z7064 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R Z4676 u115 115),(R Z7789 u95 95),Z387⟩,⟨Z1320,(R (R Z5720 u103 103) u115 115),Z1320,Z1320⟩,⟨Z2228,Z6727,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z667,(R (R Z4838 u78 78) u103 103),Z667,Z667⟩,⟨(R (R Z1522 u32 32) u62 62),(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨(R u15 Z2417 15),Z6837,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3498,(R Z7302 u13 13),Z3498,Z3498⟩⟩,⟨⟨Z954,Z5221,Z954,Z954⟩,⟨(R u68 Z1848 68),Z6206,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,Z6944,Z2608,Z2608⟩,⟨Z3721,Z7449,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,Z7502,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z5304 u115 115) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z6272 u13 13),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z6990,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩⟩,⟨⟨Z249,(R (R Z4246 u62 62) u126 126),Z7683,Z249⟩,⟨Z1165,(R (R (R Z5540 u62 62) u103 103) u126 126),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6542,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z7103,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4724 u62 62) u124 124) u126 126),Z7846,(R Z487 u78 78)⟩,⟨Z1364,Z5789,Z1364,Z1364⟩,⟨Z2273,Z6758,Z2273,Z2273⟩,⟨Z3319,Z7234,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z4882 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6022,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6879,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3577,(R Z7351 u13 13),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,Z7557,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5366 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z6326,Z1962,Z1962⟩,⟨(R u117 Z2739 117),Z7018,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,Z4480,Z7724,Z304⟩,⟨(R u96 Z1216 96),(R Z5656 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2178 106),Z6618,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2945 121),Z7133,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4767 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1418,(R (R Z5816 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2344,Z6782,Z2344,Z2344⟩,⟨Z3382,Z7254,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),Z6086,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2484,Z6905,Z2484,Z2484⟩,⟨Z3620,(R Z7373 u13 13),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R Z7599 u95 95),(R u4 Z158 4)⟩,⟨Z1097,(R (R Z5412 u120 120) u124 124),Z1097,Z1097⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨(R u53 Z2759 53),Z7049,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4596,Z7760,(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),(R Z5695 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6702,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7167,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z644,(R Z4806 u78 78),Z644,Z644⟩,⟨Z1490,(R (R (R Z5855 u62 62) u115 115) u126 126),Z1490,Z1490⟩,⟨Z2402,Z6818,Z2402,Z2402⟩,⟨Z3464,Z7283,Z3464,Z3464⟩⟩,⟨⟨Z914,(R (R (R Z5188 u62 62) u120 120) u126 126),Z914,Z914⟩,⟨(R (R Z1817 u103 103) u115 115),Z6154,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6925 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3680,Z7421,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4032 u78 78) u115 115),Z7647,Z175⟩,⟨Z1124,(R (R Z5492 u62 62) u126 126),Z1124,Z1124⟩,⟨Z2067,Z6474,Z2067,Z2067⟩,⟨(R u53 Z2821 53),Z7071,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4686 u62 62) u126 126),Z7803,(R u65 Z421 65)⟩,⟨Z1328,(R Z5724 u103 103),Z1328,Z1328⟩,⟨Z2237,Z6734,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7197,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z671,(R (R Z4846 u78 78) u124 124),Z671,Z671⟩,⟨(R u96 Z1537 96),Z5958,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2421 15),Z6846,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3527,(R Z7310 u13 13),Z3527,Z3527⟩⟩,⟨⟨(R Z968 u115 115),Z5234,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u68 Z1857 68),Z6218,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z6956,Z2623,Z2623⟩,⟨Z3726,(R Z7455 u95 95),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7474,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z6236 u13 13),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6968,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4044 u62 62) u78 78) u126 126),(R Z7654 u95 95),(R u65 Z208 65)⟩,⟨Z1129,(R (R (R Z5501 u62 62) u115 115) u126 126),Z1129,Z1129⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6498 u95 95),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u64 Z2877 64),Z7077,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4704 u62 62) u115 115) u126 126),Z7819,(R u65 Z430 65)⟩,⟨Z1336,(R (R Z5733 u103 103) u115 115),Z1336,Z1336⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R Z7206 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4853 u78 78) u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z5978,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2448 u103 103),Z6860,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3542,(R Z7330 u13 13),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7516,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z6282 u13 13),Z1939,Z1939⟩,⟨(R (R Z2718 u120 120) u124 124),Z6998,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z264,Z4312,Z7693,Z264⟩,⟨(R Z1180 u95 95),(R (R Z5570 u62 62) u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2128 121),Z6562,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7115,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z535,(R (R Z4730 u62 62) u126 126),Z535,Z535⟩,⟨Z1376,(R (R Z5800 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2316,(R Z6767 u13 13),Z2316,Z2316⟩,⟨Z3341,Z7241,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4887 u62 62) u78 78) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6890,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3583,(R Z7357 u13 13),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,Z7574,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5395 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z7028,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4508 u62 62) u126 126),(R Z7734 u95 95),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R Z5675 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),Z6642,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2981 121),(R Z7140 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4780 u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),(R (R (R Z5833 u62 62) u120 120) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2350,Z6788,Z2350,Z2350⟩,⟨Z3417,(R Z7261 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z882,(R Z5111 u120 120),Z882,Z882⟩,⟨Z1761,Z6110,Z1761,Z1761⟩,⟨Z2493,Z6911,Z2493,Z2493⟩,⟨Z3641,(R Z7384 u13 13),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3930 u103 103),Z7625,(R u68 Z164 68)⟩,⟨Z1103,Z5424,Z1103,Z1103⟩,⟨Z2003,Z6422,Z2003,Z2003⟩,⟨(R u117 Z2789 117),(R Z7056 u13 13),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4616 u62 62) u126 126),(R Z7779 u95 95),(R u68 Z371 68)⟩,⟨Z1300,(R Z5704 u120 120),Z1300,Z1300⟩,⟨Z2216,Z6717,Z2216,Z2216⟩,⟨(R u64 Z3064 64),(R Z7178 u13 13),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4812 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1499 u95 95),(R Z5861 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u15 Z2410 15),Z6826,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3472,(R Z7294 u13 13),Z3472,Z3472⟩⟩,⟨⟨Z926,(R Z5204 u120 120),Z926,Z926⟩,⟨(R u4 Z1828 4),Z6178,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,(R Z6930 u13 13),Z2581,Z2581⟩,⟨Z3688,Z7431,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7479,(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z5293 u115 115),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),(R Z6250 u13 13),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2671,Z6978,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z218 65),(R Z4212 u103 103),Z7671,(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5508 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u57 Z2097 57),Z6514,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2916 57),(R Z7086 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,(R (R (R Z4714 u62 62) u120 120) u126 126),Z7833,Z461⟩,⟨Z1340,(R (R (R Z5743 u103 103) u115 115) u120 120),Z1340,Z1340⟩,⟨(R Z2265 u42 42),Z6744,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3263 u95 95),Z7221,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4858 u78 78) u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,(R Z5994 u95 95),Z1571,Z1571⟩,⟨(R (R Z2452 u79 79) u103 103),Z6869,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3548,(R Z7339 u13 13),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,Z7525,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z5333,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,Z6298,Z1947,Z1947⟩,⟨(R u53 Z2729 53),(R Z7005 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4352 u115 115),(R Z7701 u95 95),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z5579 u62 62) u115 115) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2167 106),(R Z6586 u95 95),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2938 121),Z7122,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4756 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1390 u95 95),(R (R Z5807 u115 115) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2321 u13 13),(R Z6772 u13 13),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3355,Z7246,Z3355,Z3355⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),(R Z6066 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2470 64),Z6896,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3591,(R (R Z7363 u13 13) u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R Z7579 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z5404 u120 120),Z1070,Z1070⟩,⟨Z1973,(R Z6366 u95 95),Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z7039,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4536 u103 103) u115 115),(R Z7738 u95 95),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R Z5683 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2187 106),Z6662,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3001 57),Z7154,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4794 u78 78) u115 115),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R Z5838 u115 115),Z1469,Z1469⟩,⟨(R (R Z2369 u42 42) u62 62),Z6796,(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩,⟨⟨Z890,(R Z5161 u120 120),Z890,Z890⟩,⟨Z1787,Z6126,Z1787,Z1787⟩,⟨Z2502,Z6915,Z2502,Z2502⟩,⟨Z3647,(R Z7390 u13 13),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3980 u78 78),Z7639,(R u68 Z168 68)⟩,⟨Z1113,(R Z5449 u115 115),Z1113,Z1113⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R Z7061 u13 13),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4656 u115 115),(R Z7785 u95 95),(R u68 Z378 68)⟩,⟨Z1313,(R Z5717 u103 103),Z1313,Z1313⟩,⟨Z2223,(R Z6722 u95 95),Z2223,Z2223⟩,⟨(R u64 Z3071 64),(R Z7184 u13 13),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z664,(R (R Z4823 u78 78) u124 124),Z664,Z664⟩,⟨Z1508,(R (R (R (R Z5866 u62 62) u115 115) u124 124) u126 126),Z1508,Z1508⟩,⟨(R u15 Z2414 15),Z6834,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3491,(R (R Z7298 u13 13) u95 95),Z3491,Z3491⟩⟩,⟨⟨Z941,Z5213,Z941,Z941⟩,⟨(R u4 Z1836 4),Z6194,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,Z6941,Z2601,Z2601⟩,⟨Z3696,Z7440,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7491,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5299 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6262 u13 13),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,(R Z6983 u95 95),Z2680,Z2680⟩⟩,⟨⟨Z242,(R Z4237 u120 120),Z7678,Z242⟩,⟨Z1156,(R (R Z5530 u62 62) u126 126),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6534 u95 95),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2922 57),Z7091,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4721 u62 62) u124 124) u126 126),Z7838,(R u106 Z470 106)⟩,⟨Z1349,(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),Z1349,Z1349⟩,⟨(R u106 Z2269 106),Z6749,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3281 64),Z7228,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1644 96),Z6010,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2456,Z6874,Z2456,Z2456⟩,⟨Z3570,(R Z7348 u13 13),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3805,(R Z7537 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5352 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R Z6314 u95 95),Z1954,Z1954⟩,⟨(R u53 Z2736 53),Z7010,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4388,Z7719,(R u15 Z290 15)⟩,⟨(R Z1208 u32 32),(R Z5585 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2175 106),Z6606,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2942 121),(R Z7128 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4763 u78 78) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R (R (R Z5812 u62 62) u120 120) u126 126),Z1394,Z1394⟩,⟨Z2334,(R Z6776 u13 13),Z2334,Z2334⟩,⟨Z3375,Z7251,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4899 u62 62) u78 78) u120 120) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z6078,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2474 64),Z6902,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3596,(R (R Z7367 u13 13) u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R Z7588 u95 95),(R u4 Z155 4)⟩,⟨Z1090,(R (R Z5409 u115 115) u124 124),Z1090,Z1090⟩,⟨Z1982,Z6382,Z1982,Z1982⟩,⟨(R u53 Z2754 53),(R Z7044 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4546 u62 62) u103 103) u126 126),Z7756,(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z5691 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6682,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7163,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4798 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1473 u13 13),(R (R (R Z5848 u62 62) u120 120) u126 126),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u106 Z2385 106),Z6808,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3458,Z7279,Z3458,Z3458⟩⟩,⟨⟨Z908,(R (R Z5181 u62 62) u126 126),Z908,Z908⟩,⟨(R (R Z1814 u103 103) u115 115),Z6142,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R Z2506 u128 128),(R Z6921 u13 13),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3672,Z7407,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4027 u78 78),Z7644,(R u68 Z172 68)⟩,⟨Z1121,(R Z5478 u124 124),Z1121,Z1121⟩,⟨Z2053,Z6462,Z2053,Z2053⟩,⟨(R u53 Z2818 53),(R Z7065 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4680 u120 120),(R Z7792 u95 95),(R u1 Z389 1)⟩,⟨Z1322,(R (R Z5721 u103 103) u120 120),Z1322,Z1322⟩,⟨Z2233,Z6728,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z668,(R Z4842 u78 78),Z668,Z668⟩,⟨(R u96 Z1527 96),(R (R (R Z5871 u62 62) u120 120) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2418,(R Z6839 u95 95),Z2418,Z2418⟩,⟨Z3500,(R Z7303 u13 13),Z3500,Z3500⟩⟩,⟨⟨Z964,(R Z5231 u120 120),Z964,Z964⟩,⟨(R u68 Z1851 68),Z6209,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2609,Z6949,Z2609,Z2609⟩,⟨Z3722,Z7450,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7508,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5305 u62 62) u115 115) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R Z6274 u13 13),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z6992 u95 95),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩⟩,⟨⟨Z250,Z4252,Z7685,Z250⟩,⟨(R Z1176 u95 95),(R Z5555 u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),Z7108,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,(R Z4726 u124 124),Z493,Z493⟩,⟨Z1367,(R Z5792 u120 120),Z1367,Z1367⟩,⟨(R u106 Z2279 106),Z6760,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3323,Z7235,Z3323,Z3323⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R Z4883 u78 78),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6030,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2461,Z6884,Z2461,Z2461⟩,⟨Z3578,(R (R Z7353 u13 13) u95 95),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z7559,Z88⟩,⟨(R u117 Z1056 117),(R (R Z5368 u103 103) u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6330,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7019,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z310,Z4492,Z7725,Z310⟩,⟨(R u96 Z1219 96),(R (R Z5659 u103 103) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2179 106),Z6622,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2948 57),Z7134,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4769 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),Z5817,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2345,Z6783,Z2345,Z2345⟩,⟨Z3385,Z7255,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z5069 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z6090,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2485,Z6906,Z2485,Z2485⟩,⟨Z3632,(R Z7378 u13 13),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R Z7600 u95 95),(R u68 Z160 68)⟩,⟨Z1098,(R (R (R Z5413 u62 62) u120 120) u126 126),Z1098,Z1098⟩,⟨Z1995,Z6402,Z1995,Z1995⟩,⟨(R u53 Z2760 53),Z7050,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4600,Z7761,(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R Z5698 u115 115) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6713,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7168,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z645,(R (R Z4808 u78 78) u115 115),Z645,Z645⟩,⟨(R Z1495 u95 95),(R Z5856 u115 115),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2403,Z6819,Z2403,Z2403⟩,⟨Z3465,Z7285,Z3465,Z3465⟩⟩,⟨⟨Z915,(R Z5189 u120 120),Z915,Z915⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6926 u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3682,Z7424,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4035 u78 78) u120 120),Z7648,(R u1 Z176 1)⟩,⟨Z1125,Z5493,Z1125,Z1125⟩,⟨Z2071,Z6478,Z2071,Z2071⟩,⟨(R u53 Z2822 53),Z7072,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4696 u115 115) u120 120),Z7805,(R u65 Z422 65)⟩,⟨Z1329,(R Z5725 u103 103),Z1329,Z1329⟩,⟨Z2238,Z6736,Z2238,Z2238⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨Z672,(R (R (R Z4847 u62 62) u78 78) u126 126),Z672,Z672⟩,⟨(R (R Z1551 u78 78) u126 126),Z5962,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2428,(R Z6850 u95 95),Z2428,Z2428⟩,⟨Z3528,(R Z7316 u13 13),Z3528,Z3528⟩⟩,⟨⟨(R Z969 u115 115),(R (R Z5256 u62 62) u126 126),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u68 Z1859 68),Z6220,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z6961,Z2634,Z2634⟩,⟨Z3727,(R Z7457 u95 95),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34588 ok34588)
