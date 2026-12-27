import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s19458 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855446074954330406990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887643) (lf 8707655926492527198244) (lf 12013887643) (lf 12013887643)) (lf 136904835670185) (lf 13087801512)) (node (node (lf 94567463469188) (lf 116010288382000) (lf 94567463469188) (lf 94567463469188)) (lf 8560262142083443753096) (lf 132507192107217) (lf 1080956280149770270)) (node (node (lf 105014031999119) (lf 81373256187924) (lf 105014031999119) (lf 105014031999119)) (lf 680007) (lf 17114816747) (lf 123158188589152)) (node (node (lf 130303739125925) (lf 936836692953399310) (lf 130303739125925) (lf 130303739125925)) (lf 123709622460577) (lf 3457357) (lf 1135043457082949676))) (node (node (node (lf 2483101701) (lf 1144050660901109872) (lf 2483101701) (lf 2483101701)) (node (lf 140200686117023) (lf 96768432144426) (lf 140200686117023) (lf 140200686117023)) (lf 68727060930605) (lf 1144021519279570988)) (node (node (lf 5435940873) (lf 16376291444) (lf 5435940873) (lf 5435940873)) (lf 131405532717199) (lf 16846332147) (lf 954862087652933662)) (node (node (lf 10773348923200854310916) (lf 90169349210148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6510288981) (lf 139104597410012) (lf 1080987067146436704)) (node (node (lf 3288653839) (lf 1062927584633257998) (lf 3288653839) (lf 3288653839)) (lf 1990891) (lf 3391835) (lf 1144027567130394702))) (node (node (node (lf 10134560903) (lf 14161117244) (lf 10134560903) (lf 10134560903)) (node (lf 125908377215173) (lf 129754184122416) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 16644595904)) (node (node (lf 117110136283269) (lf 81372987424776) (lf 117110136283269) (lf 117110136283269)) (lf 663625) (lf 136905641074869) (lf 7822347315643144585246)) (node (node (lf 92919941079177) (lf 96766418976816) (lf 92919941079177) (lf 92919941079177)) (lf 1827037) (lf 3440913) (lf 136351522848812)) (node (node (lf 401453) (lf 765702107344224292) (lf 401453) (lf 401453)) (lf 15906676933) (lf 3252619) (lf 1135017070146060360))) (node (node (node (lf 900812293645844612) (lf 14966439950) (lf 900812293645844612) (lf 900812293645844612)) (lf 1646665) (lf 9372026984762366017742) (lf 1144030866671910996)) (node (node (lf 1302683) (lf 107761266884616) (lf 1302683) (lf 1302683)) (lf 696403) (lf 17114783987) (lf 105564660367404)) (node (node (lf 1053936882281627786) (lf 12751831102) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 16980353237) (lf 3473695) (lf 8265069181109560524844)) (node (node (lf 1089970077883973778) (lf 13154648132) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15503777959) (lf 98966986539038) (lf 1144037463540351072)))) (node (node (node (node (lf 1335429) (lf 9371954912317672259668) (lf 1335429) (lf 1335429)) (node (lf 137451705614490) (lf 1062939679261163556) (lf 137451705614490) (lf 137451705614490)) (lf 16040960235) (lf 138551552704636)) (node (node (lf 5301854223) (lf 1099000916437008432) (lf 5301854223) (lf 5301854223)) (lf 1053955576127045770) (lf 132507191877809) (lf 810742501530239006)) (node (node (lf 123708011454623) (lf 9933258772) (lf 123708011454623) (lf 123708011454623)) (lf 1827033) (lf 2072701) (lf 139650863005822)) (node (node (lf 130304007577741) (lf 7010501416418004992014) (lf 130304007577741) (lf 130304007577741)) (lf 1013431976714698912) (lf 3440975) (lf 113262584037454))) (node (node (node (lf 10000343173) (lf 1004380791356112904) (lf 10000343173) (lf 10000343173)) (node (lf 106115624206496) (lf 11408998442) (lf 106115624206496) (lf 106115624206496)) (lf 132507057873069) (lf 123158390014048)) (node (node (lf 149538950201352) (lf 765688911594078216) (lf 149538950201352) (lf 149538950201352)) (lf 8781650092566125297806) (lf 9224480056519836713138) (lf 1135006072748081182)) (node (node (lf 99517413499013) (lf 1062939681409040420) (lf 99517413499013) (lf 99517413499013)) (lf 794713) (lf 14093884496544365527102) (lf 136355549347952)) (node (node (lf 7449485327) (lf 7674728318260832927758) (lf 7449485327) (lf 7449485327)) (lf 1990819) (lf 3440993) (lf 136354475704416))) (node (node (node (lf 11208351879) (lf 122609506287696) (lf 11208351879) (lf 11208351879)) (node (lf 1026930679425286276) (lf 1044942872669356092) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523751535) (lf 139651064529022)) (node (node (lf 954862087049461892) (lf 6272631650169745866760) (lf 954862087049461892) (lf 954862087049461892)) (lf 6510223433) (lf 134705544077493) (lf 8855392005370522796062)) (node (node (lf 128104447402121) (lf 1062946278478807088) (lf 128104447402121) (lf 128104447402121)) (lf 1810587) (lf 3375385) (lf 927847087897952300)) (node (node (lf 132503030833321) (lf 1071947981517602854) (lf 132503030833321) (lf 132503030833321)) (lf 15369543845) (lf 3441021) (lf 1080977173152399438))) (node (node (node (lf 10403029131) (lf 14966587452) (lf 10403029131) (lf 10403029131)) (lf 57729259970569) (lf 1144046262788341966) (lf 1144037463741677664)) (node (node (lf 156134677889044) (lf 87970460827662) (lf 156134677889044) (lf 156134677889044)) (lf 1728659) (lf 136905708437736) (lf 136350985945132)) (node (node (lf 59926672416811) (lf 1044949472155336784) (lf 59926672416811) (lf 59926672416811)) (lf 1040479) (lf 3326245) (lf 8265096202707324796972)) (node (node (lf 99517749035156) (lf 16375873652) (lf 99517749035156) (lf 99517749035156)) (lf 132506789404841) (lf 927848736225869854) (lf 138555109671036)))) (node (node (node (node (lf 1335431) (lf 1135043459767304276) (lf 1335431) (lf 1335431)) (node (lf 173731159187500) (lf 93469628776486) (lf 173731159187500) (lf 173731159187500)) (lf 16846282987) (lf 954857689941966892)) (node (node (lf 113810124955783) (lf 1826876) (lf 113810124955783) (lf 113810124955783)) (lf 182526178623556) (lf 132506789224625) (lf 8264916051025648255006)) (node (node (lf 15033958561) (lf 10738565180) (lf 15033958561) (lf 15033958561)) (lf 2023635) (lf 1711436586065756268) (lf 1135017068535447624)) (node (node (lf 1062946280693907596) (lf 8781397854696597929998) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1925349) (lf 3375445) (lf 16644571316))) (node (node (node (lf 11074117765) (lf 14161084424) (lf 11074117765) (lf 11074117765)) (node (lf 12953452704) (lf 855780690384879664) (lf 12953452704) (lf 12953452704)) (lf 139104396091565) (lf 109964049014856)) (node (node (lf 10134659219) (lf 882782501905924104) (lf 10134659219) (lf 10134659219)) (lf 5436465225) (lf 136905641320629) (lf 954868684722700318)) (node (node (lf 8412526037914533249156) (lf 11141218342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16711885013) (lf 1148555360443547838) (lf 139654621102206)) (node (node (lf 4228210703) (lf 1062937482922655764) (lf 4228210703) (lf 4228210703)) (lf 7315693605) (lf 3539297) (lf 138555109572732))) (node (node (node (lf 1122313) (lf 122606285078542) (lf 1122313) (lf 1122313)) (node (lf 5302198343) (lf 15570108476) (lf 5302198343) (lf 5302198343)) (lf 8523735119) (lf 136352865214536)) (node (node (lf 86871553228934) (lf 792708305234821128) (lf 86871553228934) (lf 86871553228934)) (lf 132505178595529) (lf 9150688575524852891828) (lf 8855446048566051340318)) (node (node (lf 792726454291169416) (lf 104463000387644) (lf 792726454291169416) (lf 792726454291169416)) (lf 1728715) (lf 3375389) (lf 1135012670757371948)) (node (node (lf 1080969475564863656) (lf 1071950180540858410) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16040927463) (lf 3383707) (lf 1008922877649223764))) (node (node (node (lf 11476787339) (lf 1071979317867429924) (lf 11476787339) (lf 11476787339)) (lf 114912455598217) (lf 62129856946225) (lf 1144052856904466556)) (node (node (lf 1288081172555055118) (lf 78074721304590) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 12544182333624451366932) (lf 136905574121688) (lf 113261778632782)) (node (node (lf 33538393350181) (lf 1062977064804384872) (lf 33538393350181) (lf 33538393350181)) (lf 2089183) (lf 3350935) (lf 9371900847131911159852)) (node (node (lf 516147) (lf 7010528450110397169700) (lf 516147) (lf 516147)) (lf 136905372803301) (lf 136350381883422) (lf 8855365006862502707272)))) (node (node (node (node (lf 1597579) (lf 9298240000213807661152) (lf 1597579) (lf 1597579)) (node (lf 8523341855) (lf 792726996932493354) (lf 8523341855) (lf 8523341855)) (lf 9224444023324234301610) (lf 1008900880973979692)) (node (node (lf 113260302033034) (lf 1071984269629177960) (lf 113260302033034) (lf 113260302033034)) (lf 100949364644900102929465358) (lf 1085498367650955440) (lf 9371720695450234617886)) (node (node (lf 1400995) (lf 130852622270574) (lf 1400995) (lf 1400995)) (lf 1630359) (lf 139105000128748) (lf 1008922876038611028)) (node (node (lf 4228259883) (lf 792711603769704462) (lf 4228259883) (lf 4228259883)) (lf 1925351) (lf 3490133) (lf 136352865091656))) (node (node (node (lf 13221798021) (lf 122606553497636) (lf 13221798021) (lf 13221798021)) (node (lf 1663171) (lf 11811651632) (lf 1663171) (lf 1663171)) (lf 1080994218402152620) (lf 123158188548192)) (node (node (lf 7748434236364146507923) (lf 6493893499862860808200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5436465225) (lf 139104933028053) (lf 1135012669817847838)) (node (node (lf 126455112851618) (lf 936842190377320490) (lf 126455112851618) (lf 126455112851618)) (lf 1007691) (lf 3326211) (lf 927840490828185644)) (node (node (lf 7449600039) (lf 9932603412) (lf 7449600039) (lf 7449600039)) (lf 16443580645) (lf 3457393) (lf 954873085050912840))) (node (node (node (lf 110512261111941) (lf 1004399483456716814) (lf 110512261111941) (lf 110512261111941)) (node (lf 13490512007) (lf 134153170223166) (lf 13490512007) (lf 13490512007)) (lf 132507192058063) (lf 136353267867726)) (node (node (lf 253979) (lf 936823494652952584) (lf 253979) (lf 253979)) (lf 131955422773448) (lf 1040503) (lf 1135043456143425566)) (node (node (lf 1044931881915957384) (lf 129751768203324) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 2056347) (lf 3490077) (lf 1117002670293975084)) (node (node (lf 1466419) (lf 1310780) (lf 1466419) (lf 1466419)) (lf 16577847527) (lf 3506559) (lf 1144030866470584404))) (node (node (node (lf 94567463469188) (lf 14966636582) (lf 94567463469188) (lf 94567463469188)) (lf 7969930299079227113608) (lf 13577312605488510795824) (lf 900812295054622750)) (node (node (lf 88521357615247) (lf 9530605582) (lf 88521357615247) (lf 88521357615247)) (lf 9003002018649834406036) (lf 16980599027) (lf 139650057699454)) (node (node (lf 97318390292645) (lf 16375709812) (lf 97318390292645) (lf 97318390292645)) (lf 1585320401457315920) (lf 3342663) (lf 9371954890327439704108)) (node (node (lf 12819259563) (lf 93469494558756) (lf 12819259563) (lf 12819259563)) (lf 128108474212521) (lf 1144021518340046878) (lf 8855446071655795523656))))) (node (node (node (node (node (lf 1106053) (lf 8855446078252865290324) (lf 1106053) (lf 1106053)) (node (lf 16845791403) (lf 96768029491236) (lf 16845791403) (lf 16845791403)) (lf 9150666052579048063176) (lf 113262785265742)) (node (node (lf 11543879812) (lf 122607358148656) (lf 11543879812) (lf 11543879812)) (lf 647243) (lf 132507192107185) (lf 136350717427742)) (node (node (lf 8191210140627843104918) (lf 855765302456598548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 974919) (lf 2089211) (lf 131954281611376)) (node (node (lf 130303739125901) (lf 1071944681774759950) (lf 130303739125901) (lf 130303739125901)) (lf 1013431976714764496) (lf 3539277) (lf 1144050656337707052))) (node (node (node (lf 4630585349) (lf 9372081028500401651824) (lf 4630585349) (lf 4630585349)) (node (lf 17114325151) (lf 936842186350624810) (lf 17114325151) (lf 17114325151)) (lf 7584194605) (lf 12886376611)) (node (node (lf 5436219407) (lf 639588122027474952) (lf 5436219407) (lf 5436219407)) (lf 131405532684431) (lf 16443662515) (lf 1008905283181477918)) (node (node (lf 99517413531813) (lf 855774098549620772) (lf 99517413531813) (lf 99517413531813)) (lf 5973385289) (lf 2089087) (lf 136354475606112)) (node (node (lf 7449485351) (lf 9529950222) (lf 7449485351) (lf 7449485351)) (lf 1925315) (lf 3318163) (lf 1080980470881976404))) (node (node (node (lf 11208302727) (lf 14966423612) (lf 11208302727) (lf 11208302727)) (node (lf 117111478853765) (lf 134152230699056) (lf 117111478853765) (lf 117111478853765)) (lf 69826572574827) (lf 138551351017507)) (node (node (lf 98966046916740) (lf 855771899257929736) (lf 98966046916740) (lf 98966046916740)) (lf 7584096337) (lf 139104664461525) (lf 8855364983772758523934)) (node (node (lf 128104447402149) (lf 855780695619387440) (lf 128104447402149) (lf 128104447402149)) (lf 1810643) (lf 3457297) (lf 1135006073687605292)) (node (node (lf 925745) (lf 90170691387428) (lf 925745) (lf 925745)) (lf 15906676901) (lf 3449251) (lf 1144024269400817736))) (node (node (node (lf 109962438189190) (lf 14161182740) (lf 109962438189190) (lf 109962438189190)) (lf 40136939708425) (lf 1144046262788374758) (lf 1080987068958376032)) (node (node (lf 1269907) (lf 114358336749576) (lf 1269907) (lf 1269907)) (lf 1745107) (lf 17114783975) (lf 900814494748966956)) (node (node (lf 1417261) (lf 936856484028481604) (lf 1417261) (lf 1417261)) (lf 138553499295956) (lf 3490079) (lf 1117005968828907564)) (node (node (lf 99517816152213) (lf 13959954512) (lf 99517816152213) (lf 99517816152213)) (lf 1908841) (lf 105564056305694) (lf 136355549544560)))) (node (node (node (node (lf 1597573) (lf 1117024663211212884) (lf 1597573) (lf 1597573)) (node (lf 137451705548954) (lf 11006345252) (lf 137451705548954) (lf 137451705548954)) (lf 16846266603) (lf 107215270019116)) (node (node (lf 647183) (lf 14966718512) (lf 647183) (lf 647183)) (lf 7315529797) (lf 132507057856721) (lf 7379472335485979164702)) (node (node (lf 12886220958) (lf 90170692042788) (lf 12886220958) (lf 12886220958)) (lf 1777863) (lf 68727732084797) (lf 954873083440300104)) (node (node (lf 130303739076749) (lf 8707601871202370748430) (lf 130303739076749) (lf 130303739076749)) (lf 1013431976446263456) (lf 3457359) (lf 116561118920788))) (node (node (node (lf 11074084997) (lf 1004393985495842824) (lf 11074084997) (lf 11074084997)) (node (lf 12953567408) (lf 129753781469226) (lf 12953567408) (lf 12953567408)) (lf 139104127639725) (lf 138550546030716)) (node (node (lf 149538950479886) (lf 792710509358350344) (lf 149538950479886) (lf 149538950479886)) (lf 8781650092566125265038) (lf 2007157) (lf 1144013272002838558)) (node (node (lf 6641602578041397330052) (lf 11007000612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 729161) (lf 14093884494345342271550) (lf 1135039058768003184)) (node (node (lf 4228210727) (lf 114358739402766) (lf 4228210727) (lf 4228210727)) (lf 8929278100447367282850) (lf 3473761) (lf 136355549446256))) (node (node (node (lf 13355835527) (lf 130856850129006) (lf 13355835527) (lf 13355835527)) (node (lf 8412670170696942895236) (lf 13153894460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584211023) (lf 927851487487967304)) (node (node (lf 116560313360516) (lf 6493992579054663139336) (lf 116560313360516) (lf 116560313360516)) (lf 7583965257) (lf 9298276040563618513108) (lf 1117009266424315934)) (node (node (lf 97318121808009) (lf 1071953477733564464) (lf 97318121808009) (lf 97318121808009)) (lf 1827019) (lf 3408153) (lf 954868685662224428)) (node (node (lf 132504104607917) (lf 11141382182) (lf 132504104607917) (lf 132504104607917)) (lf 9003074085041038983332) (lf 3473789) (lf 136353267843150))) (node (node (node (lf 11476770955) (lf 129757338665068) (lf 11476770955) (lf 11476770955)) (lf 57729796874249) (lf 1144045712696983758) (lf 136355549569136)) (node (node (lf 19059408922) (lf 738668413609869326) (lf 19059408922) (lf 19059408922)) (lf 1744981) (lf 136905708437720) (lf 1135001675372658732)) (node (node (lf 33538124898341) (lf 1062963870664851536) (lf 33538124898341) (lf 33538124898341)) (lf 778271) (lf 3359031) (lf 8855392013067104190508)) (node (node (lf 134152566751396) (lf 7010510435711887654948) (lf 134152566751396) (lf 134152566751396)) (lf 136904835915977) (lf 954870333990141982) (lf 139654621298814)))) (node (node (node (node (lf 1597575) (lf 1144050659022061652) (lf 1597575) (lf 1597575)) (node (lf 1564735) (lf 792724797909237798) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 954870334929666092)) (node (node (lf 86871016292486) (lf 14966833214) (lf 86871016292486) (lf 86871016292486)) (lf 1695823) (lf 1085498367919587536) (lf 8855211861385427648542)) (node (node (lf 303139) (lf 104464343203902) (lf 303139) (lf 303139)) (lf 1728663) (lf 1711436586065690684) (lf 1144024267790205000)) (node (node (lf 1062944631225090188) (lf 765690006005432334) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1990885) (lf 3391829) (lf 138551351476348))) (node (node (node (lf 13221601413) (lf 122605077102606) (lf 13221601413) (lf 13221601413)) (node (lf 565315) (lf 936845484885508144) (lf 565315) (lf 565315)) (lf 139104127590573) (lf 109964250579016)) (node (node (lf 10403094675) (lf 936825697434468360) (lf 10403094675) (lf 10403094675)) (lf 6510223439) (lf 139104664576213) (lf 1008911880251244574)) (node (node (lf 8412526040113556504708) (lf 792727002301202474) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101272265) (lf 1148555359906676926) (lf 1144052855092527228)) (node (node (lf 7449600043) (lf 10738630676) (lf 7449600043) (lf 7449600043)) (lf 7852564549) (lf 3309923) (lf 139654621200510))) (node (node (node (lf 73735) (lf 1004392886386851854) (lf 73735) (lf 73735)) (node (lf 98531217785703672605851654) (lf 15838576700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735787) (lf 1144024269602144328)) (node (node (lf 172041) (lf 7674638242969750470664) (lf 172041) (lf 172041)) (lf 132506252353743) (lf 9298262528114529304756) (lf 1117024659587334174)) (node (node (lf 1044931881915957412) (lf 107761535320124) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 2056403) (lf 3391773) (lf 7822320301741961707564)) (node (node (lf 131953275011240) (lf 11409817642) (lf 131953275011240) (lf 131953275011240)) (lf 16577798375) (lf 3408255) (lf 1080980471687282772))) (node (node (node (lf 13624270987) (lf 1004396186532397094) (lf 13624270987) (lf 13624270987)) (lf 128106595131529) (lf 62129722695729) (lf 774711505488019486)) (node (node (lf 1288081174635470874) (lf 936826797214531598) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 12544308436063486623764) (lf 8523849851) (lf 123157383282784)) (node (node (lf 59926672416805) (lf 1099008060846669932) (lf 59926672416805) (lf 59926672416805)) (lf 1826975) (lf 3547567) (lf 8855446056262632734764)) (node (node (lf 417831) (lf 7674611236765148987428) (lf 417831) (lf 417831)) (lf 132506789388489) (lf 136352529367070) (lf 8855392028460266979400)))) (node (node (node (node (lf 1335443) (lf 9372026976508780085344) (lf 1335443) (lf 1335443)) (node (lf 8523341855) (lf 7674638261661448142890) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 1080971124496269356)) (node (node (lf 113260302033030) (lf 1071986468652433516) (lf 113260302033030) (lf 113260302033030)) (lf 100949364644900102929432590) (lf 1085497268139327664) (lf 105565197156382)) (node (node (lf 1466531) (lf 1310860) (lf 1466531) (lf 1466531)) (lf 2023575) (lf 139105000128732) (lf 136353670299732)) (node (node (lf 3288686607) (lf 8781442890692871716878) (lf 3288686607) (lf 3288686607)) (lf 1990887) (lf 3539285) (lf 1135017069340753992))) (node (node (node (lf 7231862348606289805445) (lf 122606687715366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1613893) (lf 8781505959779352690736) (lf 1613893) (lf 1613893)) (lf 1135039063399415980) (lf 123158390112352)) (node (node (lf 1220629) (lf 78074452492296) (lf 1220629) (lf 1220629)) (lf 6510223439) (lf 139104933028021) (lf 1144019869072605214)) (node (node (lf 1035920284480454790) (lf 1044928581434409002) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 614427) (lf 3514795) (lf 954862088592457772)) (node (node (lf 7449403407) (lf 7674728321559367811092) (lf 7449403407) (lf 7449403407)) (lf 15638241477) (lf 3482023) (lf 1008916280579457096))) (node (node (node (lf 92368171745412) (lf 1004400582968360974) (lf 92368171745412) (lf 92368171745412)) (node (lf 15503843527) (lf 130855843250256) (lf 15503843527) (lf 15503843527)) (lf 140203907735759) (lf 1135020368882270286)) (node (node (lf 221203) (lf 1044909887320457224) (lf 221203) (lf 221203)) (lf 131956429430990) (lf 16712130803) (lf 1144050655398182942)) (node (node (lf 1044931881915941000) (lf 134149814779964) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 9224371956932425629850) (lf 3359007) (lf 9298059827641410191404)) (node (node (lf 12148170899) (lf 1062953976402378814) (lf 12148170899) (lf 12148170899)) (lf 16040911047) (lf 3539327) (lf 1080987068757049440))) (node (node (node (lf 9463480452) (lf 1004407181917274154) (lf 9463480452) (lf 9463480452)) (lf 8560226109437932765320) (lf 13577312605488242360368) (lf 927833892818894878)) (node (node (lf 105014166282395) (lf 87970863480852) (lf 105014166282395) (lf 105014166282395)) (lf 9002984002601856041108) (lf 16980599019) (lf 109964049055816)) (node (node (lf 97318390292621) (lf 7674512145478718750734) (lf 97318390292621) (lf 97318390292621)) (lf 193520556818520) (lf 3408201) (lf 1117024660526858284)) (node (node (lf 12819259547) (lf 792723698397610020) (lf 12819259547) (lf 12819259547)) (lf 136905372803273) (lf 94569275613228) (lf 9298239987019668127816))))) (node (node (node (node (node (lf 1138821) (lf 1117015867118059604) (lf 1138821) (lf 1138821)) (node (lf 104465551409306) (lf 936838887815741476) (lf 104465551409306) (lf 104465551409306)) (lf 8855486620552901755048) (lf 123158389915744)) (node (node (lf 1171471) (lf 1062972119417978928) (lf 1171471) (lf 1171471)) (lf 15772278987) (lf 132507192074449) (lf 1134999475678314526)) (node (node (lf 8191210140627843104910) (lf 936830095749414932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12618104422856315781190) (lf 2056435) (lf 16644571304)) (node (node (lf 97318390243469) (lf 10738581518) (lf 97318390243469) (lf 97318390243469)) (lf 8302034753247350751392) (lf 3359055) (lf 9372080991117006307372))) (node (node (node (lf 4630814725) (lf 1144052860461236348) (lf 4630814725) (lf 4630814725)) (node (lf 139650863194270) (lf 1044928579018129450) (lf 139650863194270) (lf 139650863194270)) (lf 8389500973) (lf 13087801524)) (node (node (lf 5436219401) (lf 87970326577160) (lf 5436219401) (lf 5436219401)) (lf 8781650092566125297862) (lf 16577880243) (lf 1080962877219536926)) (node (node (lf 95119098552453) (lf 936838891842437156) (lf 95119098552453) (lf 95119098552453)) (lf 729173) (lf 14093884496544902529118) (lf 1135030262674980960)) (node (node (lf 4228259855) (lf 8781505941087655018510) (lf 4228259855) (lf 4228259855)) (lf 1925283) (lf 3375457) (lf 1144030865665278036))) (node (node (node (lf 13355786375) (lf 114358605209680) (lf 13355786375) (lf 13355786375)) (node (lf 1026937276696404162) (lf 12751192124) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 69826572574823) (lf 138551351337084)) (node (node (lf 116558232961156) (lf 1062937482117349384) (lf 116558232961156) (lf 116558232961156)) (lf 794705) (lf 139104664461493) (lf 1117005967889383454)) (node (node (lf 97318121824393) (lf 882802293383659568) (lf 97318121824393) (lf 97318121824393)) (lf 1810635) (lf 3490065) (lf 1144013272942362668)) (node (node (lf 7583703085) (lf 1062939682751217700) (lf 7583703085) (lf 7583703085)) (lf 16443547845) (lf 3391869) (lf 954876383585796174))) (node (node (node (lf 109962438189188) (lf 122606956314666) (lf 109962438189188) (lf 109962438189188)) (lf 57729796874309) (lf 1080995317913796814) (lf 136354475827296)) (node (node (lf 1269899) (lf 129751499767816) (lf 1269899) (lf 1269899)) (lf 1728707) (lf 1144050661371822310) (lf 954857690277511212)) (node (node (lf 26941055131685) (lf 1062957273595084868) (lf 26941055131685) (lf 26941055131685)) (lf 794719) (lf 3522847) (lf 9298086849239174463532)) (node (node (lf 134702322573477) (lf 15839002732) (lf 134702322573477) (lf 134702322573477)) (lf 13282160193960349040712) (lf 107215269904414) (lf 1135039060378615920)))) (node (node (node (node (lf 1138823) (lf 9298239993616737894484) (lf 1138823) (lf 1138823)) (node (lf 137450900242586) (lf 8781505953182282924068) (lf 137450900242586) (lf 137450900242586)) (lf 15906726091) (lf 900814488306286627)) (node (node (lf 5301854223) (lf 130856849883196) (lf 5301854223) (lf 5301854223)) (lf 182524299526212) (lf 132507057856689) (lf 7600833264370896437278)) (node (node (lf 15033704606) (lf 93469226926122) (lf 15033704606) (lf 15033704606)) (lf 2023641) (lf 68727732019261) (lf 1008916278968844360)) (node (node (lf 792728653582860428) (lf 6272640660667535507470) (lf 792728653582860428) (lf 792728653582860428)) (lf 106994141370981130044981282) (lf 3490127) (lf 123158188687456))) (node (node (node (lf 13221568645) (lf 1071979315988381704) (lf 13221568645) (lf 13221568645)) (node (lf 12953567392) (lf 130853293113386) (lf 12953567392) (lf 12953567392)) (lf 139104396091621) (lf 138551552802940)) (node (node (lf 1225023082331226120) (lf 76974941241352) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 8781650092016033906830) (lf 139104933028083) (lf 900825489194156062)) (node (node (lf 8412526040113757855906) (lf 792724803277946918) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15101272277) (lf 115457101795695841518534718) (lf 1144046258022760560)) (node (node (lf 2886000655) (lf 87970862825492) (lf 2886000655) (lf 2886000655)) (lf 7315726437) (lf 3490145) (lf 1135039059573309552))) (node (node (node (lf 11208417415) (lf 1728652) (lf 11208417415) (lf 11208417415)) (node (lf 1026937276495052932) (lf 1044949469739221052) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523735147) (lf 954873085252239432)) (node (node (lf 10671546515) (lf 6494019600652427411464) (lf 10671546515) (lf 10671546515)) (lf 7584096337) (lf 9298276040563618513076) (lf 9298113863140357341214)) (node (node (lf 128104984289445) (lf 1098975075497836592) (lf 128104984289445) (lf 128104984289445)) (lf 2056415) (lf 3424537) (lf 1080969475228827692)) (node (node (lf 132504104607913) (lf 93469226270762) (lf 132504104607913) (lf 132504104607913)) (lf 7449944167) (lf 3506557) (lf 1135020368680943694))) (node (node (node (lf 13624254603) (lf 130856850292846) (lf 13624254603) (lf 13624254603)) (lf 99135164195684672269221896) (lf 1974385) (lf 1135039060579942512)) (node (node (lf 19059408916) (lf 747675612864626702) (lf 19059408916) (lf 19059408916)) (lf 64327135043605) (lf 1121531563521933528) (lf 1144008874627416108)) (node (node (lf 59926403964965) (lf 1071971069919608912) (lf 59926403964965) (lf 59926403964965)) (lf 1843423) (lf 3424567) (lf 1117009267363840044)) (node (node (lf 1098977826827436180) (lf 6494019616045590200356) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136904835915945) (lf 1008913529518686238) (lf 1144052856703139964)))) (node (node (node (node (lf 1204363) (lf 9372081013107238862932) (lf 1204363) (lf 1204363)) (node (lf 516127) (lf 11140562982) (lf 516127) (lf 516127)) (lf 16040943787) (lf 1008900880973791267)) (node (node (lf 927828394254614662) (lf 14161576004) (lf 927828394254614662) (lf 927828394254614662)) (lf 100949364644900102929465414) (lf 1085498367919587504) (lf 1116987276191432734)) (node (node (lf 1351843) (lf 114359947853904) (lf 1351843) (lf 1351843)) (lf 2023647) (lf 139104664527069) (lf 1135020367070330958)) (node (node (lf 1062946280693858444) (lf 8707628892800135020558) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1876163) (lf 3424597) (lf 139650863104126))) (node (node (node (lf 11074183301) (lf 14966587532) (lf 11074183301) (lf 11074183301)) (node (lf 1614019) (lf 1044931877553012784) (lf 1614019) (lf 1614019)) (lf 1135039063399416036) (lf 113262785462350)) (node (node (lf 12013707411) (lf 9396355080) (lf 12013707411) (lf 12013707411)) (lf 7583965263) (lf 139104664576181) (lf 1080969474289303582)) (node (node (lf 1368103) (lf 93467884093482) (lf 1368103) (lf 1368103)) (lf 16711950553) (lf 1148553160883421374) (lf 105565197271084)) (node (node (lf 7449436175) (lf 93468420816916) (lf 7449436175) (lf 7449436175)) (lf 6778560549) (lf 3342697) (lf 1144052855897833596))) (node (node (node (lf 598025) (lf 1004393985898496014) (lf 598025) (lf 598025)) (node (lf 13893181639) (lf 15972810812) (lf 13893181639) (lf 13893181639)) (lf 132507192090831) (lf 954876383787122766)) (node (node (lf 153937533632520) (lf 96766150443016) (lf 153937533632520) (lf 153937533632520)) (lf 132506252353737) (lf 9298276040562678857908) (lf 9298239963929923944478)) (node (node (lf 8560081976655523119240) (lf 114358605185084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 2056395) (lf 3440925) (lf 8265042159511796252716)) (node (node (lf 131954281685164) (lf 11946688562) (lf 131954281685164) (lf 131954281685164)) (lf 15638257863) (lf 3441023) (lf 136353670496340))) (node (node (node (lf 11476885643) (lf 1004399485067329574) (lf 11476885643) (lf 11476885643)) (lf 128107132035209) (lf 62129722499121) (lf 98967322083358)) (node (node (lf 1288081174635470862) (lf 1062927586781134862) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 9003002018649834406084) (lf 8523833459) (lf 16644473000)) (node (node (lf 59927477755949) (lf 15838838892) (lf 59927477755949) (lf 59927477755949)) (lf 1843297) (lf 3342661) (lf 1117015864433705004)) (node (node (lf 516135) (lf 8560054952304818077732) (lf 516135) (lf 516135)) (lf 132506789388457) (lf 1134996726899245086) (lf 9298113886230101524552)))) (node (node (node (node (lf 1597587) (lf 1144050659827368032) (lf 1597587) (lf 1597587)) (node (lf 12953575583) (lf 8560081977201117233194) (lf 12953575583) (lf 12953575583)) (lf 68727060930661) (lf 1135014320024813612)) (node (node (lf 927828394254614662) (lf 15839518828) (lf 927828394254614662) (lf 927828394254614662)) (lf 131405666967755) (lf 111830139851395719213236274) (lf 900818892124389406)) (node (node (lf 1351717) (lf 765702106002047012) (lf 1351717) (lf 1351717)) (lf 9076798002143725928598) (lf 139105000063196) (lf 1135023665605214292)) (node (node (lf 7449485355) (lf 96766553096206) (lf 7449485355) (lf 7449485355)) (lf 1892547) (lf 3359063) (lf 1080977172347093070))) (node (node (node (lf 4764803079) (lf 116010289037360) (lf 4764803079) (lf 4764803079)) (node (lf 5704851525) (lf 107763951239216) (lf 5704851525) (lf 5704851525)) (lf 1135037413930598572) (lf 131954281570416)) (node (node (lf 696341) (lf 666607515668217864) (lf 696341) (lf 696341)) (lf 7583965263) (lf 136905641205973) (lf 7822320294045380313118)) (node (node (lf 126455045701766) (lf 1062942979943923754) (lf 126455045701766) (lf 126455045701766)) (lf 1007643) (lf 3547567) (lf 1008905284121002028)) (node (node (lf 7449600015) (lf 114359142055956) (lf 7449600015) (lf 7449600015)) (lf 15638241445) (lf 3506545) (lf 1080973874617516104))) (node (node (node (lf 109960357789828) (lf 1004407180038225934) (lf 109960357789828) (lf 109960357789828)) (node (lf 13893165191) (lf 130857722298476) (lf 13893165191) (lf 13893165191)) (lf 140203773485263) (lf 1144027568137027662)) (node (node (lf 221195) (lf 9127297032) (lf 221195) (lf 221195)) (lf 1080987069898670280) (lf 17114800375) (lf 9372080983420424912926)) (node (node (lf 11611234443) (lf 1146940) (lf 11611234443) (lf 11611234443)) (lf 15101305045) (lf 3408159) (lf 9371846803936382615596)) (node (node (lf 16308936883) (lf 12751994942) (lf 16308936883) (lf 16308936883)) (lf 16040911015) (lf 774708756708950046) (lf 136354475802720))) (node (node (node (lf 94567463469188) (lf 1071979318270083114) (lf 94567463469188) (lf 94567463469188)) (lf 8560262138234951729288) (lf 13577312604388730732592) (lf 954855490583167006)) (node (node (lf 88521357582479) (lf 765693309909024788) (lf 88521357582479) (lf 88521357582479)) (lf 9003002017000365523092) (lf 2072827) (lf 113262583939150)) (node (node (lf 130304007577771) (lf 747685508603494414) (lf 130304007577771) (lf 130304007577771)) (lf 123709890961569) (lf 3375437) (lf 9298239971626505338924)) (node (node (lf 12819194011) (lf 7674638258362913259556) (lf 12819194011) (lf 12819194011)) (lf 136905372803241) (lf 12080971939) (lf 8855392031758801862734))))) (node (node (node (node (node (lf 1204357) (lf 9298167936022699835476) (lf 1204357) (lf 1204357)) (node (lf 137451705614506) (lf 1044925280483246116) (lf 137451705614506) (lf 137451705614506)) (lf 9150634525732254580904) (lf 16644595880)) (node (node (lf 253967) (lf 1071979318672736304) (lf 253967) (lf 253967)) (lf 13893197963) (lf 132507192074417) (lf 1144006674933071902)) (node (node (lf 8191210140077751713934) (lf 1062930885316018196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1777875) (lf 2056427) (lf 138551351378044)) (node (node (lf 130304007577765) (lf 6125057700878335901710) (lf 130304007577765) (lf 130304007577765)) (lf 1013431976714764448) (lf 3408207) (lf 109964049154120))) (node (node (node (lf 9463472261) (lf 122604942852104) (lf 9463472261) (lf 9463472261)) (node (lf 106115691323553) (lf 1062942977796046890) (lf 106115691323553) (lf 106115691323553)) (lf 139104396091627) (lf 113262785364046)) (node (node (lf 149536802717704) (lf 738667313829806088) (lf 149536802717704) (lf 149536802717704)) (lf 8191291231262545068174) (lf 16846315699) (lf 136351522734110)) (node (node (lf 125905692598437) (lf 1044925282899525668) (lf 125905692598437) (lf 125905692598437)) (lf 6510288969) (lf 14093884496544902398014) (lf 1144037461929738336)) (node (node (lf 7449600049) (lf 104463134605326) (lf 7449600049) (lf 7449600049)) (lf 1990851) (lf 3408225) (lf 1080987067951743072))) (node (node (node (lf 10134610055) (lf 116012436521040) (lf 10134610055) (lf 10134610055)) (node (lf 954873085387358340) (lf 936856480001851452) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826572574799) (lf 138551552901244)) (node (node (lf 116560313360530) (lf 10738532360) (lf 116560313360530) (lf 116560313360530)) (lf 925777) (lf 139104664330421) (lf 8265096195010743402526)) (node (node (lf 128104984289447) (lf 936845488912203824) (lf 128104984289447) (lf 128104984289447)) (lf 2056413) (lf 3522833) (lf 900825490133680172)) (node (node (lf 106114751766697) (lf 11007164452) (lf 106114751766697) (lf 106114751766697)) (lf 16443547813) (lf 3416479) (lf 1008919579114340430))) (node (node (node (lf 9597722763) (lf 122607358967856) (lf 9597722763) (lf 9597722763)) (lf 44535120437257) (lf 1144046262788374734) (lf 1135030264486920288)) (node (node (lf 19059130388) (lf 134149546344456) (lf 19059130388) (lf 19059130388)) (lf 1990867) (lf 1121531563521933528) (lf 1008900885806055468)) (node (node (lf 33538393350187) (lf 13154484292) (lf 33538393350187) (lf 33538393350187)) (lf 778319) (lf 3227941) (lf 9371873825534146887724)) (node (node (lf 134702322458773) (lf 15973220462) (lf 134702322458773) (lf 134702322458773)) (lf 136905372803303) (lf 900827138461597726) (lf 1144046259633373296)))) (node (node (node (node (lf 1204359) (lf 9372026969911710318676) (lf 1204359) (lf 1204359)) (node (lf 8389107757) (lf 765703200144965670) (lf 8389107757) (lf 8389107757)) (lf 15906726059) (lf 927848737165393964)) (node (node (lf 113810124955787) (lf 1728572) (lf 113810124955787) (lf 113810124955787)) (lf 182526178623562) (lf 132507057660081) (lf 7822194193255813709854)) (node (node (lf 123158188531870) (lf 96767761809456) (lf 123158188531870) (lf 123158188531870)) (lf 1777815) (lf 68727329366077) (lf 136352864993352)) (node (node (lf 1062946280693907620) (lf 747675607495917582) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1892581) (lf 3539279) (lf 131954281709680))) (node (node (node (lf 10000375941) (lf 9127485448) (lf 10000375941) (lf 10000375941)) (node (lf 106115624206496) (lf 134151828045866) (lf 106115624206496) (lf 106115624206496)) (lf 132507057823917) (lf 139650057658494)) (node (node (lf 149538950479880) (lf 855760904141651976) (lf 149538950479880) (lf 149538950479880)) (lf 1712209) (lf 136905641320661) (lf 927847086958428190)) (node (node (lf 8412490009117514285188) (lf 1071947980175425574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14564368585) (lf 1148555360443678942) (lf 138555109474428)) (node (node (lf 7449436199) (lf 855771900063236116) (lf 7449436199) (lf 7449436199)) (lf 7047258149) (lf 3514795) (lf 1144046258828066928))) (node (node (node (lf 13356032135) (lf 1826956) (lf 13356032135) (lf 13356032135)) (node (lf 1630279) (lf 13959299132) (lf 1630279) (lf 1630279)) (lf 8523735143) (lf 1008916280780783688)) (node (node (lf 10671546503) (lf 93467615510536) (lf 10671546503) (lf 10671546503)) (lf 123709085573321) (lf 9298276040563618382004) (lf 9371900839435329765406)) (node (node (lf 128104447385737) (lf 11812306992) (lf 128104447385737) (lf 128104447385737)) (lf 1826971) (lf 3522841) (lf 136352328155180)) (node (node (lf 105564995944616) (lf 1062942981286101034) (lf 105564995944616) (lf 105564995944616)) (lf 7047274535) (lf 3359103) (lf 1144027567935701070))) (node (node (node (lf 10403045515) (lf 1826976) (lf 10403045515) (lf 10403045515)) (lf 128107132035269) (lf 62129856946281) (lf 139654621323390)) (node (node (lf 1302559) (lf 792711609138413582) (lf 1302559) (lf 1302559)) (lf 12544308436063486623812) (lf 136905708339416) (lf 12886376616)) (node (node (lf 59927477723179) (lf 13959790672) (lf 59927477723179) (lf 59927477723179)) (lf 1827023) (lf 3244349) (lf 9298113870836938735660)) (node (node (lf 134152566636692) (lf 765702100633337892) (lf 134152566636692) (lf 134152566636692)) (lf 128108608430249) (lf 1080971123556745246) (lf 7822347338732888768584)))) (node (node (node (node (lf 1335435) (lf 1117024664016519264) (lf 1335435) (lf 1335435)) (node (lf 1040447) (lf 134151559610406) (lf 1040447) (lf 1040447)) (lf 15772246187) (lf 1008900885470511148)) (node (node (lf 113259295359110) (lf 1071979320820219984) (lf 113259295359110) (lf 113259295359110)) (lf 100948774286038799349235726) (lf 1085498367919390896) (lf 9297933719155262193694)) (node (node (lf 1368227) (lf 129753110642796) (lf 1368227) (lf 1368227)) (lf 2023623) (lf 1139548161054703836) (lf 1144027566325088334)) (node (node (lf 3288686631) (lf 6567833601843698991118) (lf 3288686631) (lf 3288686631)) (lf 1876131) (lf 3473749) (lf 1080973873812209736))) (node (node (node (lf 13221666949) (lf 116009483730980) (lf 13221666949) (lf 13221666949)) (node (lf 1630403) (lf 1062946276330930224) (lf 1630403) (lf 1630403)) (lf 9298240007368016167084) (lf 116561320345684)) (node (node (lf 12013723795) (lf 6051171642093026263048) (lf 12013723795) (lf 12013723795)) (lf 663631) (lf 139104933028069) (lf 136352328040478)) (node (node (lf 92370185240710) (lf 855777397084504106) (lf 92370185240710) (lf 92370185240710)) (lf 16711885001) (lf 9408965512754617893054) (lf 900818893063913516)) (node (node (lf 4228177935) (lf 96766955749396) (lf 4228177935) (lf 4228177935)) (lf 15906709733) (lf 3375473) (lf 927851487286640712))) (node (node (node (lf 110512261111943) (lf 1004396184921784334) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503794375) (lf 130854635290686) (lf 15503794375) (lf 15503794375)) (lf 140203907735783) (lf 1008919579315667022)) (node (node (lf 1269787) (lf 882780298319200264) (lf 1269787) (lf 1269787)) (lf 123159329751240) (lf 2023543) (lf 9372026940224896368670)) (node (node (lf 1044928033423917192) (lf 127552744915004) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1663131) (lf 3473693) (lf 8855337969871575646252)) (node (node (lf 131954281685160) (lf 129753110380604) (lf 131954281685160) (lf 131954281685160)) (lf 15638257831) (lf 3473791) (lf 1135023667215827028))) (node (node (node (lf 13624500363) (lf 1071979318001647654) (lf 13624500363) (lf 13624500363)) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 105564391850014)) (node (node (lf 10551960982613777399822) (lf 1071934786035892238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8117540287063797563540) (lf 17114833147) (lf 138550546071676)) (node (node (lf 59927477723173) (lf 15973056622) (lf 59927477723173) (lf 59927477723173)) (lf 1585320401457315920) (lf 3293511) (lf 9298167914032467279916)) (node (node (lf 1396180759832051750) (lf 8707628904894762926116) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 136904835899561) (lf 1135014319085289502) (lf 9371900862525073948744)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135043461646352496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 17114341567) (lf 8707655929791062081578) (lf 17114341567) (lf 17114341567)) (lf 8389533805) (lf 1144008874291871788)) (node (node (lf 3288457225) (lf 15973736558) (lf 3288457225) (lf 3288457225)) (lf 131405666967695) (lf 16577896691) (lf 927840489888661534)) (node (node (lf 1315075282931302404) (lf 792723703766319140) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1777753) (lf 1139548161054703836) (lf 1144030864859971668)) (node (node (lf 4228259879) (lf 8781451897892126474254) (lf 4228259879) (lf 4228259879)) (lf 1892515) (lf 3424599) (lf 1135020367875637326))) (node (node (node (lf 9597689991) (lf 122607358804016) (lf 9597689991) (lf 9597689991)) (node (lf 97926681115941660810297348) (lf 114361021104176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135039063399366828) (lf 131954483134576)) (node (node (lf 117110136283283) (lf 7231790284410349322248) (lf 117110136283283) (lf 117110136283283)) (lf 6510223433) (lf 136905641205941) (lf 1117002669354450974)) (node (node (lf 97318121824421) (lf 11409653802) (lf 97318121824421) (lf 97318121824421)) (lf 12765696389844098957338) (lf 3375377) (lf 1080962878159061036)) (node (node (lf 1450033) (lf 130851816718356) (lf 1450033) (lf 1450033)) (lf 16443613413) (lf 3506547) (lf 136352865189960))) (node (node (node (lf 900812293645844612) (lf 1071979316391034894) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8486430125394151096454) (lf 134156391448686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773452495) (lf 1008922877850550356)) (node (node (lf 10671579283) (lf 104462731952136) (lf 10671579283) (lf 10671579283)) (lf 131956429430984) (lf 16712130791) (lf 98967590600748)) (node (node (lf 15772000427) (lf 1062953975060201534) (lf 15772000427) (lf 15772000427)) (lf 16980386013) (lf 3440927) (lf 7822347323339725979692)) (node (node (lf 16308920467) (lf 936856485370658884) (lf 16308920467) (lf 16308920467)) (lf 16577781927) (lf 878296495940796446) (lf 1135030264285593696))) (node (node (node (lf 11543879818) (lf 14966669354) (lf 11543879818) (lf 11543879818)) (lf 8560262142083443769480) (lf 132507192107241) (lf 1008898686111711262)) (node (node (lf 105014166282383) (lf 792714907673296916) (lf 105014166282383) (lf 105014166282383)) (lf 729159) (lf 17114816755) (lf 116561118822484)) (node (node (lf 95119232770189) (lf 765699907113009166) (lf 95119232770189) (lf 95119232770189)) (lf 123709890896033) (lf 3391821) (lf 9372026947921477763116)) (node (node (lf 16845889707) (lf 8560081973902582349860) (lf 16845889707) (lf 16845889707)) (lf 132506789159081) (lf 12886278307) (lf 9371900865823608832078))))))
set_option maxRecDepth 524288 in
private def p19458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc2744b53885a109c1d54b5186be2c32570c36d15c114a61b4852885e30b8417842f585ea090421c4b4f88122c9a5a6c36d02160e1a5a5c5850a7d0be619882f880cb019428c4b49822a07aa5a3c4dd09d52c0e06c836b16052a8608c8aa095ef11fc28c46e786d62bda2e8c2e101760bca2ccc36b0dcd15ce2d785988a8f15cc2a345858ba216125a2c4fd0976146a556c11915592d064ee85b681d30cf407442f985c60be259fc2b7015516e62dd85b895bf0c3c56f4a8589be0f9c273453d85c60d84263853c85f312e417c454d950a1532370c3610a3d17361b284f30dc115662ac85af0b9929961b88a6496730d1c1a48208966b0a7c04c4b2f85c208f4177456b8ba215aa2cec5d10b3a0c12593c4e109c60eaa58ac33d15f12c361b682d506660e0a374c5d70b1716ec2c545638ac61ba257ec4ab16452bd620f828e94cb13dc298486d898e0d8428d455b81b20dac2ad46ed80fe246a375c36b04322c9a2adc37b0b4a17442ad86e7842a03ca372c21f045d1b862938afd06f5173e2e885cf16751b7e1b9822314d919ce173835a8bf7119c4364563961a1bb41b486e115ea17ec37381090ce6036410c80f30ac616bc2ec86df0dd613cc57c46df961a1bb41b48af50dbe1b842fd86e7021219cc06c821901e6156c2e885a5162a2c8a371c3f116720eaa2fdcb0d0dda0da42fd867314ca036458686ed06d22cfa2fdc6df0dc22c34376836914ca16942d485d10b86173c2a686e309d6135c2fd86eb09e62cba371c32906620cdc37286e3017a2cf22fdc6df0bf60c6c1b9821d01c213f408385190416103c5614af5961a1bb41b48b350ce603645a086e706da2bd437280bd043203cc5a1c55b0ba215440734b41966a19cc06c8b0d0dda0da45328b3f8b4a17442ad8af6967b015406a4b3b86d213645974b358dc22cd436f84eb16670c3c5994b39884e13ec28b4b3386e62cca593c4f3164e03ca59bc32705920de259ac31506362cce10e8a6c85f30d8417c4b31889211ea562c2e315892c0e5818a648acb15cc2b24b2f842e149a596c3590a3515b62e1856c9657170c2a64b2989be136c1d54b27840e2be2592c35f164713f428d4b21860a15242e8859c963f0dc4110810306b214c2582cb050ab513fe28084ff07552c761b88503044614da58dc2e305f12c6617182f48b5b16bc2d64065881211fc2b3406380c6000c0324b1786be146a573c3f115cd2c561af8a650dcd2c4e1b5808701e92c4603f895c8dbf1b7c3704b0f896212fc1d54b0b89ba0dc425684b709ee2c2a36fc6df15de1bb2586caef0dc12c2e2978b0988a6115c1d54b0786ca2c0c5354b058ba21692581c5a50ba2156c0794b0186da2bd257fc33707f613ba57ec5a513bb17442e746df93ba19cc36f86e509562bee06c8a7f85c202f41928a7f05e52a162e1855501cd277636f86e505c212ac4ee86e102121b9c19080bd1509277657d821713b92bee10e86e095f30da426c82190a4d2bde10d80f28dbf130436f4af586620d741c34529889214a2575c36d15d52bce12a827e8b8b171c2e24af180aa22922c9c5930af7171c2bd45958b861652542c2f3150a29aa577c50309ba0dc410f853095db164c2e3855c95d70cd45704ae987a214ba573c4dd06e20f9c1d5850108a614ba572c4ad096e0eaa571c5af0ac5154e2e3855295c30d7c1c34adf863613aa56ec05101592b6e1b884dd0a612b662ad85d10aa110fe1b6843e95af130456ac33109d50486012812095a70a1c53a4ad180d62a82567c3e107be0c72566c41508c5170603580788acf0edc21c408387ae170203fc07f000a020a2a7c54f0acd2b2e2048192828f0f5c0a3813a9593024c023831c95230c2c1868a90958f0f442314ac586ba0be2561c07102c12b060018092957f095c13f4abd87721012274c4e9061a13c255dc0e501c6007a2e0c049027915be0248161073204f22a7c5c10add040608080928a7b0cbc17c45218a7a153a28cc519068e148255cc23504992ade027831c956b0f44202413b809204ea559c11500720f24098425f846e012c15183db04bd2ac621a8aaf881610341ad4aa5827e0454557812f071e0e445524aaf8006001409d839902c12ab62078160955708d401c83c904912aa611a80390792092a553c40f08712a9609d800d02c12a8e08a8039079204ba550c41502c110fe1ae832d070910ee21d8391087d2a7e29f8a9d8ba2156a04dc3c10a2d026604c800d01352a6e25181e509a11fc616082c7056e1fc23ccc0550f312a6625183b909952a5e1d5845908712a561ee8a93881211aa548c36d070214bc1aa82a4951f070c0e0874c951b0db4171832d06392a2e1b68335070d29de1b78a76951310542324a87841a0a0628385050755096612b8259027909ee140830b04f51046209841106b52a162d38a838b8e164a540c2f114ff039c53ec5950b86155253dc0e706f2154c2e385a68b1b0a0c146453b8a76163253cc33306da0b3c53a8345070529de12a82aa94eb09541b682cf054d29ce281853288d313f428f446788d20e6423342078ac616bc2ec4205840e0d641024a71819a037c0834a6f8772100a219c42b08660eaa536c0e1020529ae1b2832106f529a6162828c86ef0d94166837694cf0d94532c2c506ef0ca41bb406d80d201b41ad4a6382260482530c02f00f5) (ReplayFast.packedGroup 6 0x305e1df8c1588120eaa609c5030411304620084ee981f03bc0864c0d811202a23b3c0890ecd302e04480f097b701440698bdb16cd302619283290ed115d62ba8568947b28f417689b6980f117c22e83aa980b03643734b9581122e525c8c089174d0bbe1778b910521300e59f8471051d30061af8b4497ff08f44b14bfd873613325fdc3c504892fe61ff82d504fd128625084cc97ef09541524bf596aa145a305c339051d16b62d68b6a885b10b43054bf38066091a5c7c25105290afe19082bf047a2e3a5c9cb9305e52fc6024813c97df13742774ae789ba2b9a5f6c4f717d713742974be9847a0bc25f3c4d917152f961fb83aa97c70f2455c4be183d22a640f74bdf895608ec5b34bdd84aa0b6a5edc23b05e12f6620484388af708f42bd45b5865a16d25ebc04302a52f5619982d507152f4e2a980e6849b09343764bab87a211923a7c4ab05e51d36019824886cf022406a8b2b06cd1d2e033807c8e930c6c081474785a22eaa39ac3fd09d1148629082f28703021c054424d849a04441bf8bd30e8e0154157832b0e9a0b4c3a4857b04760e0411e874b16321cd4260874e97a71d3412682d502212f46016805c84830cbc25e824116312f3e04580a88e9b1d343a74b6189ee146a5afc28f0af2155a51fc33d01cd1d363a6824d02220e041bf8563147e1d2c17c84b9163200dc274840107ee092251fc1110e9a09341c0837f06da02f45b084ef06222d7c2aa80e701ae13f451f4b5f864a16545af82f296c302f4192824d055e158c200874700aa08f45e08b60979b00fc02e4bcb84461d425e4c05d178f003c06147518a0614c23a6c7510e9a2f1620f843b00fe25d25d9c58b0ac12e862798ba096f713f41ad4a3f8a3a146c1ad83bf081a10e22e8c4ab0ba10936088824d147e2d445ba874b00fe02f45d94a3f8e9a2dec51f4bc386be0e0a5e0c5530ae2039c19d828c96f704445bd824c977f0ce42924a3f8e8e0b2c51f4bb9953a277458acb150dcd2ece3a5874700aa0b0411e88b3120a258c0148246849b04445d9807f17720d744b782c10e8e09343a74bb9977204425dec3ab17770a1422a82a497732e7c3a74bb7810e086c07a82070a4d2ed6014805c97671d34163874d0ea201fc21d841f12d52ec600a80c2975f0e6c265458980e22a821b3c55f0b120d9a5d0c21917422be25d6c4510a550a8620882a105112eae12a82a697532a145aa851a974f094414b4a8f805a091a51fc1d5151e28fa5d2c1c301592e8e18c82a69743176457180f4973f0cd41c14b9d84362c0a5cdc0d901e12e660708106972f169454e80f0972b039c56ccad901e12e4e54185a706f52e462bc8596971f0bc454185a706f114ee29d85bc971b033400f4b8b89e6149a5c4c41f08f12d9e19b840116ce09f226ac3c50491133e26a8393099d164e19a838a8173033405c426d8b2609b25c3c3dd02792e1617e8b83955607ba5c0c41b0a312dfe27b853296fb03cc57185d9071b1124295425384a60e325bdc35f06660e0a5bcc3bb04912dde1ff827a96eb0d74196838296e70a0c14b4b7180720f240994b6f953a16941bc4b6d89ee14ba5b1cb630a5d0a56141829496cf0c5c2764a81866213a458c8b1b07ee2a0259bc40109d12a5e18b84ee950300dc1244a7b8892085c29545218b36148406a45c796d6170e2d48b2b01a916fe1dd82448b77095413b45b586ba0e1a2d9c3c1049116be014802d05ed168e26c852486cf0d9c5b342f585c60bd22d0c409152d167e1708a808b030d9453d457f86ca2cda090c3b5024115be08c856e847f08cc11f429786ce0a5a179c2e105e50bbe17082ee8a4f0da429340f786d603da078c36b01e103d61b580f48a4b0da4292452d86d214b214dc36705350a561b3829485330d9c14c411f8226047a2a2c5af0a8915e62dd85808a8716ec2a143058b860c1219fc5c7067d15c62e3857e8a7315c429c45778ae216d22bac5710ae9094e2d18252893b16fc24e438d8b660e3219fc5a1067d0c162cf830484a715dc12945398af2094a000c53900012dae194837986ca0de2295c3690a552ba61b88ae88107045c0414ac382322b0a09dc11702752b4608c8ad095370f1c54d4259822e0962539c37114e504ce08a8132826304540984245846a0912125c235049512a617384a881730ba405c412d822a04b2097c115025d04ae08a812a827b045c09e438986da0e221c3c36d070d0e161b6838487070db41c14139822e04e209bc117026d0bf617182fc85ef0b8c17b42fb85c60bea144c2390511091e11a8246849308d412442a786de0a9a1c5c36d0715058608c816085530dbc15442a586de0a92155c36f05550ab61b782ac8a6f0dc429b452f86e214ba299c3710a65078608d81e094db0dcc536410386e6040a082c373020914c61b885308a6b0dc429a4b6989ee2b6a0a3c117028d2a960bc8aa494e30dcc53846e389d613a454284db0dc5041e1b9810696cf03c419d829696cb0fec2734ae989c62ba25b1c4c309662c22305c427164d13c61b782550639093619b860b07f60b5427884ef062e09dc13f83c5005a09325b0c54b01a92d7e25584e88af709442c6826d0af615fa202c3bd08092b9e27584ef09622b9a1bdc36506f52d7606c859896b703643754b59842e1732079c36b01e52d5e25d84ea96ab13ec27c83aa95ef)) (q (ReplayFast.packedGroup 6 0x289a310c16b02da28da30fc1671241186601a8613878e04ca308c44914ad177e01b8ab886cf01541b343d587aa0f4c18e45dd82d605c4510457b8786062c0994573800a0582296c2d3071114860c18aac88ef01ac60f40db838e0652065c15f0755008e12a82d104fd0006126800100461dac065847701b50e062b082c10a860e0223bc35f0c22184c39d876d09760cd437140db81b61dba18fc0631169036e06d831f06561d4c3b682d50e760fec57f84e9062e12fc13f824f986209da06dc1090d1e1cec3b6807f066a0dac308861315ce1dc427984d9043230142af8ae30bb214b422084510ebe0b4c1c18345054a093c12a83050ea60b0442240cb8ed6032c06d876c81bb14c429984e1085a2c24262851881b72c2c39d40cb81b61db2011c24d0046042400080cb08ee042406e85210c321a52290cb5106be0c940848b9f055e0b4c290868b0d1a01542bd45218c3203761af81090a42037434a452186be042419a8b9f0ec62bec2558a8509d22d1c1f8848b0c3e18845fa4477849a11dc1b48325017a0b842b9833515ea12ac17985910bba1364290859d0ac6014402a824f17f21a2a2eec0bd064a0bcc5dc85908ae71a5406c86eb0f0111de23b83350ae62bd42558afb0d3217742ef8ae68ae72bbc3a244778f061a5410f8a7308b602640f8c215010e269a065c1090d262bec25580cb164a1df2065cafb095603643bd8335168e1bac3bf4023804630240f8857308ed031e0658007018d15ce2b987750e7a2c2e2b18afd89761cd22b9c24d161615ca57bc1cd0eaf0874115473f858a16022b9cafd0ae511de0f880231812000412687730ef61d5c602869308ee12ec39f4757817a15742af8a9d15062cac2d282f105e603541bc84ab04ce13a42b184010ead1d8e34c85dd0bbe2bda011c001049a07c4604876300452c5619b83fb04ed1d8e604876318122bf46208691161708745854b03839a158a011c7730ef602f453585a715060bcc25582f10b522cac2d2836905c213642ce80d50046158a0f8cc09000207c4126476787ae04f20f8c1f10ef61e0c607869504422c2a0f8c76703e22bf605e8a6b0b4e2a0c17984ab15eb1cd42b1476795de1dfa3b1c77516b21e02011c26317b61d5a000c24d0002008c3b3876295db086c5be478589ee087c60c8b228ecf1db41af8b450e751d8e084868f0ec61dc406c86eb0edd1d8e577876c8ebb001402e4023849a008c0004759888e25da06ecafd15f5008e06e80228dcf301457185d90dcd1d3e2558b808dcf086426c838c81bb042423680dd0c321a541af8b450d11186619280bd06be0364373855d15061d3c59140dd821203742ee85df0d321a541af861881bb0c9405e835f01ba1d743ac805515fa14823aec0d906660e0c1678b950ec5037606c8325017a0d7c5cf80dd01ce167c11e85510eba2a74167876701e103765b480dd042612ac0798aed05e5186619a8c148047042401186190d2e11b45e24619817a185606c860d81ce308c2a8402388da008c5e28780804711b45778bc50f090006126802300021db43b48c0908da0dec2d28a9d13ba2bbc60d873b097611da20ec03100f1000600080231812107408645c983862cc224ec071003d10761268775017a0b842368a6b0b4a169c2d48a8316560bcc17884ab047617243c1851906ca136406a859d0ac6014402a824f043a127420e875904fa0f0c187815709fa038410581070adf01c42b745c994d602f42d38a8305e612ac2d585b909ee08842998441059a1464115841b037e11e22b9ca6b0b4a277454e8b150d2914e625d84e8893b10741db851881bb13a428c83b70a3213dc26e8bd90a5d0006126802318120374000849d09761cf224ec46d08ef107428c8445876e13a2221c0bd05e50006000822116d1107627e80e1043a082c553851881bb037434880bd01b210742ae855f15062cac17880d50ac61d3c5ed823d0ea9107637381f195de1de206eca6b0b4e16a45418b2b01ba02f417980d50ac612ac5ed82bf0d15037653585a7150602f43a780d914d616ac2dc85a5153a2c0c078821309d208ac28c83e3037e106c0de847680473024011876d0eea1e0453585a70ae202f4166858106762bd2011c24d0046036e3b4876f18122bbc029cb590ee1008e604824d00461ddc30c8615017a0b846048aef0ef20da427984d901b612ac17985210b2216542b9805500a627742ce85c90a4e149428881f1088a110c223841d093a094a06dc5630b9e15242c880d500aa2f6c3aa4023849a2bbc000c0bd14ce169c2a980e701ba036c19e80bd14ce169c54182f104660bcc25585a9165616944ee836505c203542b1802317b60154029875d0c1a000426c85250b3a1114223853897a702f406c8a6717a6169a622c0d91887166454e85a514cd310606c86eb04322c0c3bb4c3f868a0e0a61ec4bb045630ee61a8518961730b42b14af789ee2c2c26e8af70a5d30e60358160986f2ee42d24c35891a13a2619c483045530c60168ab8985f08e41ad4c2d839a08aa103c2070a55305627b84dd0a5e2d1c277851d096e12b41e88c1498570fdc2744b5989b22d62614c3d109fd2cee2798b3a984f0c6c0834c25882e01dc0b04c23953a1b9a610c0310265307e1c88160983b0fbc1fc83aa98371dc458a868e983314741df8a65169e14ca268c3bf09a1) (q (ReplayFast.packedGroup 6 0x6d443d867d10b11c5e1a081bd0e2e20ea2fdc87d111a06b40b5816f10ee212c438889b027e20e21a0c1bd013a09341a0889f036a21fa1a0c36f06e22c0c23341bd837a0274207816100d6213a0dec891113a17ec4308873013a05dc0de885310662a9456888550372217a0dec1bd036e21e4568834090f321c4552887690c321844494873813a0854439487583c60822439c37106e6085c34c486f8fd611443e5486186e20dcc43782270449216e0b0820c90af046c08c820c8a4301ac290484389520eaa41fc39902c120ee448887f02de227241cc03118b520b61de882b806204ba414c83f108605c441c4827877a053c015812e8d870e6421c43dd87ba04e233ec22710c90b760ee84a88333012409b41838116021c33d414986da0dcc087409d813a05241b78373013e19f20a4c861013a06fc0cc8149031e17ec1b7837103062a5416e8857032e215216ec19b10e5060e43e819b10bd0526430809d0292060c42582dd104d0d061a0883a85bb0dbc1b88373152a20ec0d0883300e231d20a4c861013a06fc0cc836f06da06540358829105a226c43a885f029211b4239847511320b7444b4149834221dc0df836f06e6021c045867b02921254361482980d60dbc1b9834110b620ac0d080991051216e1a0887510f206840cf885d03f207cc42d487586de0dcc63a42dd84ea0b72430c09d06de0dcc0d4867c8bf70dbc1b98098879b0f341f2409d911602740bd884e813b222c04e889306de0dc41b988590396089c04c85fb10fe06d4430485986e20dcc112409d83320d3c1a682130416220c0fa8875013a0d0442c81bd110d220e0be817b06e20dcc10b82150d0e036c35d471786de0dc424184668cfb0264430434186de0dc420a8c76833306640bf884e8333213c0c5818503322214441812306de0d341b983410cfa1c5c0f2851f1112143c34280890e291c5e1a7834d041919f60c2819906de0dcc04c885887cf084c105419998f221fc0cc867c861313bc27583e7161d0666091836f069e0d341b8836d06820c240cc87270e2e0aec106820b03c607941098b1b18fa1c7a0ccc18b02460d3c1a6836d0682066410681e50a3e2e8439241998316048c0cc836f069e0d341a08309041a078c0f2851f16362e8438a871d057631f61908c7b86f22c1407a467d8316048c1a7834d06e20db41b9834106121a1c33f820d0416078c0f282130a3e2c6c33e4c79833621fa33ec67d0d0a173626c83210b9931de1ee846a90e706844394c75807e025209dc3dd027502761b7837300e2012404e4c738042298a027c04f00920a9a638c40f02fa2b0a637caab049200b40ad4c6d86362e1c2974c6b89460782627c027189d31961dc83d1082a29bc25783aa98c7102421a4c3386620d8425c8b18983f116412d82a4849709cc1dd802d0495303615b8c0c85df0c8c1774ac1876e0efc2734a2580923102303c40f0786060421c441d82fe1072100c1cb0401026e5b48c1b0136181c5128c1b013613dc28e83a30032315c1004a6582fa2fe2512ca651836026c5b48a250cd5299627b8a35986614ca512cb691836026c1d1839508da10e462b8606943b0d8455c4a0787820f1428c409b813608aa4ffc94f12ba05c449549f5958201ea3c2c785144a281c0b28a348f0b1e140b3817113e91e164ff816b1439026e53284e309c2319404d8433038e14642628b690de908060b08bf881370804632878517f2026a3c2c4f718c5080663284f714ca0e4418d8c1f158608043c2810706be04341164c69927e319e4ae816b125524964aa816b1249319653284f70a663194593492192b224d40b68920925324f40b5892898cb102420a8bf90a39318e2628bf90a35318600280150189317e001800f018901be07c806f0125020600c800b0101317659c851c98b70f0c0974c5982fa08aa62bc1c704552d3e2a385b0921b0f1c096490b921a05ac48544d1806204aa04dca65061a13dc2998b6909a214745a783610986026c58c4c55878604b25f8c3dd17e1008e1ff802298a70244047801e98a300cc627c06700f5313602a8bc4989701ac03d4c15982a28e2624c49b053e1252623c03500720bda620c13d09c60f7429b442d8a3a10b428d4c23841e03aa60fc205041203940b04c1b823604641024c09865a0d7458c8c0916353066219851c982b027c4d14c0f81c20432604c03701852fe61a383490415081e10c8207180912865aa84a097eb000c03d4bdb959e04f25e2c2c101512ee618c80cf054e0a1e143801e971b0d5c0834ae38bb22b8c6024b63805e00cc17b442d89ee10b45b1457b806215ea5c0c067012d2df6287828e96630ffc24c4105843a038410440df81c2041205cc0df01711d3e10e81048b030c8416283790b02169c19d857115060a3c3a782f2963f0a7c16d4b0b804e01ea57ac28305312b9e0f08208950b10c428e4a5786662fe251bc4fd0411289e04381c30155038e07181e089a3299427b84e10a36134428e49af894e07824d3c0cf1719247e10e89ae908b112c3ff47718ee20e1c186830f163d1dc61a4834704421d243b6c2210a611d8e05e89b28ebf10c428c4753847a278239dc3a108711a3e144835a85df08f4177436784a20d9a346c4250a25187e30f868f0d1a24ca347c16502e224d2346c16b1281187e48f861f12391a2e0b2817302e2) (ReplayFast.packedGroup 6 0x12940f64cf598a2313c13c4cf38776101a678c221013533be54e80d9181533b66748925924a0b7a675c8dd04d2292a674c337066a0b7a673c00f002a025a57ac44115e9339606c8b068bf703642fd4ce394ce02ae5a780aa9957088c070875114e60c6c2c4810685d300ac098c3bd0261032617482e3019131ee0f38c7a984f00fc02e8005012d2cfe59f892a85430a846134a2598822894067810699430cbc650429b8b0a277414d4c9389be136c1d58ae519250ace4ee858508a20acc292440b881e102c1054bbf854a0aa412e8092899b134c42a84cc967f2cfc5df817112b12efe4a48b3f82ee05cc4a04b3189ee2c5a439c283056e022c14c8b4b167d02ce05980c285ff0b2c43942c985922cc214dc29b05320c0c5df40f585fe03d2601c283056e022406c80f1195615742b085710a86300a297c5030a5d33160c08b888b5b16b443e4c65998a1eec16587da96df0d8425c8b229587103c56142ff8ac22dbc2c582ff053501ce1ab807297d30c8c5f44bb982323192066c0cd177133861f584e699bf100413e4cdd83ca128c2694a9786162a5a652c071194932ae0448cab0531336e1fe84ee99b3137c2774cd78b4a2daa66ac67d02b51c2e02a870a99a70fac2774cd187fa056a667c2e905ce0782666c05116cd332e21085128bb30fec13d45ad8b5a1762664c013003208dc04982a699270fc427442b38566324a663c12303d130be1728c2e998b0b2416687bc99870ffc13b4cc18396253265fc1c3106522260e28888997b01444284b3180aa02b2339c1cd16610dbe1b78c1f07560a043394cbb806e09e265cc0bd0f15006e004801b0185138e2718530939b05b44e64cb7940e1d3226ac30b054d0bde17b84d5163532d62638ac4996700cc5038ab88dc3131c370489d86c22272658c21b01ed32be1e083bf163132b601780c49957163c2b280f08ab315642894ca9873210da2cfc23d0b3d0cfe19f80f6994f0b240574ca58092024a651cb6300f5328612185af16c6311c01d43018602116c1698345068e0a9418b852e971f0ac45c74c9f81122b6656c80ea96bf2d7c075459b8a8e166a64ec3ff02b517060bf85c0898b0f0412244b5898a12d41d54c9b85a62dd264cc423122d325e19982cf0705105e20b8288992b0adc2c64b9185820a0c5c84ac5865a2b12649c303052932461998255059e09e2644c2c1015d160e2a385828a770b1c0e1853a9523106c148452d865a2d8c63a436b96aa3222127c2cf04aa0ccc1278890867f2a7c055430188b60b4c2968a9107050a5e1b5828301120adc14b80f106020cfc2ae4c8f80aa22d2646c1651415322e0f783bf0995322628e851b096610ca58ac03116292ff61c78bfc990f0e541d384cc990b0544041815a90d30e7411b83a3047221a2641c067190300fc0494c7f838e08c25f1c03917c531f61238245155600b41dd815a98f700d40984c7980ce024a63bc99500ae056a567c619155621aa272c4a509c9013609b8139009a2b3a63ac32d158a135438b4c6d84e216bc1244c5b93ba21f239dc3930e7530de08a8119031929be0ad8c1d14dd2276263889c94df056c0a883d714dd2de609180da84df09bc5bc4be5816a08225eec40f08692f5e1c883a1099926c601f805a918b26c406988c49137054c44d815a97670f140198ab8975b0efc1e082fc974b0e4c1d08434974311440458af497130f0c0994b8582ba082a58ac3c7026127e65148a2102e227e2582c4f70a392c0e1288296952b087c5394995932a056a53dc1cb0455287e21483aa93432144091899597ae01724c5c087038202aa4a6c21f0455249613e8bdd04f5227e15482ad04aa0b7a44ecb1b065e2e1244dc04302790bd619782f4912f086c40d453b8896225c29d847891330b1c22588970a7620ca44bc44b15e9224e00180050125224619982cf15e50a5e141808901e22ecc14b488d9402188450f488b9342262c0b589949113108c23c4887929a0bb447f488587220e64203488384fe09e41dd8ab890ff00fc013805e8dd314ac3748af48beb17d42fb801e89c313840f0438586660b3c1c24073868a01ca429c40f10a521f626c8a7a8c430594310487b809a31b220ec06b0839048619a8b468227044c0904537894a0e841cd8465094e14da38bc32d0e2d1dc608487708c33079c30c487986be2e7a43bc4fd10d90a1e15582a904ba0a1a271c4e309c213fc584853285430d6c039c0730541132e0f781e90946132a439c055174921c625d85188c3b0ca4192865e8c37186c30e84230cd9186e20f84250c3514462e985c50a2121ae196835d163121a623182ac90cf002c1ca8865829604ba1acc3590a392186492893890bf0734118411d823a24840bb892883fb07f41ad485d89fa147242cc235046e2c5242ac33105ed214e0be843890a3048c0e3815a909f193c5b3860481a3034418e484b847a18da329c653047a198241dc12303d520d66318435081614ba419c2c7171116ee16885ba8e2f0d7417b467d87da2f922fdcb6b160a03da1f3cc3716d50d3e1948089057631ea1a6c5650bb62eb20dec709043219da0a4c3c1157102760a4809d049a06f44338869106a059c0ba88650a4221aa1a0c051015d06f61a7834d037a0f9c1a085fb10b2089c1b78373013221422fdc36f06e6026442e4341868206f404e87170bf6)))) (q (q (ReplayFast.packedGroup 6 0x2360468451043603d252dcca70b49168e22385a28a17142c0744a1b84262c4a4f9c08d1961269605e89bc8a6b19040098019012e17a429a89a5060617cc06c80f10ac2162c4f98279172219424f9cc030cd5269604280890be60c0e07083028a6b17a404580190026025c4f985f30bd214d4332897f8bd20aec5b585a50b0a2bd229ac0e112fe044410e8107063614d43378451042e26924bfc0df1306088c4bf49f38cca17a44e6c2bb011203645cb8b6a92ff1144337497d8016004c02e82d70c9e015445948fb92fa25fc0d789828c9b002c009805d003a16d406288fb15e2193247dc0bd11f5267e5118a1b02e227ca13cc235001608dc0098333133e0b5413c465f847a197a4e0ca29147205a4529427980b609e230cc7170c3221aa4cfc235046e0ccc16a8cc2932301544c883370c65264611a823700a2015466f8632923f0cdc608465d8bd20e8c1ce846d088e118416d8a5a894b267c0f98990823b047425245f5846a002c00e8019002617ac61985f48cb70b5442c4659866a2d3232bc2350cce30cc32f4655846a002c00e871710d61304061463586be189e27e86268bd317a431a464b8662130417d462786e6038461745e98bd21962174c14f05d117a62f486268c1f27344e045e9968e19542f4865b168a0d7c32b8603817a16022f4caef0cba2d1c32a800b003a031405e864b0cae180c25583250886164454e80bd180a17a410b8109123d180e0f789b9041e180c091860e8c970c9405e836905c208d45338b930b4a169c2d484ab15062cac69384d90b3a0354301805104c62d9c3254b47846a30cc198865b0c4e13044358b470cae19745d4c32916b12d0e06c8b4316252e0e055837886b30d241ac4b3789fa3172164cb4f0591287e2178a1e96070f1c66e4aeb845608c407f8c8089c7087c271477b80ce2fd45c047778af20a323b7c767046a30ca3b3c331175114de29b81e08e8705443b3815a8487090c37681090499090e2a686ed0eee2bac3a182430ef51d0e1af87430ede03641578b5105a61cdc581873895d71dbc236874104871dbc1af800106da2bac61984b9006e090c2d985188f030b1c19f47778dda2ef4085476f849200023a1c38916ea00022a6c54d0e851d6e08485b48a9b1e042a687770652299c2d385a915062cac2b18b370ede02f4693844305fe035411d84ab199a1d6a59bc7810a9a1ddc53385a916560cc42608b370eb60bfc05d8b8305f52cde3c084c1166e158a2a6c54d0f011d9608486ec8a9b15341264697866a336a2a6c6ed02121a5c0008b751a7615343ad8d370ec9153606c854d05fd34ee05d80bd0e861dbc69cc4c115891df62be828e8ecb0b3c3be8c030ec9343e06389b299530b4c1c54b3396662b825dec10919521a5a136c32b04da349a575caeb05f200025cac0d917292cf619a8b0d05aa0fec57f835d09d20c5c5de42ff86562cf207bc08705fe03da623cc470c2530c608b811502a5305e07f8098977b09dc68783c5186109be18b84db1779030627480c104dd166e05e805517d2166c057433f81b2021c19f451789be136c28b4bc58a8e2f1228bc49b182e126200dc36105c630cc25c82f909d22b5411a83bb006e006c18a84df09b602cc1d58b550a2d30a625d8c28979300a45e44c3b80ce298217fca9f05fd30a661d8230867f070c19f4bad866213ba50cc4dd175a30a42984999942626640d68a1884870b8c61984b905f2090c28c80b3155e0bd269bcbd5161a0d740004ba9986612e41b08a0717512fde1688bf69a6b0e6c2034ca9800204246544d339956342227bc10b0b6910b61b084f7085934c616a8b74961312bc58449d788a221ca28bcaaf0a2d273e2048483087127165df80989387058c37649c1938227140b789c2939b273c0bb89cc939f273c0b589d68acf12342b34865805621922bac3a108790ed60b1807e847f0ccc1678c3f17ed044e1da823f0aea044a697c049012d34b602a82b90151269e4d3831c9a57004c00c80968d1b083c3464d29838202ba693c0bd05e11d4626e87509a4b0cf40754d2386ba0cb407585551656035405d8cf70a5a22b2606ccef0a7e3032690c11113b1347e013805d1a3b003403d4d1b817a039a68cc4011a1d0ace27982b29a2f0d841ad4ca781160a6a4efc261047a0b0448a8bf313bd2d5e18d8b56993f036464f4b8582462e12209c055194d0a2620982889a2b0eec2734d13871e0f4426984e69a230cdc2784d0f866e09fa686c29f08cd31ee1e38c7b040a2fe40f284a315661332685c3c718f5342607085030446082a65aca55145206bc50a4ca990ee1a22124c4c706c232d443585190a3603041e084fb04922c3421c406980d201ea350c69d047a1a82504c1c30fc507160e2870293f7143c23e49ef871e32a2310c9ef0d16188450c49ef93f628240b489ee9a0f0cc41b08cfc9883087c04d4b85838e21440a9804318811d3e00f8abb1709149622a8bf6860704243a742958b0a277414a83030a491dae212841f0ed5332e1078cca9a0b299c62d85a496d3088c5b44d03886221c2680c4dd179533fe26e852e99fb146c27484eb07a62d5267dc35f19f310c442e4cf786ba16bc63a4cf3897e11125d6c4dd0a691d365d682fd16360cbc3a6492984e633ca490c00d000a017a48ec00d000a016a252c921125205bc48e449f893e) (ReplayFast.packedGroup 6 0x29404f88f28d1f0e3c5d7467f930202cc34742e585ca2b822fdc22d043e17ec2da81cb038e19fc396871f13a2273c3438087130a02644498d0d047e091c3a9871293a30b1c4f1467f845a072c0e3867f13a20874340467f8bf608b40e581c70892279c233867f1a1a0b3c10e898500c6021c463870f80aa19e233fc38b0b26278c19982cb0e1d17ee11682130396071c33f872d0e4e0b344e78687010e17ea33fc1c7045a27440e5821d0d02341433f49d189b2084c0438b5d130a15940cc85db139614ac0f981af13aa07e44e949c988921c9a055c2cd01560dda4c1c2cd08f923ee4c181bb11f5260e4e889c9035a260a531c0e1041521ce233884f049d112e225887294bf112452f49af840a26bc1054a5f968220ca52ec17b1235296e2818ae88ca7031c32981ea9487058461280e506b50a8618882a0947b0cdc26e8b64945f0c442088b288a2f1cd40e6851709dd273e10e822c939b0b4c2c949bf94fa2fa2326c2230c9926ce01f829f012f01c404b427f890e122413f43af875e298a361c38f0d8526ae42789ce908712b42544101823207e44214047863a011c08049a989922c6a4d0c003178d23b668588ec930300145d8497f80aa02ba4bec33112da12f4273496d87760ee458c49499746041a164c2c90afd2516003805e9267137419a8121077213ba497c04917b523de5f88a1491db2acc1e384cc84e309c4547489982a6056c021c043170d05260168148911302f43d1488782ce2562434c949126605bc4a0485983922b3c0ab485585821fd2427c38f0722118a41cc0130032024a3acca5f145e06bc50b467186462cba336c2c117fd19a65ae86ca8ccf0d14152466392ce25d4145896e8cc301c404945e58602089219fc5e50f560cfc353465f801e0054049465d88c62b34565465b844e03fc085465786be318a0fec1ff03f9194e05a80c48c9f221c4a2464d81c2304a122c24517f63452324cc0717d918fe033829f1a5d18a62448b1e8bd3070c2f4427d864209f215cc32b0571044e01281128c4f0c94693461d865a33da2fcc1091665110e19284428a4b0a1429245cb8472172a2fbc869011101ce1a88072882f062c41c407780ee105a2fac1c1049917be66a8a6e8bdb071c4d045eb800631da2f4c08b1131179e16388888a77022c29d45cb999202222bcc35f150914b61ae852c8ab30e3c1cd84df07da2eb42694513858a338a075c51306760ce42ac80ea8a270a3c5af8579067a172c28945e5858e1eaa29aca3d148514be1d88c7288cb11940d181a111ed119649781a911d9118636f831b16390d9e0918be085730ae41b343a786be0de6085838885cb0c345b6426d856e094411e826c85af0c6c5e542bd85da2422159c235001600740618c8705f509f605e8b9281eb0d8431340d78222037a04ac0510151023608689b2811317a429a827d011a022404a8aef0bf2035c32d82b70bce19542f58451171e161c2b88283047a0a3206bc08904fa023429a809515de17e42f483a3073a17bc23084470bde0e8c1ca82d70a120d7c15e8b230bea035c2558a7e812b09f40448535011a17a41d1839d012a0acc23085f9012a17bc22380f485af10d41d38a5c81eb002c00e865501ea17aa04ac65b0016006403d810b0c99022613e85e90032004c04a80890016006403d88f8857b0db411c82e506be2dea159c53507460e7426e84650a5d02360468535056619a4577863a85670234159827d16b617b2159c08d04fa14d432b86670bda036417582350c3a02f415980f30aba157c3148a83165612ec69380d500a2197c42742b3843617b213ec53504fa0acc005801d003219540628637017a01ec48442b38032004c04b830284fb023431d821d04fa29ec046853515de19a42f483a3073a198c23084470566002c00c807a856702342f48663057a0b6c4b6427d811a14d45778669043a17a400583a300320e7403c8d2b173209f433184610eb109f618d808d0a6a17a457f864f057225f2100c29b19ad03d606280bd137d023629a85e901ea0804045897f057609f42fb8cff011a19c213ec661139a33fc2fc42018402004c00c809506ea17a411a823705660b5c19b83fb04fa01440458509057630342fa832106f216c42a380a8856708d415d8859056602244d48981046a30cc1ba810f15de023432942b38a1208d400580190bea179c11e807b12c508062f482b3040202242f2420186ea0b6c0098019012a08042f443a7883e17da159c37505b6004c00c80950bd20aec5778201011217bc32e85f884030aec4d540f58a6a17a41d3801d0032004c10080e11a020acc10e80f50c7e13f41048097020e07841878b568c7f0aec338866d16d6111c52d40f5840203d410e8c2d0c1103d610e80e101e90ace29a8d01040217a415d8375046a002c11b80190c8e30cc31b807b06420de42d385b10ae2151c64a884b0c660cdc15983fb04fa01445e742b38c9217a41d1839d05b6118431f844712d90806100837505b617a415d800b003201ec4b74201840217a468082bb16d6169415986488cc30aec5b582b30b4908062f48d0105760ca45b585a50b4e154c2b88a830402198414180bd08860a3c28780ec8cc30acc3304201843a2154198823507460064260822b04022c6242ac23500160e9c00e80c303c22ce442a40f5874e007427e8c3d15cd)) (q (ReplayFast.packedGroup 6 0x108c2a6405380a60e1c0d280e1043a0424181810317aa0c3c067838b05a608bc5c08c27039a1c2c45241a580a60e1c0d28b5119f601fc12c81cd063d096627e835f0a3a109c67d850904862d4412c8c2d04260a5c271869707fa0cd443c84df11360b4c08a80890dc5138e27e835f0a3a109c28d8cfb0a12090c5a8836d09c60b4c5e185cb060e0c2c521861f022a2a6c4f68357183e0a9c25a88931711138e3678d290a7e2a74334429780aa138c35e80bb168509663858063038222aa0d2c38700a606945ea8259039a072c2d64259870e014c0d28bd50dca172438e41a580a60e1c0d2822704b20b4c14b8333161a08fc12a8345054e224c5f8888313620ffc2dd8be302a50a5e029838704b20b4c0d28227043e0a5c2868d1f15ce1b22289c53b0e85143647182c10e390a5e02a871c84b30694113821f00a60e1c289829706662cf416a871b0ce60ffc12c849b029210a412bc27704ae11aa12cc3ff14ae09640ac4297834a089c10f80530a1a0264367829700aa0db42de8d1f0d92253c42688f906fe066c03b893e8b7b0db446a883111c622ec0cd837f00ee233a14bc7ef0fea1af427980d9052d138e02886c0834b16f40298387034a0b4c2718333161a09541a28bf9054e05744498c811105138e1c38053185a1c2c03182d306020a4c2f388df11c60b0410d86bc834b306c0e580890d9a069458682d5068e2fe4363852102be138c24b893508d5069604c8c2d03961c2c03188bb11aa069446f46cf856e0b043f746cd813230b40e5831f05aa1b264a788f9014625ba363c42f07e6126a18fc70b063d16f6029838700fe00042de85128d83070444345bd85a630b42de870b00c622b4459820f10a916f61698b0d047e095453e8bf88a27026403f88f90a26021c36645ad80fe1c2c363453b80063472286c8150d9e1ffc06c82b7052e327c2868544870f014c29d8771043a04241818a6d019e0e1c40785bd042e244c6278c511186324402a87f2870f14ec0298109043a29b418785f9070e16b22dec71908ce2e0448c4387870e08bc52e8bf88b5b10ec03f85ad0ed6245a2a2c28319de1df229dc0530d920d7c29d8a030f4514ee02986c909fa0d7c28e841b18820b1c39f86cf15c2070c29d84790d8216f464b854512fe1af238cc71908a211243fe46c98d92203439f86cc8d931d243648af115de202a3a4c7490e7e1b3c57085b7838620cc62d85b68ed3021c4ab8a268e932bbc365873f842a1e0238ecb2f0d791c66422880e8d8f018c45245e78ffe1fdc16982c100aa25bc68f88e28b93015448d8d1f118d16b621d807f1932090a2b6c4dd158220d2289c07f158e0002029c05318821b1c10e85130b5a15b43d245ad843a310461e88130adb085c4b08a7b00fd144e02986c7043a13f4070820903b2082c620856d14ce16942b589dd0b5a203c26c82170a5607dc0d181bb0a2516b62d68acb0f4916b62d68871045633cc42945ad858a16b440942db913e0b6a2b6c0530d8e087427e80e104120764620880310120b1c26c82170386112443e85d50bae15b42a185b903ee02bc2e485e70e3204d402883e30ed2071c0ac46c78d8e043448d807f039608c2363c6c714ce16944ee8a9d00a6310438e887d168d1c763a4880e8d8f200c36380d900a6310440484d915d91bae4ee8b3a86c7107c16380ea80a720143758a670b4a2774029821d0e3a2042029c80514ce169c19486eb043a2d141b18aef0e7e29ec029473f86c62bbc402832916b20b1453385b10a8e169c2b88329101e107c0e1828f015e0cec069873e86c7201419486eb06c627f45ac8812900b1bac10e8807100a2bbc404821709e613645c585d30bae17142dc868d0ed229ec4018449197d1bae54286eb14ce169454e8a3317522d1e5ae86ce968b17142a98c23067a1a32519ca670b4a2a745194a858dd6148c53385a5153a2a12375c6c7100e0364375880915de20125a0c34506aa146a599c4e909b6134a597c7f716b61fd2578cb5b101d2ba61e884ee95cf224c5e64ae59472089c5224ae188921b22567c9ff0a421772565cd050f452b1e107895c8e932e7436445318a0603841ba853102221d2254fcc23067a332a408c81515de204238ec87d0e3a30b44064a8596ba1b3c57786ca94672d743664a2386262e62502c87d0fa5280e5a2880a9403112410346df87c632f216bc2d70dbd27f628182a08a2f0ff428b42a181c20dcc1118bcb054229ca4abca9f1735249e4b8892702ee255a4fcc195031a32bc5ee407780ee07f24cfc7950f1a2ea43c9488d806204c2371cae50dc505964cf888d02d60592446c88d140927de1c98d3491a32e243098518919b23440b588cc936b06744da49ed89fa083247fc94f11fe24fa446c99f02ce27f20b2ca2302ca28ca2eec9f90bba323451c45dd8bba059c501468b846e08e415280888c431884345888d02ce05d44fb488d940205bc4f6468b8c421a2c0bb888c94ff0a9453ec589184a0a9a50dc951128605c4491493d888616441158a9d143524d624b83d1093512ce1b084f90966146a47fc16712b9221e455886981a623fa0b4c86902d2221c49e816982ea05a449a4a0f8342283a537c3bd078631224f3c2e31a2d1d8e063876285fb0d8417e49d5988e2c624e8c40908fe2b1a1eac3d5080d261600a800700f10d6e059835a8e3f) (q (ReplayFast.packedGroup 6 0x28e4416805f0ac514be0d18a5480bf28e40c781a3013e295405289a307a2230c5274027947211b4013805f14a2126c24a81a1134615a44d9852e8ad328e41e78021107628a41f2c91712b9017e51c8a5307f620b42b1892d00be23721d6c87f0761009e46d849b092a0eb41f2802712b90f9651c8a53141605cc2b18629031d0eb623688db14a20f3c010895d006228e40d089a311d21d2a010c8dd14a60eb451c8a0b02e600842b18569032a027c2bb89a307ca314467548db947224b446e8995090a293c52983d111b526565298a39105a158c24b827500bf06844d1805f10fe00ac0ca492d834629542428929814a293a474c17f0a5d20b60b1817312ba20b450548db9252233a0cbc197133106b60d6895c8ae704b409583910ae506b60d688db02f6074a46dc1ad142a28a40e988e9125906b60d6828b82f601fa0d6ccb50912294c50a8a29149e0a2c0d68a4b18a2268a0cdc19b1591235e54b8d1884cf099c46b44538962114a46bca4904d6235a133c26504ce236a4c9c139026e0e3c001812e907f04dc09c800d107d262e20a8baa8613045418444af895e2b524b6c39b1a2521ee1b881510e8621ec55b49578ab213a20cdc373134d065e0cd8993032e263a0cdc19b141d24d61e883bd080d223e447815a915b22b404f88f0925b06ac5224919882a24620ddc1bb134631c465a49218332268a48cc17b1871245e0bf8ad080bf00fc02f41b184ea06c2489c0ff190518a64d983b08adf15bc4d1452f832e28a2237c46f145110160c5807e879b2f8c4368b708313062403f43b18342268a0d8c4850809051e03f817b145206fc1ba88dd058a293c0a389a3036227645728110828f01fc0b18185141614bc2b48577076205ec5148c510c52292c52a8913035e0b7c50a8261028e0f3452848a58eb604ec2e0c8a5147111be0cb8a1480fb12045ec40279472009c2e08a290eb628e4018806700fa05fc5148197142a18fc45243cd88de0f32489c46d092212245288a5504d20f32487c3c3030e2192202c3d1029e101247bc8a5145123a60eb82270bf5233e1458a4a918f070c35a48c3853e2a22386c35f16091b2e02a870c8b7b16f436548bb8cb6268a45ac1b5134520ee0cb819b033a20ea44fc41f0d71069644f81a5103122960ce8a54913f109420f87728187035417f870900a22d9c3e140b3818602cc5f241d582c6075200dc80f0035223e01389948e17058c3854575872615d242ac21b12c1214e57289d8869b086c1a689f2901f058c5884763847a1e1a385cb3f0c3e32bc55345578aae150c4c5401b803603640438ad88d470be43c5445796b6206214bc2e3101d006e22b82970d461c2c00d87a88eb7066c4d146a386da0d7c385832d111e13f4407895c852f115c35180c7052e1e2a351cb6f0f211a7602a86fa88af115c34e875b0d45141614085048eb71cf410e8c570de50a5622882948d3b1d6c3b186a910aa1a74586835d0e17014c06382968d3b1a7402a885300a602f4385488d859e095453c8cf512dd1d8e0848b010ec51d6e3ad86a690ab0d8c3524853875e0d2c45a45a393ba168a3adc1090eb61d8e3b1805288af1e443c6879306c61e3c22b878b017a1c2c59e878688af0d7458684570f0d1ba622882b701161ba2422c41f0fc5210e09386cc9077295447b89a28c3b13cc665452d85a60e9a292c2d516ed1416065820a88af0d2c64783af979218721a5c32d06ba2d8c03d89810a590a1e3458286804300841d742dd8a0a0b72168c2d10a4901ce1a5807288a7115c229845b01120eaa41ac2eb13bd20c625c8d06902b01c4575426f89be09ba39dc73b0a31204e474890f013e2292408c35d065a06540c7806b1945203e0368ca2901b02ec663480b9346068451c480996e21862403c08701161b12201c96d080520165a58d2c8fff11445c7430388aa057c18142018576114410042b185060ac23fec19b14511fde43b83868caf137419a8ac10cad1fd625c836116c10fc626e8cff147a2c2419884bd07e2139a158c2b1174d1fce5a285a68fdf116c67f40e3840a038c10547a5961e1cd23d1cce714e111a602582a3012d03d607a84688dcb0b8c6578ab088d313f4070885706e60d8407082e305f230cc01b84b906621b9423485b3155e32bc5948ce107551c761fe871d09d91e0615380888b370b042cd4771861e2e623b5c34916591d261688525183e12d2184cb2906111c7626f82598392096238dc0bd12111c661fd85ba8e1726fc07646f185a6238a14bc0bd1371081e26c8206805f32b401782968dcb13f426d81dd10851b8e62d853e8ba3048c41d85d103d11b3e2758abd09dd1afe08b811502a1167e12882b10b0a2dca191c3230b3d16f611e86be81bb03742de8b7e8d9b0e3c1fa889a8d93250c4a581b912591b1e22086748a63072429840dd8a060372360c4ab04f919d633a8b1c8d7b2c9c58e4697844629ca33ac22306362e62334c6750de2151615b85448bdf009c490807a8bcf063c44681908b93063c58a81908b7b116c04441f383e6265a2dbc4ff17d516b651881f5142514c621783f5093514362848cfb04850b5e08882d689c7088c29840d78446035a150c4fd06be0a82225c18d02be17ba20cc1c308950e1e02987d4863f11242db4303850a106214bc01500f509661fe8123113508be625818e834b) (ReplayFast.packedGroup 6 0x15fc5a78412839701343ab81cb14ce169c5a2847c8993083c07640cf8ade1cd2055c2c5015d026e2d38553017a03b2026c0ab009a2bbc39483290a06088460d8aef0136299c2d48b2b1a662e1406780510cd6035405d84c881570134110809b059a15dc28380ab0e5e071c09183770b6216ac2a385b90b2d167e5da87428b2f070c16444c99a12057c32681dd183a048c0f7836709922ee435e40ab809a070c1668b6b0b5616e405580850cea11044194583859a02ba164c14505921b1a2bbcd330099141e283804c8ab312ac05d81ee81bf118406f8d088a0f08843a8404d86ea0132138c3ed12ad05b66368270819b05b406643038a0e0c0a297c0530d6112be26d84ae88fb158c0e6824c889730dc22540c9819219fa23dc85902b1040620a8100862b0c5451744778ab22ff2238c2dd0cfa13b2026c04d068321dc301805285df070c4c140ad8d82014a026c04d037e1d5a026c04d015a0bbc2a681890e550bbe056804d17521dfc3968189843a315a056c04d015a153453385b10b56151c2dc82cd08ee315c0e38123028a0b24682899d036a288441281f90ade07aa056c0ad17521cc410e8c5708e102b653385ab0b7216c42a3856f09d22b7c1f1821d1732021404182cd015a11ec23e805103120bbc28781b914b10bbe2748a1707c627ea067c21d0246071c3a18c85019d0b260428add1909051623d83e30682056a067c0cf173101360e0804c814f083c4ec404d82c601340a280a7041e207a0a2c04d028a299c2d289dd10fa20920a2c163041e029e51c81d3028a2762026c04d043a273c115852f028a083c53385a70b622a0c2a380a7010a2e6418d8adf15ae12ac17740a786522e0c16480a7055e1fec028840111ad05160c48ae5028a07d450a452f865208742b78adf17320214297456f895613042b4c27d00a514be1668b82809b058c0e9821d009a083c395847794ce16944ee887d0e6501361b988810b5a06643b8804c88eb0b8405e86270b3a098c06a44738b4a169c4ee85531a4a149a238c3ad0f0511be25f8c2a888b299c13e85a707cb2d143eb43cf86521fcc1bd43ad86ee169c2a985c5153d0bbe2218052851734040854275970e0562139c59f0af9099e0e188d483fb107c17741cf8b2e0cec3bb41bb97f616fc27441b78b060a420d8c055191106b619685af008b01740208045151906ae19280bd01a9037e2c480de8353028c451419f85821efa0cec0550e2506266908021833a00840c4895c833b28e4010819d03522fc40cf41a9982a23720ceca55033a28a4290895c833f008450a819f0352120c0d541a9942a28e429788dd033e28e401084811251067e50a8021033e06a40d5c1bb14a906a60df8021035231c40d58a288353268c0df8021036e291457285fb043e26aa0c3c18703a5067e50a8a390a5e285440588dd147224a40cf8d0d043e29120d3c16317b1065e133819683470e3c1cc843c83430dc40fe4197949a23641348a4682e7011413b416d846e08e43c04147828e23c209dc40f0275051e4a080a312a90506006875c827713f452140db9202254c176895a809312b439d4043877e1112010c13b00860f94021802102762a9451c8a55009208c411581a9032e268a024c043004205b40a18a5114a604ec5528495147211cc2fa81230f1d010e01081410086051c0b681411472008452a817301b6069c0d48a451346012411841738282008409d8a3914aa06a42b74147828200840b9804394722fc44d18043028d05ce0a08a0b14a628e40b9824d032a008452a81a7035229144d1804913b105b60a08a3900420f7452a81a91241051e04f88dc828304ec145895c827f058c0e7413b8276294c010813f147211cc52881b10106268a09fc1a104e6348209dc13f027628a401082731472067452a81b117e2268a09fc13f145200844528a38827f00841ee8a290276050452a813f14aa28a40b1895d00621d2c45a414194a628a4505816d0282063c2b141419452282c09d802102820f7452a414194a605b409fc1bf0ac617ec0d98ae4827728a4010813b028e04fc0a08a391382237412681b10322268c2e0863f1251051e09d8a5314520084505816d049a064c0c781450392051c3ed413b945200840d08a39034604ec3ad41a3834223dc51c41a180420f745148a5513b206cc0da88bb1489012602480ff18f1065e07f8ca4804300846908275075a257451c8a15034606844d181ad147228540cb81548763058c0b041a3947206844d181a3102a23721d6c27508de28e20d5c1ab10a509d6690802104e7071c58841b18ffa28e20d6c17f0b1214ba0d1c1a314aa02945278027890a009a02fc8ad1281009e1e888c2804306b450a805f04e6257451c8a510ac6009c52984730e06008447481b084e706b450a802700be29440108a3914a611cc38181b10056058c4e0812f08ee25720d8ca3914a6282c0b98563032a065e0cf81a1148a268c10e8c82804328e41e78021032e15a44ae419782c627044ae8477105500865298a3908e6008202fc1ad142a009c51c8a53105a158c02f88dd04e606c43818197032220541d841978e0608ac118856302fe244c0cb41b188ea11c452781b114a909ce02f88dd14a628e44168563032a09cc52782750bdd09ce1d68273119d017e0138a3914a6017c4ae882d0ad323a42b1405f94a6))))) (q (q (q (ReplayFast.packedGroup 6 0xcf626f833719a50ce610e8c1b050214140ee81048643009437942ef821a0b2216bc55f165606aa168ca010d090b262fd8230857f297c43e428f8e7e1cb213ec73f1041094e2158433165233820e8c129000a0cb41ae81d08467005c004807b186d08be245881084432c8c53285188423239c47082ed1181037607280dc84031e843da85e90f5d037600a80dc82730e4c0f04137827204dc1cd800f03c107de4ba850f12f107660128722838b00640068005002a07120e8cca313f1072e41c85f680d301a437241c598361d3a074c18d032a057c21a40ad8652170c533409b83c62aac17d408d80a60c842ad809b011a0094353409b80a60c841bd85a5153a026c0468025188202b45ae86da815b014c190837b0b4a2a74602809b01d2014c190837b0b4e15c42d289dd011a00942f885f3015a136410b82c50d8a149c19c860b14d2106c2de885d0a320d143a440e980a60c841bd85a5153a2d74012808d0da60094046809b1882341436d408d81d2026c1ba802501ea02340294187801e2512074c09b00a600941ba810d011a03a408f408d804a0dd4046411f897614e443881ef046205340c340cf93a22b340c7409b823e0dd40128053011a014c1908375004a04341bd85a7013607140678231038e072a067c553004a02f426486948137014c1ba8025021a2bbc04d80cf0459026e577802503a207640298321004a026c5ac86d68137014c0128321017a0dec2d3855304fa142c2d585b90b522cac2d289dd06ea043404d850f0bf608a410985290d0e0bbc36f80d48137014c190809b06f5074601281d103b31b5468286dc83a3014c190837b0b4e154c01280bd09921a4c6828698811b02f404641cb804a1a0a0e2c0250db1033e1098ce5004a07140678686838b00942e680cf0d09047e5e98052811b031c04640f5821a30a2074c0bb0b0102ce1ce83a308c61a2a056c08b0401013608d8b48809308bc0ca402580920dd416b8049004a1e44012804906ea044453385a50f2a316c3c786230c4a267c02687671a1d012601280490a0602b4110876d0a66116c3d184e10c9902b6012804904421d4467887b1004a299c02482210ea216ac2dc85b10a8e140c3d586f5059a0eb43a081c71a12070c164817f024a160c05988688093009410e80e901c213f41048ccf04160dcc02480f500fe02b41b0813b0a3902b602980c70e35012653385a513ba087407080e909fa082c0128049023e31645b780ac809303a4012804914ce16944ee811f8f5621f43d94049843a038427e820916de012402980c703c202f44c28908815b02b428c40f58ebe33e425583610ad103a601280e90f6a03a407a8025043a30b437b40f581d2009453385a513ba21f43d640e997520094074821d185a1be2074c02517521ebc1d68745004a087462b86f881bb05744d740c38f4614da026c0bb017a1a8a01ec2170c210096026837501c203a427e8857004a088c5b480dd0fc60b0c08880d708c22c7c4f14025807a03a453385a916560ca402680251a0621dc1c380bd057e03543df870500a2048c0e48c9c804b03a42848a670b4e2a0c01e8163009a0dd408880c310ee1c144ec83870246271c1088627004a153c08f40c394ce169c2a985a513ba03d40e280bd0186085c26c8a3f0a4d071650287d881d303a402684e281d3013407481cb009a00f40e2870901861f6426083310e3907160e5804d14ce16a459585a50ad60ca401e84d9042e07141fe81230392054c2f58743026a01440fb80d503b220320e5c04d039603a607487ea83970dd4026811113b2299c2d585b903961fb43f380c30fb213044f484e90a1e0f8c17740c394ce16a459585a715060ca413e80bd0c4e12ac11d80c2839701345d48d050fc907161948b590e0d00f6699803d009a09340e287f714ce169c2a985a51a360cf42e787ea838b299c2d381cb01d30ca45ac87e8807b03840e2804d007a2bf425d84fd01ea146442b84270e12136437f8a670b522cac2d38a830b4a0ca41b284750c021bec6498afe807b0714026824d14ce169c01e80e903972d143f640e98662130453385a70aa616944ee8ba9042e136429585270882114419e87cd01ce02ec17d8b1b03de0d145fb8aaa807b299c2d3804d049a0f94026824d007a0f3c3f6403d809a09342228a670b4e2a0c31383b3046602f417085a9165616944ee832906ca03a41078643042e1364295847501aa1674293844f089a114401e84f504a503a605e8a670b4e154c07485cf0b4907160e2804d0fc6072c27e80e1038a0134126837303a2342461289e7070e29ac2d385530ae20b0c211828f0676346a0e8c04d14ce16944ee887d0fd5072e69981ca838b07445b480f50976071402683650652299c2d285a70b522a0c59582d10fce1f4c26c80bd0c4e035423a823b00a22d9c3de42d194ce16a459585a715060ca425d8d050fb202f431380d5047601445b382bf0f85074668081cb865201340e587e716b21f920e5c04d049a074410781ca83a30dd4690406597da019427441c5809a1c14026870314ce16944ee81c516d2013443e8708839734143f641c5809a1c1c026824d03a2083c0e28a38809b013457b81ca8577087453d41cb868201340e5821d0eae0ca40df8c1b0e5e104c304871115fe0fec18d84df09d22e64587808505a22e0c15d87148827) (ReplayFast.packedGroup 6 0xd741718335031203045b8819d0a06137456d897d044e05b443d856281832dd469c84c101810676126814502862c04084824303171a245ad8744831309340a18145160204241ae886b0e2e130405d8689172a036407387390aaa325c59582ff0e6d05fe1268aef028505ee5f9891a8287050c3ba8025188a1a520a9c69116b61de20a1c143028b00043764143828a090c5ad81430f0505162da824d02121a520a1c24d043e2a54196835d070603bc59a81f0824f27040b38175145503a601286388197046406540e391d605dc47a409b83ca026a06ecb7113a9033e485891081930b5c589407789be2ba201ec36106d5003e01e84fd00ee2dbc1648053001e0d7c600810919f6031c42e8b23095612b40648227127a02f44db81c30d49003e01e84fd0592303c42b807716de04340ce82bb043a04140e28221041612dc25d815f02f605f442e834306e631ac0078007003a1e8c53880dd15722ca412d819b19d2198a058cb55183101de03b80cf059200f4058835f021233e436d86d310fa070c22485d70a8616e435386830246071c1638144816301dc164810d004a0aec40b81c30e46071c10e881d102e112410b8a3b01621ea2067c0ef007a310427e80cf06be15e459184ab04fa086457d805310da0cfa067c0ef05dd0326115817d01c502c6091889907a2033a03bcc41007901a616282c705821fe2022c2170dd100f6022803d00ee048c0e38189066a03a2022c189007a01dc09181c7008a2534421806901920cb41ae80b1000616bc3a14077831201dc01e81c7129a049c0a183350f6a18ac31686a9180a15842c5873f0f5a2cf428b82d30f362e443cf414380ee1ec2093c109043a08a2058cb7506ba048c0e38b0d1022122c2f64077831200f40e38077066a02c409180e9824a096419a81251136100419c80e8824b0fb466c40b1831201dc01e81c7066a09c4058812507fa210c63781530e2e0ebc4d0813d08f50496058818900ee00f413881c70462042419a894d06da072c09382e306ba2dd425783af06962a0416c86bf089612f414083ab024a0a141ad82f6824f00f40e3818900ee09c419a82310162253408481cb02fe03a40938153028606ec0638053031606444e88ba509a6259c4bb85350eb20bb44da418b807a071c0c4894d00ee08c4084822b0162014c19a81cb02fe09c4074812702a6050c0dd81d1186e0a040af867d165212a44b384ab0d422d6c0c541d1866a054c61b81bb018e072c1b68ccf160607e40fd84eb0322136c59489d1156210340f0875906fe197c4b382ed05521fc44de40e991360fdc074417f84e2347c19c853b0d7e049c092817f15760a0403d820d002a2c0c0f084db09d5062e49e86aa82a72ccc27740b1831201dc01e8271038e08ac109823102120cd44a6836d167a100448f81cb1862226c27484d709b6049c25584d307560a041ae815f052e325c0c8841b040213cc2888b8a80ef062401e81c7129a0db40588123008a29ec421806901920b8c1ae8b7505a60ce403b818c81930324265406987fe0842022c03d0246071c0348153065a0d740e885ed08060f4c1eb804502a1054e01e8123038e054c42885eb111e2ed46458b7882a7048c1b380c998be167a034c03d0246071c19980c903a20d741b6881100d227e2064c03d0246071c064812306ce0fe46308a6101d10326428805911360e3c3478653099502c60c4803d038e25341b681df0466210c0ff821102a604940c5832d06ba02c41598b7517fa2f5c25082d301920bda0c5c153007a071c0c4894d03be210c0ff821114f607ac084836d00a6133c0638aa9045e1ecc147837f05a601dc13a818b04ad09d624a81911a3e14ec13a428f838e2aa424d818b0f66095e4b38b5b0d41054e01e81c7031225340ef884303fe084453d81eb06da054c44d889902b617ac16883df07c211dc24c8bb517a20a3c1bf82d300a601dc117c8a1112a0bb44314211961a0ccc16a835d0ce6126c127889908122f8c12b41ff8312077c53d803d038e0db41ff81ff029e0844171835d16ea0b4c245834b00ee0642108c053099e2aa40638799042107fe0c481df007a071c0ff822f16e907fe0ef803d07d20ffc0c48a7b038e08cc0f58109129a133c19c8195031a11fc24581ff03f21a2c50f84a909ae31f43d9896709e62edc35043399a3e144a168c88f03190b3611b823504ed077e0c481eb0212077c109833e83bf315c01e40dd81ba05661408abb003e08240ef850481630cb4171836d18122b1400780b117922f6c0ac428f98122b140588a8c83d731fc01e419d84621d5c08640b583de02d40f54189833a062401e419d807a071c0868230807b0b2401e819d051e1c940848a7b0d0a084c06c8b130ac2150c660873309b2081c2208087069a1c5411f8c4d0e210a3e0128cc10d0a2e74399419d807a0b24147810914f63304109833d167a018c0ce86870cf21c3c26c86e905821bc433d419d96b62c4c389819d07010a3e01e82bb05dd00f601e872b05920a3c39984d9059a1c9408482d0859b009416683e70d090a3e577872f007b00f4164833902120a3c340831f0d0d0a3e5ad828e867b1a0c5ad873086730b2401e8aef02121a0c39f8728807b0b2408680250682076439387210c0a085c607821d064200f44278339067a018c36588de86832bbc16481d90219)) (q (ReplayFast.packedGroup 6 0x3c01a890d098e12ec54d83c7028604bc002882b155a2cdc113891a8287003c01a83c7025e0014415890d098e12ec54d8c4102860d6442e811304220d7c20a8183011a25dc4e487208307003c01a83c7028621744158113025e001448684c709762a6c1ac8211082a0d141158993043a000c08a8495012622140f58465030623ba0a1c00f006a0f1c09780051056000455688fe806b003c5518519078604bc01a82fd082e050c02940db81b6193c0ba896512e60bb4483421189fa003c42d40ad89fa02b201ec41502d1002e005803c8163002c05840cb8016032a103c00b04a5056600581588403002c62941ff801611c20cdc00b033507ee005830883ef002c2db41f380161e920f8c00b07e107ae005874883cb002c59441df80160c52080c00b0201074e005864883a3002c50f41cb80162d4a0e3c00b04dd07160058a188377002c21641b7801612d20d2c00b06dd06760058c068327002c5aa419180162c3a0c7c00b164d062e00584fe8313002c2d0417f80162a1a0b6c00b086505a600583aa803f002c00f416182ce23220a9c00f13fe00020a2caa10181050e4bc82bd12cd047e007811f000104ce00589ef086e0e9420485b6824f24ac4ae817712e9047e4ec89c702d6274a08ec2df122903c616382b7058a2002014c0291975037621880008023004431140b3891e0302044c07b0181020608c8115186e187c0004079831e188400040118022087460d401180f2005c00885e10126021c04080790086003c00083a5023204541cb862b086e1084445408180860e9408b839f0236310431784630892129203cc00f0002005c08d80110382306c10e85e10126021c03c85fd039a07ca03cc119022a045c4c6898f02d6261a021c78f00f21a9402187a7021216d42fc80430f4e01e43528109001e00043d680c71112083c4d640798f1e003c00080430f4e01e41ae832d01ba02043cb8c970f3a01fc64f854502ee24aa040c07900861e9c04080bb158a1c5c1e2823b16ea0abc196835d001e037400080d904c20cac02a807f02da348c38588a7037e05dc0db80ae8103036407380430f4e15442aa8a9d165603c460582ff010a1e7453c879680f301e43d788890c2901e63d58aef0f1d011626c80448087009462286a4803b002c08c849c8033002c28c804306be0cd467e4013884a10ec03f89588017004c00580890cc9002e08f800f003a020411a800b074600641ca861900f2050a044c013004a31142f9401d8026022400e86648113004c08f8025188217cc33783e7040e0abc220868a8103049c0998647001e00040598089001608e41d18237072a05141698a7f087a0204089811d039a04ba0a2c133024e191c00783a3072a10dc30d81528267047c0a2800f000204cc21083a3072a049c21b800f02a702044ba41458166004c13c83870c82194400780010382166a059c013016504ce009866a824f004c00e80b38cca0234320401d824e007405981ca803b0074059c133001e00641d184fd016504ce01286350c75049e620811f80261902062c35f192d02ce0b080ad843a298a00ec08905a6172a009c0b3002602ec11a80bd0c6e192c3124013802602cc3004013816602240058013003a014402e833708020b3415782cf0c760ca42e3401d8166264400e80ad0c7500760598089046a002c00e865519220314319884b117d02ce11a800b074600641ca800f00f22bbc0a281610166047c32a8c33086a0b7c08981d3080233b44338126823f2bbc0a281cb0bee003c005801d072a03140a98133025e05a408f853901fe05341154169872a003c0058153003a0314577814503960e8c00c816100f210dc089886502d2042430d88c482d3054c1ca800f074600640b0800b00f2044c432812f029a2bbc0a280b3046a33b20a9c1450746003c1ca8439024f003c005801900f2049a0a2c00f0016006403c808904720e8c11b816102a6172c41c81450559054e1d1800f003205840058079072a08740a98113039a04bc09341538456123c241868a828b12042448112828710f4093c3a300320584060411382d2064400040f5824e2704510816f148103060c9811d0001008611d8a9080371cd467f846f08a5000612681430182044c0c48617028a006c01080010a99008629c80f504960082000c563028606240a2801b01820004260873506c61dca0a2c0c1049a050c08981890c2e051407a854d02a6038410e873d098208d456b84af09d2137c1dd83ab081601fc0fb4153818206240a181450226185c0bf80f502a6153207ac235140e20c2000c001018206240bf877901ea09320c4c24d028602345b7854d15de062a089c143049a2bbc089406589760192089c11303120304126808d0e79062608980010226093404680c10ef203d64e780c1028609343488b5b09b20864602854d0aca03d42ed838d0ee5044e06081431866044c0ce87790a9a03040c480c1049a085c2b1885f034a10ec10e89da833b050c619854d031700946228ba90d3106265ad8690822703040c4810d004a01fc3bc80250182050c260824d06622c641a4834705f602ec619854d05d62cec2e985d50aa615c459580e705fe0cec3aa821d10ea062c14682170226248a0c5c0c102860b1c15b87730e321d820c4c143186615340c480250315062639e80c1828609340a28b751602) (q (ReplayFast.packedGroup 6 0x31c0c381cd0396193a158c49109160652109c2b10f1a1e44012869b04260ac43c68b9d0f290ac63c882b10f122cf43c382c105a62dd43c582c5017a06a45f9890485630a4c15b808b05620b545ba878b018e02f44bd877b12090ac6045878705030ac402a8bc50b1d084e3f787510f12084c1a740f581ea15ec47f41938732064a0bbc9d913ca05dc4e341938742064a0f5ca9d0b4a0dda0d6c35d035904d609a88fa82cf14040f5404d809a059a01ec119007909ce10f82b2846f0ec4007404d809a004208dc11b094605a20fdc39303f508c61ec896c839713145f18bf30329027e15b823d04da027c139858c831b23fc0c641938396064c28e4195967e0652114c8cd1195068e0d188b8830f018c37b820f017a1e6445e414191ba239c28788e48263012c0988c9b05a6050419a8187062e095412281a8838f0b043e041a9818e1e2c3c38763017a0b044dd4187809605044e682d3173e0d141a1833502620db408c8275054e03f418e81c705021bba0a0c04b0f2204c6169800f021208dc654830b04e9028e05e8b428097028c08589cd05a6012c098837907160d1426a4131821601c44fa8c811122067c48a40a380960b4c0078237076a2dd413a830b04ba09545e18661055210541148005048e028c241866281470ed424d8219078627fa025c2d30096003c11b83b504ea097412a8661055208a424381410125012e169804b090e0aac1bc8071068a2712025c52d05a60c0402580a3026201c4449804913a20bba098c2d302620bb4153413185a60c2c085838a81470b4416b404b85a610740258237046209d412e86610125012e025841d05a6046405181a9005604c40c38a791269061e53b8187050d06a620e82d3012504c608589cc8147053c049c0a511c606a4051404b80960ff4091879080970b4c038809300962eec4498c8103020ef408c813105ea0bdc01e849685ef0ef44fb833503f50bd61998883021610fa177c9c505db0d141bc40a3814622e20d1c171116d02960d180a485d70b0437d42d7876a2cfa168c40f076e0862155c2ab05520c2c61f42c585a62dd406341a983521c7c4714289804a1f720d4c71f035100f61e8803c81bf088c06f4241897607ba11cc29d051107ae1b8841117d5028e05188aa834702840d140a591e6029447741e7858a0b1c06941a38e3e251a0b6c2391a11058e01287d0817f00943ef40b983ce2c0c05c408d83462a4a01bc4db09be064c0b6851e802700dc009800f011a009405f820f02c61b545b786d282c700dc0098b9d006e004c00780bf041e02344118b6f104102fe01b8013188a00dc0098a67004a1b5c26c821708e500de3c787e30fce18f401b86b5017e2e74069807f03d502fe01b86b50fce2b8c3f387e509e600dc35a8af90fcd00de3f3863d004a034c0f58d3900fe02ec3f280370f7a0bfc3758548806f18f403f87e501c21304435823b1a7202fc01b80bb06ba090459d85d30ae22f0464a82af0f92095410082ab019a077c546414582c60512166c1630ae904ce0b181328017058c268400180160002065c0cb000101960b1806482b30564000404980920002007c00f0001068e0b181a281bf058c06f42c982c615ca09dc16302750af60b1883e8577058c1e6407d82c601f2159c30300010ab60b1880884b30964000429782c62ab2147c5e700010a362e48000850314c4000427d82c6234213cc16314f909d60b18a7e84e3058c361426f82c6290a12dc1631309095e32e800084a70d9c00041d183a20002126c1631585092e0b18b708493058c486424382c6308211cc163195508de0b18c24846b058c309423382c62e22118c163104d08be0b185888453058c550422182c631520c4c163031105b60b68000825304a40004185830a00020c0c181000105e60bc800082fb05f4000415f82be0002091c123000104b60b1812c825f058c097412b82c604aa10fc429000107260e480008437058c21d421982c610f20cac195000108462178000831b0634000415d82ba0002103c5d1000107ae00980d303d61f940218c010fc507ae00987d300261f9c3f180bd0dd615242c882ff0356110c31387bd0e0601445ef41e396fa110a082c36909b22c8417f407f86ba0cb417c84b9186612cc03f8b170a3200dc27d85b3040e0bd2058c0b1000101fe50384c310d5004e0698013001e000402181051046078c36a81e5087601fc4ba895d02ea253c113885483cb003c37641e3801e1d92082c00f180209242fc8b25070e12ac57d86d28027003c000820f0a12004a069c7db015a034c36881e515de205a069c7db001e00040568819041e034c40d82170382214a069c7db001e34ca056c0ad0da203640f5881b180a15742a980e70176346c40182f9102d02b6056821d0fb502b63ed800f00fe084402187db001e000410c895109fa02b4082821b01a6248c0bb895f081e159c29c881681a700d40f1814b1206034c457421b92a2250c50d81750c0e257a10cc1eb042e206a108c1eb10361b4410d821101761b4406c81eb0c1a206a108c0430422240c44e80bd10050846368804304222d0c05d80bd1006131c17e853d196d084644b81eb98821f6a0f2c4571035059e0f284ec8287050c45581671151050e443816701a623f201ac00f006a0f1c4158183121a050c26384bb1536246c11382048307) (ReplayFast.packedGroup 6 0x1eea06dc0250f8d0356012878c81a324c448d81f5044e2582053c18f1639028629d8b8680fb0ee408d40658a06019405080ef0216029c1af8b17074e0b9458283bf00f9029e05080ef0216019400383b5002e2442050c065000e05b435b40658222029c06f80a10d36019435b40a1814e04442818c450c72035405080bb017a1f443c6836103761b8426380d081ab0c943e887f50fb902860508557188a18e406c80a71a361f440dd87690159028606c80e70aa2155454e8b2b1736028406a40d18a7a1d34632811c814f044406f80d1014e1ae2068c111014e31143ef40cf876a049a059c3d909c902c6006813a81130cd4092406d80da253a03bc95512d605bc49c407585861aca036c97502ea257202dc32317d208f40e7404783d2002a021c2b70f9d00d6015806300b60b541998172804f0b542ec4017841e1fa2004c0250e01001e577833509ba001c03a81d70012005c2818beb08ba048422f8191126613bc0ce8401095e09140d484dd066a0024003807503ae140c5f580171266067425784ef0802048422e845f0322033c38684ab055e010c3c3879303fa1e2a00bc4dd00ea001c0eb828b066a0e2c60882d8800f04840048075066a005c386802706860d1c1a4835d17d600d425884bf033a011c26e8371032a01e4035853b1512340403d83db000e0342023c4dd160613bc4c5820c806b0cd426e806d0112009c1ae80170e1a0d1c5f5823115b60d0c03a8371006a044c544804700ed022617484ee80ef024c1bf8812808f0a8c0388046806b009c1ae80170e1a04840368b03068e0d2401a406d802e1c34013834717d60d7419a823115de048403a819500f201ac5d98b0b0a762a24648813d00da0ee40a88ab480db05543774027802e0cd41c18077004e065403c806b19fe08e40594027866a13742778121078e01dc19a8383002e002403a8371038a009c1f681f703160224089803100da01ea044c98b053a0682013c08902420f1c00483350706005c386807509ba23b4124828f073607dc367898b004e29e2044c12100120f1c2588aef151601dc0448a5b02d102260e2816701f6042a03bcaef06a62b6c1118658802f0cd403a80890ada005c0048121095a137456080b100ee2fb2067c33509ba2b04090800900ea15b425681d2816706843a8408980ea0d1c32b8bea802f0cd426e8ac100ea04cc0d38bec801301d419a8011001212ec59840098232045400480170ada022203acd0115de33fc059848500e902ce19a8bee80eb042c2c94069817a0ae201ac41d0419003606d8840800701a403a800f019e000c24188fe8007003c03a806911fe003c03a8069001a033c0f28227039a02cc01a8219025e000c00280e3081a123c20580e100de2efc40388f881c731ec61a40cf801e01a40f28075019e089c47f40cf801e02cc0d3806900ea24fc4bb81b312c10036034800c8167003c1e1806900ea31a2034c1e500ea003c20780cf02120394034821b043202cc0e68c3503b101a6067821d045607940728b410ed63104067821d02120dcc03a800f18e2041c189806901c603c2034cc7104e201a2078c00f039a060c14b8c6101190396067821d06e6103c00783bf043214540728c71144604ea072c757019d038e1b0813a819f033c071835f001e0db403a884d0275038e207800f043608641e183bf011a033c207800f04320efc1e0886b18c20a5a06dc83d02e220da067c10d03c901a656682db00d225ba059c3c302a502661148171013102960f6800a81330584465404d87320e3c026408d83de002a026c331009901a615780f114ee01a2043c93b02de25c203ac3b5001d017e059818c80bb103c1e1821880a724fc0b78974801b003c1da8c688017084c00783b5123601d40058213001e042411383b500a606540c6841b0096003402f82b102b619a2006c08d000a0034207800f00b601743668b510431017e1098075044e002c00783b500a60634084804b182e051c05280870345014e0058213001e01d408480530466224c10980750016014c0078233000a023401582ad018e0ed4113814300bd0236207823680a7003c15680c700a6092c1da82270212004408980db00960f1c11a8c17000a00ac049823706fe0e840c984cc80eb084c11580750426002c00781cd011a042404c811f0592081204cc00b0426003c1da80c10096026404380e311e1021e043808b0d3d02360f2821280eb084c005800f045a0ed4046812b039a120c03a8221026e033c6338a1101ca06e4516412b8456084a046c2130a0628d203ac2130016042400783b5040a012c14b81c11672001403a8981161a31d451b8c2d011a0af40c386c9091e2e7a072c00f039a120c110819912a205ac49b40cf999e0db42078203052e09bc00a835f059a0782005c1af02ee072c109800f039a002c1028137023e033c253820b06ae0394095860f091e120c4e28135139504ae0bb800b040a033c2538c0f0415033e06781cb0219033e0bb800b040a0784109800f039a047c12d80ce823f04ac09680070271002e10981cd001e089c08f800b1235047e109822702ee047a0d7c1770426003c07ac0f50bb906664f88a0d036a06bc4c4819913d5090e14b8005198905de0e5810d0426003c48d852100d60ec41c88243042605dc00741cb84262bdc19041878426003c1da84cf00a6)))) (q (q (ReplayFast.packedGroup 6 0x23408d8046805b003423f82d307060c2c152835706aa082c00683b705a60e0c183830b177602a423f82ab091a020c0a88008801b000c169800d09060aac63880290cb62fe41c18379061603e41528355041500a61c583890616199a006c00d05a612640148345006a00b40278b86806b00a41a48343001a00d4169849908b210241e180a902d205fc0ee800a8053000c0148301044a01cc16983890052003407f8405012501ce169800d11222dd426284990812006401680730a4202d41ee40738142063201ac117022a00b2014c2d309321164204800d11222dd4262803500e60e0c1858c1b03a205a413c83c3005101ce1af8349068e00d4169849908b2215c5fc81d100ba030201ac00d11220b4c24c803500e6012c5fc407386920d1c17382d306020db4039825f01a2040c1be831d09b602cc10440d1861e03f41c5407386920d144a4403585a61264204838907060c2c187803500e62e34153407387520e4c169807301f2069202dc2c100b500d600182d306f100b60aa8008801b003401683b504210036169800d043e08445ba8149049e006401a8063039202d60c682d3093211640408b75026207cc3368386806b00341698b75029200d404fc1230015003616980d1001a0454487802b0932102422c8189016a0862006c0d101b6120c204818d001a027a06dc2d301b5034616983c301a2036e155849918e231a2068c3c30181005620783b1049a001400a82868183120c56740b5822a037413e84f906be06dc28d40a98302027e10c836d01ba0d7c09d402d85a62dd41278d1e803b0b4c5ba849b003a0f2c12780cf0392018a00ec2d316ea2a3c0168a79189e00fc060801d016a04c204cc38f072211ac1698b7501320f2c019824704aa0ccc53c8c4f110502661fa800880bf017c4304085800603a2034c003004a1f82017c003027e05e2014c09904f60062011c21501a100860148ca0802f000c00b82890d6e036462180da802f000c00b87e30042106407140218006005c3f180210e7e1ada010c003002e1f8c01187eb1412008400c86e30361008601082cf005d008e010801700ca29e40018a0900ca0954167833319ea251c0ea80851a1221140be896a8043000c00b82c70fc5005e00180690216000c073801701c6022c141802100ca34c45a887d50fd203b42c28af50d2d008600b809f01c5005e054800306021fac073833316a21fa459d80170f22174c00481c90ae20ffc011812300b2012401085ba81cf000c03482b7033e038c1808333161a08fc53c834301fe03f427880b3167102a60018019033e016c3ea8b7505a6038c0458280813f000c15b808b05261fac437829b0a7e15f40048c4d0152325400c805104761492034c09f00d2038a04fc003013e0b4c21f87d5106a2f5400c409f80061f8c163809f06660e141678255068a245467a82a6813f000c00c85b512361f545f9875280d3000c2da87d508321f8c5ea801900d2027c4eb87ea81c7000c3e540db80061f72017c00316ea25bc3ea802f1349005e00187e9002e109407540d181b207ac07940698006019427b800300ca042c001800700ca1adc0018301003201a43e2823d02f62782034c003000e006403487d48137000c06d40858006001c15087e880cb01fc5e5800304460c6c6848b99010a0c441868007183619341b88019125e019402a815f001231342a08b2b05fe06ac05d879101360e1a053c59b070d01fe5e5800304460c6c0888a6c808b09cc0c840198006006406880a70f821e1c03f8335008a1ee43e18325017a2cec37d85d3024a154c54184c905e6081c09182590956076c3de81ef089232b412b89768033000c068807f0c621e1c25d801880ff000c3df4045800601fc0688b750f82029c3e1804501c60b4c18f87bc80ff000c318807f0ede1efa03fc00301a218c403f87be814f000c06880070f7d026e196809b06ba2b144d4811b014e063c1e881ad02ad034600180d10d5a311407340ef800613da073c0030f75039600181d481c7000c3db40df80060442004c00301c6037c004867701b21c042ff8599042a2c1c54e86ff0b4a0dec19387050df607c41bb870281c7000c072870901be002433b80d90e0217fc0de8b5b07ce2c1c38386ff0ede0b0c38140df8006038c06f86fd05a6039459e869d00c6039c47140e580061c1206fc00301be039408386fa81cb000c07182d501ca1bfc1ae8b9f0e09039600182b70506037c072870709e60a54076c0bd0aa215f42c881e301d9038e00180ef0666039406f87030e0e0b1c071888d0df903be00180fb0dfa03bc07840fb80061bec08380de81cb000c06f85ff01ca1bec34e8063065603ec37e825102121c1403f882f0dfe02f40824109800603ec37e80e50df61a742ff826d0dfe1dbc38241078ffe022c40240fb8006039407386fb01de03c464d86ff00b702f402d40f18006039c031869d0e06075c0e188d281df000c031869d05a61c0c0eb826681cf000c17540e5818a000c5a887030006037c37e844708da148c0eb81c308ce022c4a5877b1335038e20f84f305060ad42d1877c81bf000c38480070e0902fe00180be81a3000c06f409982ca1e141358099032d01b6146828f09cd014e0018064801f2b3c16b40038006014c067800e80a7003c00183b500da014c55280d080a7014c4ae40df804a) (ReplayFast.packedGroup 6 0xb40748be90ab219c2016c019098207bc05d82fe804701a401280230022048c0014023803e187409180468003100419b8069089211b40e181e7083220cc057809b003e01445798ced047600045e080bb0482000a006c01d08da008c0328401066e137404283730182038402982230c9a342458e850300e22894234800d0186333c14f8af300b2066a006c401066e0034091809700ae055a011c01d004a02a200ec73f00390086107880e803b002401d846d01960ddc2d885470156014405985a70ae201d400e801713c60b7c6748401124a08ec148841b018e2c14010891a803b007401d8d0501cd007637380230029000600e83c915562f8c08a8011005a2acc1f78000805b00440918008803b2f8c555832f00720f2450e8115002e004425c803709d90046019802f003a00b41da8010805f0074017824301e900be1da809d003a00b4426813b11fd00761da80e5005a13f400e848f0a3900760178083007a052c27e814d0576007201ec0e5005e00b401f84fd076a1474247803c807f0ed402f403d805a211c424813a805f00bc1608018806700b442e402f876a00bc06f891a805f2d44072402d86be037c4e1402186c232ca00ec963116625a413d801c803f00cc02480e3005e012c11f804b059e012400b8335007a03e4427802115a629d41a2835106aa0d5c14281df08c634441f58abf008221cc2d780cd003e00b405b8208804300f4024884f00960b3c12a80e3002e0cd41b680ed01f2013c439889105c60d7421f8021007e01bc37381df01ae023c0cd404f8096005c20080088097012c01e80ed0092316c071404b8092038c0e18019059614fc4bf4049802e00f4076800501b60adc0458ba1004f161c2c785710a8e325411d80271a5a0062013c095004d0116199888c807b00c4019c0bf01ae31140274031800e005a017c41901b5003e00784bb0015003e28c80dd076a146461a851901ba003c47f824315fa0022015c3fd0931007613480188023063441480b0801b137422e845f032207fa002c02b00320014008800d005e24745858195003a121c11f401d801a00440028c9b00560064199825505a609dc12783c5003900be0158019000a00440068059019e00ba015c00505a600aa017c1c9009100ae1308d1f058225ba002c0310032326c002833500890016018802b193600bc008800d05a600cc48c8487010e00640a2892712de00141358265048e22c2019c02f00560034008819508aa01ac01982a3063200c400c845919360464098804b14c22e640fc80a503220112019c00d002200cc0ca802f06020b4c015845904f20574530804b026211541b683830716126c1a18345054e034407f831d1672127c03e8099007900ce01582d3005e09e404340318056326c008800d05a609541998c91110609fc01981948057326c017801105a604c40158b9f0062016c00c833319222bcc1f985df0995016e0158c9b05a62e7c022c05b070d00c6006885c80570d145fb82d3183e0d7c01781310232003424984970056005c1fe80f3010601140a0402b805603c44b7402f8022003403c808700220034067402b876a07240754011801a0b4c008835d17c600c403680190056018401780870106053403b402f80c206fc036801900220d741a282d302f200bc13a814d06160c5c27780a680c300ac036803105a600441a28c1f06ba0d7c1a38343022a00341b680930226126c24b8a6f00e204c40258455045e04a404880d10402056403380b9061a0402015c011068a0b4c03082a704ba00aa030c03f005700ac036800d05a601840a7814b093501b6008835d17c60d14169825506661d1c64882770056053c4d8403180220d745f1834500621d1c6278c9080cf04541de809f02d100c620e8031076a01ec0c2806700d9027e0fd812307a901b61698011068a0a9c18b831906160aa422a8c1f06860454006849b077a05a404f83fd03f601b204fc3bd06da027c1ea40878392002203bc19700ee021c132826b1161000e00180d480eb000c03a40fb800632e2021c003008503e6001864481e7000c34e40f18006071a076c0030fd903ae001870681d3000c0b140e780061aea071c0030fc9036e00187cc81af000c35c40cb8006231a063c003113d030600180d6813b000c04e40b580062d32059c003021d02a600187008143000c2f1408d800618e2041c003027d020600187ce80e7000c357406380061f6202ec0030fa1013e00187de808f000c3c6403b80061aca01ac0030d6900b600182248053000c3ca401580061f82008c2d3173e005a006c00300220b4c006847f00520aac07f85e4802300540088047005a00d4006847f05a60d14152825d183e0d7c1a48343047e2dd426282ab076e102c5fc82190a4202a4038803b02b10056006801507fa011c016835f06920d1c1698b75076e132c129805d04150056016800d08fe0b4c1a28c1f047e0edc203802d068a306c5fc800d08fe0b4c1528317183e0edc20781910029011e006848d05a611fc1558c3b010200b41a282a5062e307c1a4834716ea0edc063820b081e005408d8b38802b005416e80ca806b003423f82d3068a0a9412e835f047e2dd40238bb5029e00d40464047801a11fc11f8062806b0ff40a78a99008d00b6169800d08fe08fc15583b707060c2c5dd802d007e018c5da83e9029e)) (q (ReplayFast.packedGroup 4 0x1a3400b808904b1001e008850c8007000400b8003000e0cd4009800501de02d41af801f002a039c039800d09b21ba200ac21516b6028c0314003802e0004001801f00020074069808d00762d6c00a800b003602a200ec01f06520004622803501422d64073800b00360022001c00f006a31140564001802e0004003802d0006007429780e705c20c941b484d910fa174c2ea8a8316560c1431380290032098c0d5401d80060004003802d005e00640068b13003a15942ca85db10fa018c06484430046189a017c00300020364003800d01ed00b6000800301dd00762af85d516ba21f4073400d842e085407340038006007c0068b6f002d00360008003003e0d7c0e1800d10fa11242eb85b9002e21e4157801c801b00c40068419018a020200ec47908362172006c01900ca070c00b800d0a92277443e802c801b0bfc60080fa8007070c001800d003a006402a82cb005a21f42eb8543015d00b62cd8062803b000c00e8000805302f419285d30baa2a0c595844305e206ac011c4ab04763334004400d80060004006801d83860afc2f482c7008a0202006c0190596005c00684c11a7221ac05d823b05fe2f042a5400d863e00a2001c0310003005c00e802501520074006806910fa175c2dc85430baa2cac2e985c51506000401180190006) (q (ReplayFast.packedGroup 2 0x110400c82d50055002e0088021003d000e003800300fe01a2003c003000e00940068021042e2f9c2ea8b2b0012000429180130016048c0e4801707fa0964668805103560174260804c801b00042918013003e003c00b40078002148c009800d000e007a006c0010a46004c10b84f317ce002c2e980090b8a) (ReplayFast.packedGroup 1 0x1000600140188012800b000c0188003000a001c00580430102022c00481c9002e0a0c0138299174e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19458 : (runProg 6 (evenMask 217) (s19458,get4 s19458 0) p19458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h27 h28 h38 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u91 := (R u27 Z1360 27)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u28 (R u27 (R u12 Z1416 12) 27) 28)
  have u32 := (R u28 (R u27 (R u12 Z1419 12) 27) 28)
  have u20 := (R u28 (R u27 (R u12 Z1421 12) 27) 28)
  have u60 := (R u28 (R u27 (R u12 Z1423 12) 27) 28)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s19458 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1509 93),Z7430,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2674,(R (R Z4276 u20 20) u32 32)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z6458 u94 94),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1889,Z2869,(R Z5204 u20 20)⟩,⟨⟨Z767,(R (R Z6908 u6 6) u94 94),Z767,Z767⟩,(R u43 Z2216 43),(R u109 Z3145 109),(R (R Z5377 u20 20) u32 32)⟩,⟨⟨Z1128,(R Z7062 u16 16),Z1128,Z1128⟩,Z2479,Z3675,(R Z5506 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5870 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1608,(R (R Z7577 u64 64) u128 128),Z1608,Z1608⟩,Z2749,Z4368⟩,⟨⟨(R u8 Z360 8),(R (R Z6710 u64 64) u128 128),(R u8 Z360 8),(R u8 Z360 8)⟩,Z2038,(R u113 Z2924 113),(R Z5241 u26 26)⟩,⟨⟨(R Z906 u20 20),(R (R Z6937 u6 6) u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u43 Z2243 43),(R (R Z3210 u94 94) u128 128),(R Z5408 u20 20)⟩,⟨⟨(R u23 Z1154 23),(R Z7141 u94 94),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u113 Z2515 113),Z3735,(R Z5637 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6066 u6 6) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1771,(R (R Z7684 u64 64) u128 128),Z1771,Z1771⟩,Z2787,(R (R Z4580 u32 32) u60 60)⟩,⟨⟨Z505,(R (R Z6763 u64 64) u128 128),Z505,Z505⟩,(R u38 (R u8 Z2062 8) 38),Z2988,Z5292⟩,⟨⟨Z1018,(R (R Z6973 u6 6) u94 94),Z1018,Z1018⟩,(R u109 Z2313 109),Z3394,(R (R Z5440 u26 26) u60 60)⟩,⟨⟨(R u23 (R u8 Z1204 8) 23),(R Z7294 u16 16),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,(R u113 Z2554 113),Z3854,(R Z5759 u32 32)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z6168 u64 64) u128 128),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1837,Z2834,Z4692⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3037 107),(R (R Z5317 u20 20) u32 32)⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z7015 u6 6) u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2361 109),Z3464,Z5489⟩,⟨⟨(R Z1304 u91 91),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2617 113),(R Z4202 u26 26),(R Z5782 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5856,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z7457 u94 94),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u113 Z2708 113),(R Z4308 u20 20)⟩,⟨⟨(R u8 Z309 8),Z6488,(R u8 Z309 8),(R u8 Z309 8)⟩,(R Z1939 u102 102),Z2876,(R Z5209 u26 26)⟩,⟨⟨Z813,(R (R (R Z6916 u6 6) u64 64) u128 128),Z813,Z813⟩,(R u107 Z2227 107),Z3158,(R (R Z5381 u20 20) u32 32)⟩,⟨⟨Z1137,Z7074,Z1137,Z1137⟩,(R Z2485 u128 128),Z3683,(R (R Z5610 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5960,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R (R Z7604 u64 64) u94 94) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,Z2764,(R Z4452 u26 26)⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z6718 u6 6),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,Z2046,Z2942,(R Z5245 u26 26)⟩,⟨⟨Z926,(R Z6942 u6 6),Z926,Z926⟩,(R u43 (R u12 Z2249 12) 43),(R Z3235 u64 64),(R (R Z5412 u20 20) u60 60)⟩,⟨⟨(R u23 Z1158 23),Z7152,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u113 Z2519 113),Z3760,(R (R Z5644 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6080 u6 6),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1780 u102 102),(R Z7777 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u23 Z2796 23),(R Z4588 u32 32)⟩,⟨⟨(R Z510 u78 78),Z6780,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u8 Z2067 8),Z2992,Z5299⟩,⟨⟨Z1025,(R Z6978 u6 6),Z1025,Z1025⟩,(R u109 Z2317 109),Z3432,(R Z5466 u32 32)⟩,⟨⟨Z1240,(R Z7317 u16 16),Z1240,Z1240⟩,(R u113 Z2558 113),Z3876,(R Z5770 u32 32)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6260 u16 16) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1853,(R Z2838 u87 87),Z4708⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R (R Z6885 u6 6) u16 16),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3100 u92 92) u128 128),(R (R Z5324 u20 20) u60 60)⟩,⟨⟨Z1099,(R Z7022 u6 6),Z1099,Z1099⟩,(R u45 (R u43 Z2394 43) 45),Z3496,Z5494⟩,⟨⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2661,Z4228,(R (R Z5786 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5860 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1541 u26 26) u29 29) u32 32),(R (R Z7500 u64 64) u128 128),(R (R (R Z1541 u26 26) u29 29) u32 32),(R (R (R Z1541 u26 26) u29 29) u32 32)⟩,(R u113 Z2718 113),Z4346⟩,⟨⟨Z344,(R (R (R Z6600 u64 64) u94 94) u128 128),Z344,Z344⟩,(R (R u38 (R Z1969 u6 6) 38) u46 46),Z2885,Z5217⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z6923 u6 6) u16 16) u94 94),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,(R u107 Z2233 107),(R (R Z3179 u46 46) u64 64),(R Z5388 u20 20)⟩,⟨⟨(R Z1145 u94 94),Z7092,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u113 Z2507 113),Z3707,(R (R (R Z5614 u26 26) u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6026 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z7652 u94 94),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,Z2775,(R Z4554 u32 32)⟩,⟨⟨(R u65 Z434 65),(R Z6724 u6 6),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u38 Z2050 38),Z2976,(R Z5271 u32 32)⟩,⟨⟨Z933,(R (R (R Z6958 u6 6) u64 64) u128 128),Z933,Z933⟩,(R u107 Z2271 107),(R Z3260 u128 128),(R (R Z5416 u20 20) u60 60)⟩,⟨⟨(R u23 Z1162 23),(R Z7184 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u49 Z2529 49),Z3764,(R (R Z5650 u26 26) u60 60)⟩⟩,⟨⟨⟨Z141,(R Z6108 u16 16),Z141,Z141⟩,⟨(R u43 Z1789 43),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u23 Z2807 23),(R Z4612 u60 60)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z6820 u94 94),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z2081,Z2996,Z5303⟩,⟨⟨(R Z1036 u92 92),(R (R Z7001 u6 6) u94 94),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 Z2322 109),Z3451,(R Z5471 u32 32)⟩,⟨⟨(R Z1249 u87 87),(R Z7329 u16 16),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u113 Z2602 113),Z3881,(R Z5774 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6340,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1876,Z2844,Z4732⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z6892 u6 6) u94 94),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,(R Z2177 u46 46),(R (R Z3104 u92 92) u128 128),(R (R Z5345 u20 20) u26 26)⟩,⟨⟨Z1106,(R Z7027 u6 6),Z1106,Z1106⟩,(R u109 (R u107 Z2420 107) 109),Z3613,Z5498⟩,⟨⟨(R u28 (R u27 Z1361 27) 28),Z7415,(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,Z2665,(R Z4242 u60 60),Z5798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1591 27),(R Z7569 u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2731,Z4351⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z6680,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z2020,(R Z2891 u128 128),Z5221⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6929 u6 6) u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2239 107),(R (R Z3206 u94 94) u128 128),(R Z5403 u20 20)⟩,⟨⟨(R u23 Z1150 23),(R Z7109 u94 94),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u113 Z2511 113),Z3713,(R (R Z5622 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6044 u6 6),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2783 u102 102),(R Z4570 u32 32)⟩,⟨⟨Z455,Z6736,Z455,Z455⟩,(R u8 Z2056 8),Z2984,(R Z5275 u32 32)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z6965 u6 6),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,(R u45 Z2309 45),Z3327,(R Z5436 u26 26)⟩,⟨⟨(R u23 Z1166 23),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u113 Z2550 113),Z3829,(R Z5755 u32 32)⟩⟩,⟨⟨⟨Z183,Z6124,Z183,Z183⟩,⟨(R u107 Z1819 107),(R (R Z7817 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2819,(R Z4664 u60 60)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6850 u94 94),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R (R Z2098 u72 72) u102 102),(R u43 (R u27 Z3018 27) 43),(R Z5310 u60 60)⟩,⟨⟨(R Z1040 u92 92),(R (R Z7005 u6 6) u94 94),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z2327 109),Z3456,(R Z5478 u60 60)⟩,⟨⟨Z1254,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z1254,Z1254⟩,(R u113 Z2612 113),Z3885,(R Z5778 u32 32)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z6400 u64 64) u128 128),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1885,(R Z2864 u64 64),(R Z5199 u20 20)⟩,⟨⟨Z752,(R (R (R Z6900 u6 6) u64 64) u128 128),Z752,Z752⟩,Z2204,(R u109 Z3137 109),(R (R Z5351 u20 20) u26 26)⟩,⟨⟨Z1122,(R (R (R Z7036 u6 6) u64 64) u128 128),Z1122,Z1122⟩,(R (R Z2457 u16 16) u46 46),Z3651,Z5502⟩,⟨⟨(R u93 Z1503 93),(R (R Z7422 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,Z2670,Z4252,Z5807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5853,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1510 93),(R (R Z7433 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2675,(R Z4288 u20 20)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z6460 u94 94),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R u45 (R u38 Z1892 38) 45),Z2870,(R (R Z5205 u20 20) u60 60)⟩,⟨⟨Z773,(R Z6909 u6 6),Z773,Z773⟩,(R u43 Z2222 43),(R u109 (R u93 Z3147 93) 109),(R (R Z5378 u20 20) u32 32)⟩,⟨⟨Z1131,(R Z7065 u16 16),Z1131,Z1131⟩,(R Z2482 u128 128),Z3679,(R Z5507 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5871,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1614 93),(R Z7599 u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u38 Z2750 38),(R (R Z4430 u26 26) u32 32)⟩,⟨⟨(R u8 Z363 8),(R Z6713 u6 6),(R u8 Z363 8),(R u8 Z363 8)⟩,Z2041,(R u113 Z2928 113),(R Z5242 u26 26)⟩,⟨⟨Z920,(R Z6938 u6 6),Z920,Z920⟩,(R u43 Z2244 43),Z3211,(R (R Z5409 u20 20) u60 60)⟩,⟨⟨(R u23 Z1155 23),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u113 Z2516 113),Z3756,(R Z5639 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6068 u6 6) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1772,(R (R Z7687 u64 64) u128 128),Z1772,Z1772⟩,Z2789,(R Z4581 u32 32)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z6771 u16 16),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u38 Z2063 38),Z2989,Z5294⟩,⟨⟨Z1019,(R Z6974 u6 6),Z1019,Z1019⟩,(R u109 Z2314 109),Z3395,(R Z5441 u26 26)⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),(R (R Z7298 u16 16) u94 94),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,(R u113 Z2555 113),Z3861,(R Z5760 u32 32)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z6230 u64 64) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1841,(R Z2835 u87 87),Z4696⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3042 107),(R Z5318 u20 20)⟩,⟨⟨Z1095,(R Z7016 u6 6),Z1095,Z1095⟩,(R (R Z2381 u78 78) u102 102),Z3465,(R Z5491 u60 60)⟩,⟨⟨Z1341,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1341,Z1341⟩,Z2628,(R Z4214 u32 32),(R (R Z5783 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5857 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R (R Z7460 u64 64) u94 94) u128 128),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u113 Z2712 113),(R Z4332 u32 32)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z6492 u64 64) u128 128),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,(R u38 Z1955 38),Z2878,Z5213⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R (R Z6917 u6 6) u16 16),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,(R u107 Z2228 107),Z3165,(R Z5384 u20 20)⟩,⟨⟨Z1140,Z7078,Z1140,Z1140⟩,(R Z2486 u128 128),Z3684,(R (R Z5611 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z7629 u64 64) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,Z2769,(R Z4462 u26 26)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z6719 u6 6),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,Z2047,Z2946,(R Z5246 u26 26)⟩,⟨⟨Z930,(R (R (R Z6945 u6 6) u64 64) u128 128),Z930,Z930⟩,(R u43 (R u12 Z2251 12) 43),(R Z3236 u64 64),(R Z5413 u20 20)⟩,⟨⟨(R u23 Z1159 23),(R (R Z7162 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u113 Z2521 113),Z3761,(R (R Z5647 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6092 u6 6),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1781,(R (R (R Z7781 u64 64) u94 94) u128 128),Z1781,Z1781⟩,(R u23 Z2797 23),Z4596⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6781,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u8 Z2068 8),Z2993,(R Z5300 u60 60)⟩,⟨⟨Z1027,(R Z6979 u6 6),Z1027,Z1027⟩,(R u109 Z2319 109),Z3433,(R Z5467 u32 32)⟩,⟨⟨Z1242,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1242,Z1242⟩,Z2574,Z3877,(R (R Z5771 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6280 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1856,(R Z2839 u87 87),(R Z4712 u60 60)⟩,⟨⟨(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),(R Z6886 u6 6),(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46)⟩,Z2155,(R (R Z3101 u92 92) u128 128),(R Z5325 u20 20)⟩,⟨⟨Z1100,(R Z7023 u6 6),Z1100,Z1100⟩,(R u45 (R u43 Z2395 43) 45),Z3572,Z5495⟩,⟨⟨(R (R Z1355 u92 92) u94 94),Z7403,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2662,Z4232,(R (R Z5787 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5861 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1572,(R Z7503 u94 94),Z1572,Z1572⟩,(R u113 Z2719 113),Z4348⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z6628 u64 64) u128 128),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1996,(R Z2887 u128 128),Z5218⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6924 u6 6) u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2234 107),(R (R Z3182 u46 46) u64 64),(R Z5389 u20 20)⟩,⟨⟨(R Z1146 u94 94),(R Z7098 u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2508 113),Z3708,(R (R Z5615 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6032 u6 6),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7654 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2778,(R Z4556 u32 32)⟩,⟨⟨(R u65 Z437 65),(R Z6725 u6 6),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u38 Z2051 38),Z2978,(R Z5272 u32 32)⟩,⟨⟨Z934,(R Z6959 u6 6),Z934,Z934⟩,(R u107 Z2273 107),(R Z3261 u128 128),(R Z5417 u20 20)⟩,⟨⟨(R u23 Z1163 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u49 Z2530 49),Z3773,(R (R Z5651 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z6112,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1807,(R (R (R Z7793 u64 64) u94 94) u128 128),Z1807,Z1807⟩,Z2815,Z4620⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z6823,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z2083,Z2997,(R Z5307 u60 60)⟩,⟨⟨(R Z1037 u92 92),(R (R Z7002 u6 6) u94 94),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 Z2323 109),Z3452,Z5475⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u113 Z2603 113),Z3882,(R Z5775 u32 32)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6352,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1879,Z2853,(R Z5193 u20 20)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z6895 u6 6),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,(R Z2178 u46 46),(R u45 Z3108 45),(R (R Z5347 u20 20) u26 26)⟩,⟨⟨Z1108,(R Z7032 u6 6),Z1108,Z1108⟩,(R u109 (R u107 Z2421 107) 109),Z3620,Z5499⟩,⟨⟨(R u28 (R u27 Z1362 27) 28),Z7417,(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,Z2666,(R Z4244 u60 60),Z5803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5865,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1592 23),Z7572,(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2734,Z4356⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z6692,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z2021,(R Z2892 u128 128),(R (R Z5237 u26 26) u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2240 107),(R (R Z3207 u94 94) u128 128),(R (R Z5405 u20 20) u60 60)⟩,⟨⟨(R u23 Z1151 23),Z7115,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u113 Z2512 113),Z3715,(R Z5623 u26 26)⟩⟩,⟨⟨⟨Z87,(R Z6048 u6 6),Z87,Z87⟩,⟨Z1731,Z7664,Z1731,Z1731⟩,(R Z2784 u102 102),(R Z4572 u32 32)⟩,⟨⟨Z459,(R (R Z6747 u64 64) u128 128),Z459,Z459⟩,(R u8 Z2058 8),Z2985,(R Z5276 u32 32)⟩,⟨⟨(R Z985 u87 87),(R Z6966 u6 6),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u45 Z2310 45),Z3337,(R Z5437 u26 26)⟩,⟨⟨(R u23 Z1167 23),Z7272,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u113 Z2551 113),Z3830,(R Z5756 u32 32)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z6128,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u107 Z1827 107),(R (R Z7841 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2821,Z4668⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z6851 u94 94),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,(R (R Z2099 u72 72) u102 102),(R u107 Z3028 107),(R Z5311 u60 60)⟩,⟨⟨(R Z1041 u92 92),(R (R Z7007 u6 6) u94 94),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 Z2328 109),Z3460,Z5479⟩,⟨⟨(R u93 Z1286 93),(R Z7373 u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2613 113),Z3886,(R Z5779 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z6420,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1886,(R Z2865 u64 64),(R Z5201 u20 20)⟩,⟨⟨Z753,(R (R Z6901 u6 6) u16 16),Z753,Z753⟩,Z2205,(R u109 Z3139 109),(R (R Z5373 u20 20) u32 32)⟩,⟨⟨Z1124,Z7047,Z1124,Z1124⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3653,(R Z5503 u60 60)⟩,⟨⟨(R u93 Z1504 93),(R Z7425 u94 94),(R u93 Z1504 93),(R u93 Z1504 93)⟩,Z2671,(R Z4254 u20 20),Z5812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5854 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z7455 u94 94),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,Z2677,(R Z4296 u20 20)⟩,⟨⟨Z300,Z6480,Z300,Z300⟩,(R u109 Z1930 109),Z2872,(R Z5206 u20 20)⟩,⟨⟨Z774,(R Z6911 u6 6),Z774,Z774⟩,(R u43 (R Z2225 u11 11) 43),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5379 u20 20) u32 32) u60 60)⟩,⟨⟨Z1133,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1133,Z1133⟩,Z2483,Z3680,Z5508⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5872 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z7600 u94 94),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u38 Z2754 38),(R (R Z4432 u26 26) u32 32)⟩,⟨⟨(R u8 Z372 8),(R (R Z6715 u6 6) u16 16),(R u8 Z372 8),(R u8 Z372 8)⟩,Z2043,(R u113 Z2934 113),(R Z5243 u26 26)⟩,⟨⟨Z921,(R Z6940 u6 6),Z921,Z921⟩,(R u43 (R u12 Z2246 12) 43),(R Z3232 u64 64),(R Z5410 u20 20)⟩,⟨⟨(R u23 Z1156 23),Z7149,(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u113 Z2517 113),Z3758,(R Z5642 u26 26)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6077 u6 6),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1778 u102 102),(R (R (R Z7775 u64 64) u94 94) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2792,(R Z4582 u32 32)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6775 u16 16),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u38 (R u8 Z2064 8) 38),Z2990,(R Z5295 u60 60)⟩,⟨⟨Z1021,(R Z6975 u6 6),Z1021,Z1021⟩,(R u109 Z2315 109),Z3397,(R Z5442 u26 26)⟩,⟨⟨(R u8 Z1217 8),(R Z7303 u16 16),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u113 Z2556 113),Z3874,(R Z5768 u32 32)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z6244 u16 16),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1849,(R Z2836 u87 87),(R Z4700 u60 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3047 u91 91),(R Z5321 u20 20)⟩,⟨⟨Z1096,(R Z7018 u6 6),Z1096,Z1096⟩,(R u45 (R u43 Z2383 43) 45),Z3467,Z5492⟩,⟨⟨Z1342,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1342,Z1342⟩,(R Z2651 u20 20),(R Z4216 u32 32),(R Z5784 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u93 Z1517 93) u94 94),Z7465,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u113 Z2713 113),Z4333⟩,⟨⟨(R u23 Z320 23),(R Z6592 u94 94),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2879,Z5215⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R Z6919 u6 6) u16 16),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,(R u107 Z2229 107),Z3167,(R Z5385 u20 20)⟩,⟨⟨(R Z1142 u94 94),Z7082,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u49 Z2505 49),Z3686,(R (R Z5612 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z7631 u64 64) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,Z2771,(R Z4464 u26 26)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z6722 u6 6) u94 94),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z2048,Z2973,(R Z5268 u32 32)⟩,⟨⟨Z931,(R Z6947 u6 6),Z931,Z931⟩,(R u107 Z2269 107),Z3237,(R Z5414 u20 20)⟩,⟨⟨(R u23 Z1160 23),(R (R Z7179 u16 16) u94 94),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u49 Z2523 49),Z3762,(R Z5648 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6098 u6 6) u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1782 u102 102),(R Z7782 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u23 Z2802 23),Z4600⟩,⟨⟨(R u107 Z551 107),Z6806,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u8 Z2069 8),Z2994,Z5301⟩,⟨⟨Z1028,(R Z6980 u6 6),Z1028,Z1028⟩,(R u109 Z2320 109),Z3434,(R Z5469 u32 32)⟩,⟨⟨Z1245,(R (R Z7323 u16 16) u94 94),Z1245,Z1245⟩,(R u49 Z2576 49),Z3878,(R Z5772 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6284 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1859,Z2840,Z4716⟩,⟨⟨(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),(R Z6887 u6 6),(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46)⟩,Z2175,(R Z3102 u92 92),(R Z5326 u20 20)⟩,⟨⟨Z1102,(R Z7024 u6 6),Z1102,Z1102⟩,(R u109 (R u107 Z2409 107) 109),Z3575,(R Z5496 u60 60)⟩,⟨⟨(R Z1358 u94 94),Z7411,(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2663,Z4236,(R Z5788 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2720 113),Z4349⟩,⟨⟨(R Z348 u72 72),(R (R Z6650 u64 64) u128 128),(R Z348 u72 72),(R Z348 u72 72)⟩,Z2017,(R Z2888 u128 128),(R Z5219 u60 60)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6926 u6 6) u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2236 107),Z3201,(R Z5401 u20 20)⟩,⟨⟨(R Z1147 u94 94),Z7103,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u113 Z2509 113),Z3710,(R (R Z5616 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6040 u6 6) u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7655 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2781 u102 102),(R Z4564 u32 32)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6730 u6 6) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u38 Z2052 38),Z2979,(R Z5273 u32 32)⟩,⟨⟨Z936,(R (R Z6962 u6 6) u94 94),Z936,Z936⟩,(R u107 Z2274 107),(R Z3262 u128 128),(R (R Z5433 u26 26) u32 32)⟩,⟨⟨(R u23 Z1164 23),(R (R Z7226 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u49 Z2532 49),Z3800,(R Z5652 u26 26)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z6116,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u107 Z1815 107),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2816,Z4652⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z6828 u64 64) u128 128),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,Z2092,Z2998,Z5308⟩,⟨⟨Z1038,(R (R Z7003 u6 6) u94 94),Z1038,Z1038⟩,(R u109 Z2325 109),Z3454,Z5476⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2604 113),Z3883,(R (R Z5776 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6356,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1882,Z2856,(R (R Z5195 u20 20) u26 26)⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z6897 u6 6),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,Z2202,(R u45 Z3117 45),(R (R (R Z5349 u20 20) u26 26) u60 60)⟩,⟨⟨Z1110,(R (R (R Z7033 u6 6) u64 64) u128 128),Z1110,Z1110⟩,Z2435,Z3641,(R Z5500 u60 60)⟩,⟨⟨(R u28 (R u27 Z1365 27) 28),Z7418,(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,Z2667,Z4246,Z5805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5867 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1601 93),Z7573,(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2745,Z4364⟩,⟨⟨(R Z352 u87 87),(R (R Z6700 u64 64) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,Z2025,Z2916,(R Z5238 u26 26)⟩,⟨⟨Z883,(R Z6933 u6 6),Z883,Z883⟩,(R u107 Z2241 107),(R (R Z3208 u94 94) u128 128),(R Z5406 u20 20)⟩,⟨⟨(R u23 Z1152 23),(R (R Z7117 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u113 Z2513 113),Z3716,(R Z5634 u26 26)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6054 u6 6),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u38 Z1742 38),(R (R Z7672 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R Z2785 u102 102),(R Z4574 u32 32)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z6755 u94 94),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,(R u8 Z2059 8),Z2986,Z5279⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z6967 u6 6),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R u45 Z2311 45),Z3339,(R Z5438 u26 26)⟩,⟨⟨(R u23 Z1168 23),(R (R Z7282 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u113 Z2552 113),Z3831,(R Z5757 u32 32)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6140,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u107 Z1828 107),(R (R Z7850 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2827,Z4672⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R Z2100 u72 72),(R u107 Z3031 107),Z5312⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z7008 u6 6) u64 64) u94 94) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2356 109),Z3462,Z5480⟩,⟨⟨(R u93 Z1287 93),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2614 113),Z4194,(R (R Z5780 u32 32) u60 60)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z6440,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1887,(R Z2866 u64 64),(R Z5202 u20 20)⟩,⟨⟨Z755,(R Z6904 u6 6),Z755,Z755⟩,Z2206,(R u109 (R u93 Z3141 93) 109),(R (R Z5375 u20 20) u32 32)⟩,⟨⟨Z1125,(R Z7054 u16 16),Z1125,Z1125⟩,Z2474,Z3671,Z5504⟩,⟨⟨(R u93 Z1506 93),Z7428,(R u93 Z1506 93),(R u93 Z1506 93)⟩,Z2672,(R (R Z4262 u20 20) u26 26),Z5839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z7456 u94 94),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,Z2678,(R (R Z4304 u20 20) u60 60)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z6484,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,(R u109 Z1931 109),Z2873,(R Z5207 u20 20)⟩,⟨⟨Z776,(R Z6913 u6 6),Z776,Z776⟩,(R u107 Z2226 107),(R u109 (R u93 Z3151 93) 109),(R (R Z5380 u20 20) u32 32)⟩,⟨⟨Z1134,Z7068,Z1134,Z1134⟩,(R Z2484 u128 128),Z3682,(R (R Z5608 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5956 u6 6),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1659,(R Z7601 u94 94),Z1659,Z1659⟩,Z2762,(R Z4444 u26 26)⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z6716 u6 6),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,Z2044,(R u113 Z2937 113),(R (R Z5244 u26 26) u60 60)⟩,⟨⟨Z922,(R Z6941 u6 6),Z922,Z922⟩,(R u43 Z2247 43),(R Z3234 u64 64),(R Z5411 u20 20)⟩,⟨⟨(R u23 Z1157 23),(R (R Z7151 u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u113 Z2518 113),Z3759,(R Z5643 u26 26)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6078 u6 6),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1779 u102 102),(R Z7776 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2795,(R Z4584 u32 32)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u38 (R u8 Z2065 8) 38),Z2991,Z5298⟩,⟨⟨Z1022,(R Z6976 u6 6),Z1022,Z1022⟩,(R u109 Z2316 109),Z3399,(R Z5464 u32 32)⟩,⟨⟨Z1238,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1238,Z1238⟩,(R u113 Z2557 113),Z3875,(R Z5769 u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6248 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1850,(R Z2837 u87 87),Z4704⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R Z6883 u64 64) u128 128),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3099 u128 128),(R Z5322 u20 20)⟩,⟨⟨Z1097,(R (R (R Z7021 u6 6) u64 64) u128 128),Z1097,Z1097⟩,(R u45 (R u43 Z2393 43) 45),Z3491,Z5493⟩,⟨⟨Z1353,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1353,Z1353⟩,Z2659,Z4220,(R Z5785 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u14 Z1539 14),(R Z7492 u94 94),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2714 113),Z4344⟩,⟨⟨Z341,(R (R (R Z6598 u64 64) u94 94) u128 128),Z341,Z341⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2882,Z5216⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z6920 u6 6) u16 16),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u107 Z2230 107),Z3176,(R (R Z5387 u20 20) u60 60)⟩,⟨⟨(R Z1143 u94 94),(R Z7086 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u113 Z2506 113),Z3688,(R (R Z5613 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6025 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2773,(R Z4466 u26 26)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z6723 u6 6),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z2049,Z2975,(R Z5270 u32 32)⟩,⟨⟨Z932,(R Z6956 u6 6),Z932,Z932⟩,(R u107 Z2270 107),(R Z3258 u128 128),(R (R Z5415 u20 20) u60 60)⟩,⟨⟨(R u23 Z1161 23),(R Z7180 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u49 Z2526 49),Z3763,(R Z5649 u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6100 u6 6) u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1784,(R (R (R Z7786 u64 64) u94 94) u128 128),Z1784,Z1784⟩,(R u23 Z2805 23),Z4604⟩,⟨⟨(R u107 Z556 107),(R (R Z6817 u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2080,Z2995,Z5302⟩,⟨⟨Z1031,(R (R (R Z6981 u6 6) u64 64) u128 128),Z1031,Z1031⟩,(R u109 Z2321 109),Z3439,(R (R Z5470 u32 32) u60 60)⟩,⟨⟨(R (R Z1248 u72 72) u87 87),(R Z7328 u16 16),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u49 Z2579 49),Z3880,(R Z5773 u32 32)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1875,Z2841,(R Z4728 u60 60)⟩,⟨⟨Z724,(R Z6889 u6 6),Z724,Z724⟩,(R Z2176 u46 46),(R (R Z3103 u92 92) u128 128),(R (R (R Z5342 u20 20) u26 26) u32 32)⟩,⟨⟨Z1104,(R (R (R Z7026 u6 6) u64 64) u128 128),Z1104,Z1104⟩,(R u109 (R u107 Z2419 107) 109),Z3601,Z5497⟩,⟨⟨(R (R Z1359 u92 92) u94 94),(R Z7414 u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,Z2664,Z4240,Z5796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5863 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7566 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2726 113),Z4350⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6664,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z2018,(R Z2890 u128 128),Z5220⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6928 u6 6) u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2238 107),(R Z3205 u128 128),(R Z5402 u20 20)⟩,⟨⟨(R u23 Z1149 23),Z7107,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u113 Z2510 113),Z3712,(R Z5621 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6042 u6 6),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7656 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2782,(R Z4568 u32 32)⟩,⟨⟨(R u65 Z446 65),Z6733,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u38 (R u8 Z2053 8) 38),Z2983,(R (R Z5274 u32 32) u60 60)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z6963 u6 6),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,(R u107 Z2276 107),Z3263,(R Z5434 u26 26)⟩,⟨⟨(R u23 Z1165 23),(R (R Z7237 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u113 Z2549 113),Z3826,(R Z5754 u32 32)⟩⟩,⟨⟨⟨Z177,Z6120,Z177,Z177⟩,⟨(R u107 Z1818 107),(R (R Z7816 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2818,Z4656⟩,⟨⟨Z618,(R Z6849 u94 94),Z618,Z618⟩,(R (R Z2097 u72 72) u102 102),Z2999,Z5309⟩,⟨⟨(R Z1039 u92 92),(R (R Z7004 u6 6) u94 94),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2326 109),Z3455,Z5477⟩,⟨⟨(R (R Z1252 u72 72) u87 87),(R (R Z7366 u16 16) u94 94),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u113 Z2605 113),Z3884,(R Z5777 u32 32)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6392,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1884,(R Z2862 u64 64),(R (R Z5198 u20 20) u32 32)⟩,⟨⟨(R Z750 u11 11),(R Z6898 u6 6),(R Z750 u11 11),(R Z750 u11 11)⟩,Z2203,(R u109 Z3134 109),(R (R Z5350 u20 20) u26 26)⟩,⟨⟨Z1113,(R (R (R Z7035 u6 6) u64 64) u128 128),Z1113,Z1113⟩,(R (R Z2456 u46 46) u64 64),Z3649,Z5501⟩,⟨⟨(R u27 (R Z1386 u11 11) 27),Z7419,(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,Z2669,Z4248,Z5806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5869 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1602 93),Z7574,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u38 Z2748 38),Z4366⟩,⟨⟨(R u8 Z359 8),(R (R Z6708 u64 64) u128 128),(R u8 Z359 8),(R u8 Z359 8)⟩,Z2032,(R u113 Z2921 113),(R Z5240 u26 26)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z6934 u6 6),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z2242,(R Z3209 u94 94),(R Z5407 u20 20)⟩,⟨⟨(R u23 Z1153 23),Z7125,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u113 Z2514 113),Z3719,(R Z5636 u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6056 u6 6),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1755,(R (R Z7677 u64 64) u128 128),Z1755,Z1755⟩,(R Z2786 u102 102),(R Z4576 u32 32)⟩,⟨⟨Z495,Z6757,Z495,Z495⟩,(R u38 Z2060 38),Z2987,(R Z5282 u60 60)⟩,⟨⟨Z1016,(R (R (R Z6970 u6 6) u64 64) u128 128),Z1016,Z1016⟩,(R (R u45 Z2312 45) u46 46),Z3392,(R Z5439 u26 26)⟩,⟨⟨Z1201,(R (R Z7291 u64 64) u128 128),Z1201,Z1201⟩,(R u113 Z2553 113),Z3840,(R (R Z5758 u32 32) u60 60)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6160,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1833,(R (R Z7852 u64 64) u128 128),Z1833,Z1833⟩,Z2830,Z4676⟩,⟨⟨(R u109 Z657 109),(R (R Z6862 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z2101 u72 72) u102 102),(R u107 Z3033 107),(R (R Z5314 u20 20) u26 26)⟩,⟨⟨(R u93 Z1077 93),(R Z7012 u6 6),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2358 109),Z3463,Z5488⟩,⟨⟨(R u93 Z1299 93),(R Z7377 u16 16),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2616 113),Z4196,(R Z5781 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z6448 u64 64) u128 128),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,Z1888,Z2867,(R Z5203 u20 20)⟩,⟨⟨Z758,(R Z6905 u6 6),Z758,Z758⟩,(R u43 Z2212 43),(R u109 Z3143 109),(R (R Z5376 u20 20) u32 32)⟩,⟨⟨Z1127,(R Z7055 u16 16),Z1127,Z1127⟩,Z2476,Z3672,Z5505⟩,⟨⟨(R u93 Z1507 93),Z7429,(R u93 Z1507 93),(R u93 Z1507 93)⟩,Z2673,(R (R Z4274 u20 20) u32 32),Z5842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19458 ok19458)
