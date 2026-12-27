import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s20829 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 112163273834572) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 1144026468424073292) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 1062963868517138492) (lf 1679437) (lf 1679437)) (lf 139654017630414)) (node (node (lf 110512261243017) (lf 83569326391320) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617462112403) (lf 1004410478573158414) (lf 100617462112403) (lf 100617462112403)) (lf 64327135043605) (lf 16980599019)) (node (node (lf 3422740499) (lf 900819985864507420) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974297) (lf 950373882530496562) (lf 101717107974297) (lf 101717107974297)) (lf 1728715) (lf 3522847)) (node (node (lf 2080595987) (lf 927843789094633530) (lf 2080595987) (lf 2080595987)) (node (lf 1144019871287689374) (lf 828752501322055700) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16443580645) (lf 3252619))) (node (node (node (lf 872488965) (lf 83572547616792) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 122605076635662) (lf 828755251310133384) (lf 828755251310133384)) (lf 8117504253868195217548) (lf 16443662515)) (node (node (lf 11476885643) (lf 1144019868669952024) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 950373880517230612) (lf 29140480991253) (lf 29140480991253)) (lf 581655) (lf 14093884496544902529118)) (node (node (lf 46731190509573) (lf 12885688348) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064487979) (lf 116012436029500) (lf 33539064487979) (lf 33539064487979)) (lf 6241755165) (lf 3424565)) (node (node (lf 1302559) (lf 1144052855092527228) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 101166076100644) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047) (lf 3359103))) (node (node (node (lf 13221666949) (lf 86871083057182) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1004400582834143244) (lf 130303739076749) (lf 130303739076749)) (lf 131405532717199) (lf 139104664330421)) (node (node (lf 918813498284261508) (lf 954849988058529820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 1071979317867429924) (lf 134702591025317) (lf 134702591025317)) (lf 2023575) (lf 2080960)) (node (node (lf 1237015) (lf 819747501761806366) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1062972121565462608) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 53332622934104) (lf 3227973)) (node (node (lf 10604445840) (lf 900818887963639860) (lf 10604445840) (lf 10604445840)) (node (lf 15503777927) (lf 8560145027595900534826) (lf 15503777927) (lf 15503777927)) (lf 7181262891) (lf 89620801110044))) (node (node (node (lf 7305658333200028598407) (lf 12886081632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 909327) (lf 1098994316951322636) (lf 909327) (lf 909327)) (lf 114912858317001) (lf 16577781943)) (node (node (lf 7600770206283894702214) (lf 100067101294620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669491) (lf 122606955495466) (lf 135802102669491) (lf 135802102669491)) (lf 761931) (lf 3277077)) (node (node (lf 10330573011789929414664) (lf 1144019869072605214) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 1062924286098374664) (lf 69823216705567) (lf 69823216705567)) (lf 1892547) (lf 3359063)) (node (node (lf 99517413531813) (lf 900825491073204282) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 1044949475108126800) (lf 128107132035209) (lf 128107132035209)) (lf 139104127590605) (lf 810737553727979550)))) (node (node (node (node (lf 1204357) (lf 12886237280) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1135023667215827028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625501773) (lf 1071986461069115452) (lf 59929625501773) (lf 59929625501773)) (lf 909421)) (node (node (lf 7379454317793767399558) (lf 7822131139562495524888) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102816619585683) (lf 1062972117136277518) (lf 102816619585683) (lf 102816619585683)) (lf 134704738771141) (lf 17114816699)) (node (node (lf 10403094675) (lf 1135007169977434140) (lf 10403094675) (lf 10403094675)) (node (lf 106115288703145) (lf 14161477692) (lf 106115288703145) (lf 106115288703145)) (lf 1663131) (lf 3309861)) (node (node (lf 10671579275) (lf 1144016571208810554) (lf 10671579275) (lf 10671579275)) (node (lf 1581241) (lf 7010564470111323176980) (lf 1581241) (lf 1581241)) (lf 15906676933) (lf 3449251))) (node (node (node (lf 2483134469) (lf 11275468828) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 1004393985495842824) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8707854109071898083468) (lf 2007157)) (node (node (lf 42333143932933) (lf 954846690329395224) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325524299813) (lf 1098994317488193556) (lf 64325524299813) (lf 64325524299813)) (lf 1827033) (lf 115457101795695841518534718)) (node (node (lf 117108257235091) (lf 1144024264971190300) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 130856044576828) (lf 34638576115755) (lf 34638576115755)) (lf 16980353229) (lf 3424567)) (node (node (lf 10551960982613777367054) (lf 12886311008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 1098968476816998436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870068535266164902) (lf 3473791))) (node (node (node (lf 1006706695) (lf 113260973129806) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303820) (lf 950363984375562252) (lf 129753983303820) (lf 129753983303820)) (lf 8781650092566125297806) (lf 1135041812513849524)) (node (node (lf 5301723147) (lf 11544100892) (lf 5301723147) (lf 5301723147)) (node (lf 1098979476296319140) (lf 116010826121254) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 729173) (lf 3252619)) (node (node (lf 10268893331) (lf 92369580720158) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 1062977069569114216) (lf 68723570860061) (lf 68723570860061)) (lf 942181) (lf 3391821)) (node (node (lf 303139) (lf 9298113875234985246772) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 855781789896507442) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 12886237212))) (node (node (node (lf 110510650499207) (lf 138548129792096) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449436175) (lf 1004392886386851854) (lf 7449436175) (lf 7449436175)) (lf 114912791199888) (lf 206716105818200)) (node (node (lf 927828394254614662) (lf 116559775957020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669479) (lf 950373881993625642) (lf 135802102669479) (lf 135802102669479)) (lf 1007691) (lf 3490073)) (node (node (lf 12416393367) (lf 1144001175227203614) (lf 12416393367) (lf 12416393367)) (node (lf 8523341855) (lf 7674593210272011567118) (lf 8523341855) (lf 8523341855)) (lf 1925283) (lf 3391835)) (node (node (lf 125906229469349) (lf 900822186498523194) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262138234951729288) (lf 1071984267011932264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135037413930598604) (lf 12886278307)))) (node (node (node (node (lf 1204359) (lf 109964249792584) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 954875277631717452) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 8781695118660283990078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315726417)) (node (node (lf 5033287691) (lf 864790094702608408) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273753084066) (lf 950349691261059092) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 9003002018649834406036) (lf 68727329366077)) (node (node (lf 12013756563) (lf 954865381221548060) (lf 12013756563) (lf 12013756563)) (node (lf 864792845495992488) (lf 116012436881488) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510321749) (lf 3244331)) (node (node (lf 837756402512576650) (lf 109962437853256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 1044936278552674324) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3187075))) (node (node (node (lf 9463472261) (lf 109960827043868) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 1071979315988381704) (lf 129205167038635) (lf 129205167038635)) (lf 100949364644900102929465358) (lf 8389566517)) (node (node (lf 95117487743115) (lf 1143997876692320280) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950764670996) (lf 1004396186398179364) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1728711) (lf 17114783983)) (node (node (lf 117110136316053) (lf 954876376337989660) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 1044951124778221630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 778319) (lf 3506491)) (node (node (lf 12819095707) (lf 138550008840288) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1062940778772791334) (lf 1630279) (lf 1630279)) (lf 128108474212521) (lf 13087801488))) (node (node (node (lf 10134560903) (lf 109962706681928) (lf 10134560903) (lf 10134560903)) (node (lf 516139) (lf 950373879980359692) (lf 516139) (lf 516139)) (lf 53331750412365) (lf 2023543)) (node (node (lf 87420906365067) (lf 12886278172) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296204436) (lf 1004417077253636134) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510288921) (lf 3547567)) (node (node (lf 10671546515) (lf 810734800788160542) (lf 10671546515) (lf 10671546515)) (node (lf 11658900734477227950108) (lf 1071986467847127148) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 106994141370981130044981282) (lf 3457359)) (node (node (lf 1351843) (lf 837769592691966006) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 104465953177660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9224444023324234301610) (lf 6442737692))) (node (node (node (lf 92918464454789) (lf 94568200765464) (lf 92918464454789) (lf 92918464454789)) (node (lf 32439284441139) (lf 1004396184921784334) (lf 32439284441139) (lf 32439284441139)) (lf 696403) (lf 2056315)) (node (node (lf 9731956873) (lf 819754091852234780) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1062972119015325738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827037) (lf 3440925)) (node (node (lf 101715094446217) (lf 1135006073419169844) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 855761998687207438) (lf 106115691372703) (lf 106115691372703)) (lf 7852597349) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 1135009369001033786) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 1062953972912341052) (lf 5302231115) (lf 5302231115)) (lf 1040495) (lf 13087637600)))) (node (node (node (node (lf 1597579) (lf 116561319559252) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 1144027563506270286) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 8781713142954398154832) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260479568)) (node (node (lf 13624254603) (lf 837753100017549336) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 116010825973780) (lf 1482805) (lf 1482805)) (lf 974937) (lf 16980549869)) (node (node (lf 15944596496389) (lf 109964048269340) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 134154580066420) (lf 1531963) (lf 1531963)) (lf 6241820749) (lf 3227955)) (node (node (lf 10478164998020038606868) (lf 1144027566325088334) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 9002866873271107174420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3441021))) (node (node (node (lf 10000375941) (lf 9664462876) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 1004392886252634124) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912858267791) (lf 139104664576181)) (node (node (lf 112709673787525) (lf 819741997224149020) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 950373881590972452) (lf 99517816152213) (lf 99517816152213)) (lf 2023647) (lf 17114833089)) (node (node (lf 954862087250813074) (lf 1135023662652096540) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816351084699) (lf 1062965523690389572) (lf 102816351084699) (lf 102816351084699)) (lf 2089183) (lf 3277117)) (node (node (lf 10671562897) (lf 837768493180338228) (lf 10671562897) (lf 10671562897)) (node (lf 15503794375) (lf 936849888971980842) (lf 15503794375) (lf 15503794375)) (lf 128108407095464) (lf 819744752580083736))) (node (node (node (lf 11208351879) (lf 98965710962740) (lf 11208351879) (lf 11208351879)) (node (lf 319503) (lf 1062965519932293132) (lf 319503) (lf 319503)) (lf 6510223439) (lf 17114783987)) (node (node (lf 113810124972175) (lf 11275075612) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544503480342) (lf 950357389318963242) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14564368537) (lf 3260685)) (node (node (lf 12282159239) (lf 837756398552432670) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 855785093397463048) (lf 34638576148511) (lf 34638576148511)) (lf 1876163) (lf 3424597)) (node (node (lf 1351717) (lf 927841585239539766) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1062953978012991550) (lf 128107132035269) (lf 128107132035269)) (lf 13429788191944845590604) (lf 138549404860444))) (node (node (node (lf 110512261111941) (lf 105563317043224) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031319406406334308386) (lf 116008006680590) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1990867) (lf 8255332411)) (node (node (lf 14026940557) (lf 1135006070465789980) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 1099000916034355242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3408159)) (node (node (lf 7969822186296669536392) (lf 1135007172930797622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200551866551) (lf 8560226076996030562318) (lf 140200551866551) (lf 140200551866551)) (lf 7852564549) (lf 3285391)) (node (node (lf 10847144912192639614982) (lf 109964048465992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 1044942872669356092) (lf 15772278987) (lf 15772278987)) (lf 140203773452495) (lf 100066497658934))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262583898190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 954876383585796174) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928820162635) (lf 1071971067906097212) (lf 59928820162635) (lf 59928820162635)) (lf 1144045712696983758)) (node (node (lf 6198790635083801870468) (lf 1134990677302804504) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133602945179827) (lf 1004417075643023374) (lf 133602945179827) (lf 133602945179827)) (lf 102762974726248130400632900) (lf 16980598971)) (node (node (lf 3422773267) (lf 918834384642424860) (lf 3422773267) (lf 3422773267)) (node (lf 106115288719529) (lf 1044951123972915250) (lf 106115288719529) (lf 106115288719529)) (lf 2056403) (lf 3178789)) (node (node (lf 2080595979) (lf 954865386858905658) (lf 2080595979) (lf 2080595979)) (node (lf 1144019871287656606) (lf 738671706776043540) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15638241477) (lf 3375481))) (node (node (node (lf 2483101701) (lf 810731505474502680) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 14161477727) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8707800064226900869260) (lf 16577880243)) (node (node (lf 13624500363) (lf 7600959361861928157208) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1044951121959649300) (lf 64324987412517) (lf 64324987412517)) (lf 974871) (lf 14093884496544902398014)) (node (node (lf 46732801187861) (lf 138551351017500) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487963) (lf 127557509644348) (lf 33539064487963) (lf 33539064487963)) (lf 8389369885) (lf 3506485)) (node (node (lf 10551960965571011592206) (lf 98967590010932) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 855785095276511268) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3383707))) (node (node (node (lf 13221798021) (lf 100066833596470) (lf 13221798021) (lf 13221798021)) (node (lf 95119165653132) (lf 116010825908236) (lf 95119165653132) (lf 95119165653132)) (lf 131405532684431) (lf 134705544077493)) (node (node (lf 7527046280383705464964) (lf 86867861291036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 950352991003951142) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002143725928598) (lf 2064576)) (node (node (lf 2080579607) (lf 837761900271321118) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 1071972723750453328) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332622934096) (lf 3293509)) (node (node (lf 12886196376) (lf 918833286473154612) (lf 12886196376) (lf 12886196376)) (node (lf 8486430125394151096454) (lf 8560226092389193351210) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 107212987154460))) (node (node (node (lf 1122313) (lf 109960827240520) (lf 1122313) (lf 1122313)) (node (lf 4228210727) (lf 1099000914021089292) (lf 4228210727) (lf 4228210727)) (lf 114912858316945) (lf 1144050111280365750)) (node (node (lf 927820697673220230) (lf 102266124582940) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091751) (lf 950363986388828202) (lf 105015777091751) (lf 105015777091751)) (lf 1007709) (lf 3375385)) (node (node (lf 1261056275853262856) (lf 900806793335734302) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228309023) (lf 855785093665898508) (lf 4228309023) (lf 4228309023)) (lf 1892515) (lf 3424599)) (node (node (lf 95119098552453) (lf 105565599301690) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443769540) (lf 1062963873617641552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127590573) (lf 105564056305694)))) (node (node (node (node (lf 1335429) (lf 12885688387) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 138551351017568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 8560226103384309628990) (lf 59928820162573) (lf 59928820162573)) (lf 7449944145)) (node (node (lf 7379454317793767399556) (lf 711652310450946072) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 133603213631667) (lf 1071972719321268238) (lf 133603213631667) (lf 133603213631667)) (lf 134704470204565) (lf 16846315707)) (node (node (lf 12013707411) (lf 1144014369366392860) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703129) (lf 116011228921918) (lf 106115288703129) (lf 106115288703129)) (lf 2056347) (lf 3326245)) (node (node (lf 12550660251) (lf 112163072311372) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 9002812830075578630164) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3473785))) (node (node (node (lf 4630618117) (lf 11543904284) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 950352988990685192) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 8389566579)) (node (node (lf 1206980094170578948) (lf 9298113859841822457880) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299797) (lf 950350791846445092) (lf 64325524299797) (lf 64325524299797)) (lf 1777863) (lf 17114816759)) (node (node (lf 117110136283283) (lf 954875276826345500) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 130856849883196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 138553297895628) (lf 3506487)) (node (node (lf 86441664369572064459407374) (lf 109962706288712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 101166210318374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3506559))) (node (node (node (lf 2617319431) (lf 11275468896) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1004407179904008204) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8781650092566125265038) (lf 1103514964915290292)) (node (node (lf 2080497671) (lf 98967321215004) (lf 2080497671) (lf 2080497671)) (node (lf 1098979476296319124) (lf 116009617293350) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 5973385241) (lf 3285391)) (node (node (lf 10671562903) (lf 1134999475678314526) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810909) (lf 1071984268823871592) (lf 68723570810909) (lf 68723570810909)) (lf 942187) (lf 3457357)) (node (node (lf 319523) (lf 1135006070466150452) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1098976173398392882) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 13087801372))) (node (node (node (lf 92919001325703) (lf 139647641436256) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449403407) (lf 950350790370050062) (lf 7449403407) (lf 7449403407)) (lf 114912791167120) (lf 1693418338862825560)) (node (node (lf 79724190736521) (lf 11543511068) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 1004417077522071594) (lf 105015642841255) (lf 105015642841255)) (lf 614427) (lf 3522841)) (node (node (lf 10268876937) (lf 11544100960) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405495) (lf 7674611224670521081870) (lf 106115691405495) (lf 106115691405495)) (lf 1990851) (lf 3440987)) (node (node (lf 99517413499013) (lf 918836585008037946) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 1071986466035187820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135037413930598572) (lf 13087801512)))) (node (node (node (node (lf 1597575) (lf 112163273048140) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 1135019264605683788) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 8781713133058793504830) (lf 130305886871749) (lf 130305886871749)) (lf 893033)) (node (node (lf 9597722763) (lf 810731502253277208) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 950350790772703252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9002984002601856041108) (lf 14020088513050675216444)) (node (node (lf 7748434236364146507923) (lf 102261024309276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992472) (lf 127557510299752) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510321741) (lf 3260715)) (node (node (lf 33537050976269) (lf 112161461108812) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 1062950677062189076) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3375485))) (node (node (node (lf 10000343173) (lf 112159850332188) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 1004380791624548364) (lf 837764100167843978) (lf 837764100167843978)) (lf 100949364644900102929432590) (lf 7852433461)) (node (node (lf 112709673787531) (lf 92369580179484) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 116010826104868) (lf 101716973740197) (lf 101716973740197)) (lf 2023635) (lf 17114783935)) (node (node (lf 117110136283269) (lf 113256140750876) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 1071972722542493758) (lf 105015911276715) (lf 105015911276715)) (lf 1040479) (lf 3522875)) (node (node (lf 10671546511) (lf 139649520484448) (lf 10671546511) (lf 10671546511)) (node (lf 5302198343) (lf 8781587019075087368230) (lf 5302198343) (lf 5302198343)) (lf 128108541542600) (lf 13087408224))) (node (node (node (lf 11208302727) (lf 113261241565262) (lf 11208302727) (lf 11208302727)) (node (lf 352271) (lf 1004417075508805644) (lf 352271) (lf 352271)) (lf 5436465229) (lf 1040503)) (node (node (lf 113809185431691) (lf 112161460944924) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 1062965521677123622) (lf 1499191) (lf 1499191)) (lf 729161) (lf 3293449)) (node (node (lf 12282159251) (lf 864791194616905758) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064065564) (lf 1071986461069115487) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 1892581) (lf 3539279)) (node (node (lf 1368227) (lf 105565330866230) (lf 1368227) (lf 1368227)) (node (lf 114912455614661) (lf 130854232637500) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 10939531292))) (node (node (node (lf 110510650499205) (lf 810731499300290584) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284424723) (lf 950357387439915022) (lf 32439284424723) (lf 32439284424723)) (lf 679955) (lf 8523849851)) (node (node (lf 14026940559) (lf 837768490630152220) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1071972721200316458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3490077)) (node (node (lf 12416393353) (lf 918834390816620598) (lf 12416393353) (lf 12416393353)) (node (lf 140200686117047) (lf 882783596854083598) (lf 140200686117047) (lf 140200686117047)) (lf 7047258181) (lf 3228003)) (node (node (lf 8412526037914533249156) (lf 1144016568389992506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 1071961172301299772) (lf 13893214411) (lf 13893214411)) (lf 909391) (lf 954862087988478004)))) (node (node (node (node (lf 1335443) (lf 138551552344160) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 1135023662652194900) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629957) (lf 8781713156148537688168) (lf 130306960629957) (lf 130306960629957)) (lf 7852679219)) (node (node (lf 10403045515) (lf 927847086555775000) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834789) (lf 116008409333780) (lf 33538661834789) (lf 33538661834789)) (lf 729111) (lf 16980484317)) (node (node (lf 29139004497941) (lf 112163071557660) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638710399027) (lf 104459175182396) (lf 34638710399027) (lf 34638710399027)) (lf 8389369941) (lf 3277107)) (node (node (lf 10478164998020038606860) (lf 116559507619924) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747322053) (lf 828760198977306660) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3473789))) (node (node (node (lf 11074117765) (lf 138548129792028) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1004393985764278284) (lf 95119232770189) (lf 95119232770189)) (lf 131405666967695) (lf 134706483601589)) (node (node (lf 112711552868493) (lf 837756396002066460) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 1044951123033391140) (lf 134702322573477) (lf 134702322573477)) (lf 1826967) (lf 2081020)) (node (node (lf 7822230218758660702340) (lf 1144030862041055260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855786745484361882) (lf 1071972722945146948) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826975) (lf 3309885)) (node (node (lf 12953313433) (lf 954868686199095348) (lf 12953313433) (lf 12953313433)) (node (lf 13490512007) (lf 855777391849996330) (lf 13490512007) (lf 13490512007)) (lf 1925227) (lf 89620398997528))) (node (node (node (lf 13355835527) (lf 100065222590518) (lf 13355835527) (lf 13355835527)) (node (lf 909351) (lf 1062972117002059788) (lf 909351) (lf 909351)) (lf 5436448841) (lf 16577880247)) (node (node (lf 113810124955787) (lf 138549740404764) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730988573316399126) (lf 116010826154026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14564270233) (lf 3293453)) (node (node (lf 1253401) (lf 918839887703670814) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 882780298319200264) (lf 69823216705591) (lf 69823216705591)) (lf 1876131) (lf 3473749)) (node (node (lf 1315079680977813508) (lf 954863183003811894) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912455598217) (lf 1071961177267748926) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639757) (lf 138551552344092))) (node (node (node (lf 92919001391241) (lf 900803493189877784) (lf 92919001391241) (lf 92919001391241)) (node (lf 92487031301390908245950482) (lf 950363984509779982) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1728659) (lf 8255266875)) (node (node (lf 14026940553) (lf 1144013269854748700) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 116010826219570) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827019) (lf 3440927)) (node (node (lf 1269787) (lf 1144014372185554998) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 8707800029585975410702) (lf 140200551866527) (lf 140200551866527)) (lf 7852564517) (lf 3375473)) (node (node (lf 100616656707719) (lf 927853686309896268) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 1062957271447273532) (lf 13893197963) (lf 13893197963)) (lf 139654017663206) (lf 107214598307894))))) (node (node (node (node (node (lf 1106053) (lf 116561320345684) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 113262583349326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928820162629) (lf 1062977062656868412) (lf 59928820162629) (lf 59928820162629)) (lf 7449976937)) (node (node (lf 7379382255801213173892) (lf 1143997876691763224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816485367955) (lf 1044951121556996110) (lf 102816485367955) (lf 102816485367955)) (lf 102762089264516544363790356) (lf 17114816755)) (node (node (lf 82814444134824463330082835) (lf 954863182198259740) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719513) (lf 1062965522482430002) (lf 106115288719513) (lf 106115288719513)) (lf 1728667) (lf 3227941)) (node (node (lf 3959676955) (lf 102265856458810) (lf 3959676955) (lf 3959676955)) (node (lf 12953575609) (lf 9002749779680795328532) (lf 12953575609) (lf 12953575609)) (lf 15638241445) (lf 3408249))) (node (node (node (lf 4630585349) (lf 83572548173848) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 1004379691844468744) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8707854109071898132620) (lf 16846315699)) (node (node (lf 7453250302387237781643) (lf 918817893310365720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1062965520469164052) (lf 64324987412501) (lf 64324987412501)) (lf 103367511432038938879508502) (lf 14093884496544365527102)) (node (node (lf 83417800140907063963435012) (lf 109957605818396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67624059232307) (lf 129749620514876) (lf 67624059232307) (lf 67624059232307)) (lf 14832804045) (lf 3359031)) (node (node (lf 10551960982613777399830) (lf 100067101638710) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377182341) (lf 1098979475154960420) (lf 125908377182341) (lf 125908377182341)) (lf 16577781927) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 102265856852026) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129753983303844) (lf 122607895674892) (lf 129753983303844) (lf 129753983303844)) (lf 8781650092566125297862) (lf 1135041812513980628)) (node (node (lf 918828891447050372) (lf 1134993975837704220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 1004396186532397094) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 3162371)) (node (node (lf 3691192343) (lf 918826693564137502) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 1071979320820219984) (lf 33539064504349) (lf 33539064504349)) (lf 53332622901328) (lf 3342661)) (node (node (lf 12886196368) (lf 927840485727911988) (lf 12886196368) (lf 12886196368)) (node (lf 1646665) (lf 101167015624754) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 11544059932))) (node (node (node (lf 1188989884648439812) (lf 113259362123854) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2886000655) (lf 950340894765252622) (lf 2886000655) (lf 2886000655)) (lf 114912858284177) (lf 1693418338862825560)) (node (node (lf 927828394321764490) (lf 12886310940) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505339063) (lf 1004407181917274154) (lf 135802505339063) (lf 135802505339063)) (lf 761883) (lf 3408153)) (node (node (lf 10268893333) (lf 954849988864278558) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 1044936278015803404) (lf 8523341879) (lf 8523341879)) (lf 1990891) (lf 3490135)) (node (node (lf 125905692598437) (lf 1135012671696896058) (lf 125905692598437) (lf 125905692598437)) (node (lf 7969930299079227113608) (lf 1071971072872398928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307497500845) (lf 89620801650718)))) (node (node (node (node (lf 1597573) (lf 13087801440) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 139650862661728) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 8707800055974254477374) (lf 59928551661581) (lf 59928551661581)) (lf 909417)) (node (node (lf 1006739467) (lf 92369178066968) (lf 1006739467) (lf 1006739467)) (node (lf 133602945163411) (lf 1071979316391034894) (lf 133602945163411) (lf 133602945163411)) (lf 9003002018649834406084) (lf 16846250171)) (node (node (lf 10403111059) (lf 105565598990364) (lf 10403111059) (lf 10403111059)) (node (lf 101716973658265) (lf 122608298688574) (lf 101716973658265) (lf 101716973658265)) (lf 9224371956932425629850) (lf 3309863)) (node (node (lf 12550627475) (lf 12886278240) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 101165002358804) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3506553))) (node (node (node (lf 4630683653) (lf 100065222246428) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 1004396184519131144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 100949364644900102929465414) (lf 8389566565)) (node (node (lf 1207006482449645572) (lf 9371900836136794882072) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987297813) (lf 1004393987374891044) (lf 64324987297813) (lf 64324987297813)) (lf 2023641) (lf 17114816751)) (node (node (lf 99516071190661) (lf 1135019264605519900) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550600218) (lf 134154579509308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1826911) (lf 3359035)) (node (node (lf 10671579287) (lf 954875282731991116) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 855785095410728998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 860233) (lf 3539327))) (node (node (node (lf 4764852231) (lf 138549740568700) (lf 4764852231) (lf 4764852231)) (node (lf 129753983254668) (lf 950367282910494732) (lf 129753983254668) (lf 129753983254668)) (lf 8781650092016033906830) (lf 9298262528114529304756)) (node (node (lf 5301723143) (lf 100066832859164) (lf 5301723143) (lf 5301723143)) (node (lf 9002839869819446395028) (lf 950363986120392742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288969) (lf 3293443)) (node (node (lf 10268893319) (lf 1144006674933071902) (lf 10268893319) (lf 10268893319)) (node (lf 1423171021246464028) (lf 1071984269629177960) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 876611) (lf 3359055)) (node (node (lf 352291) (lf 1144013269855109172) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 8707718984583891894322) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155) (lf 113262784528412))) (node (node (node (lf 110511187370119) (lf 711652306021744664) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567259275278) (lf 1004393985898496014) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 114912656949392) (lf 206716105719896)) (node (node (lf 9731956877) (lf 138550008840220) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841239) (lf 1044951123436044330) (lf 105015642841239) (lf 105015642841239)) (lf 1007643) (lf 3375389)) (node (node (lf 12416393365) (lf 105565197238324) (lf 12416393365) (lf 12416393365)) (node (lf 106115691405471) (lf 8560054940210190172174) (lf 106115691405471) (lf 106115691405471)) (lf 1990819) (lf 3490139)) (node (node (lf 125906229502117) (lf 927843784262795322) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443753096) (lf 882809985133166652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1957999) (lf 11275075619)))) (node (node (node (node (lf 1204363) (lf 113262784675918) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 1144026463994642508) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 8707908152260916215888) (lf 112713566560397) (lf 112713566560397)) (lf 893009)) (node (node (lf 10403029131) (lf 7822239225953552613400) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 950352989795991572) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 9003002017000365523092) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 1135009369000722460) (lf 1220629) (lf 1220629)) (node (lf 864792845495894168) (lf 129756533555308) (lf 864792845495894168) (lf 864792845495894168)) (lf 8389402717) (lf 3522863)) (node (node (lf 10478020865789331144716) (lf 1144026466813460556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 1098979474081218580) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 3391869))) (node (node (node (lf 11074084997) (lf 113259361976348) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 950340894631034892) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 100949364644899552838074382) (lf 68727329169461)) (node (node (lf 112711552835723) (lf 94568603435036) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 116009483075620) (lf 101716973740181) (lf 101716973740181)) (lf 1728663) (lf 17114718399)) (node (node (lf 810731505810817156) (lf 1144027563506122780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1071979319612260414) (lf 105015911211163) (lf 105015911211163)) (lf 778271) (lf 3178813)) (node (node (lf 12819095695) (lf 819754094670823476) (lf 12819095695) (lf 12819095695)) (node (lf 6912860231) (lf 8707664936990316838954) (lf 6912860231) (lf 6912860231)) (lf 128108541542568) (lf 139651064135806))) (node (node (node (lf 13355786375) (lf 11543904352) (lf 13355786375) (lf 13355786375)) (node (lf 909355) (lf 1044951121422778380) (lf 909355) (lf 909355)) (lf 53331750412361) (lf 974903)) (node (node (lf 87420906365063) (lf 113260972589084) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512784544503578646) (lf 1071972720931880998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 729113) (lf 3178765)) (node (node (lf 10671546503) (lf 819742000042917918) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1071986468652433516) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3375445)) (node (node (lf 1400995) (lf 900819987475267638) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 134152767569980) (lf 128106595147973) (lf 128106595147973)) (lf 7315693645) (lf 6442999836))) (node (node (node (lf 92919001325701) (lf 819738698689249304) (lf 92919001325701) (lf 92919001325701)) (node (lf 63225878470707) (lf 116010825924622) (lf 63225878470707) (lf 63225878470707)) (lf 1745107) (lf 8389615675)) (node (node (lf 9731940489) (lf 105565196288028) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1071979318270083114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 3522845)) (node (node (lf 14563877001) (lf 927841590071377974) (lf 14563877001) (lf 14563877001)) (node (lf 140200686117023) (lf 1062927584633257998) (lf 140200686117023) (lf 140200686117023)) (lf 7047258149) (lf 3309923)) (node (node (lf 8412526040113556504708) (lf 918844288031883336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 1098982770468175932) (lf 15772262603) (lf 15772262603)) (lf 8523735119) (lf 98966986031156)))) (node (node (node (node (lf 1597587) (lf 139648916504672) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 1144030862041153620) (lf 128104447385737) (lf 128104447385737)) (lf 130305886822541) (lf 16577896691)) (node (node (lf 11476787339) (lf 954868684320047128) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 950363984912433172) (lf 33538661834773) (lf 33538661834773)) (lf 680007) (lf 1139548161054703836)) (node (node (lf 46731190542357) (lf 113262583201820) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399019) (lf 116011227922492) (lf 34638710399019) (lf 34638710399019)) (lf 6241820701) (lf 3309875)) (node (node (lf 85837127663780156267462668) (lf 138549740404832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 801730897652367396) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 3506557))) (node (node (node (lf 13221601413) (lf 139647641436188) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 950352989259120652) (lf 130303739125925) (lf 130303739125925)) (lf 131405532717255) (lf 139104664461525)) (node (node (lf 112711552835717) (lf 900806791724777500) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 1062965521542905892) (lf 134702322573461) (lf 134702322573461)) (lf 2023623) (lf 17047716032)) (node (node (lf 954862087049461892) (lf 138546787385372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078634) (lf 1044951125986181200) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 436900847076180048) (lf 3350935)) (node (node (lf 12953313425) (lf 105565196648500) (lf 12953313425) (lf 12953313425)) (node (lf 15503843527) (lf 882798990016872490) (lf 15503843527) (lf 15503843527)) (lf 7315742763) (lf 107212585041944))) (node (node (node (lf 11208417415) (lf 1144014370574942262) (lf 11208417415) (lf 11208417415)) (node (lf 516111) (lf 1071972719187050508) (lf 516111) (lf 516111)) (lf 6510223437) (lf 17114783975)) (node (node (lf 113810124955783) (lf 139649252048924) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 122607895920682) (lf 105015777091763) (lf 105015777091763)) (lf 119311240331416) (lf 3358995)) (node (node (lf 10330573011789929414664) (lf 927847086958428190) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341791) (lf 936823494652952584) (lf 4228341791) (lf 4228341791)) (lf 1925351) (lf 3490133)) (node (node (lf 1315106069256880132) (lf 1135007169977778230) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107668906181) (lf 1098982775032021054) (lf 128107668906181) (lf 128107668906181)) (lf 139104127639725) (lf 139648916504604))) (node (node (node (lf 110511187435657) (lf 918817891967795224) (lf 110511187435657) (lf 110511187435657)) (node (lf 92487031319405306755432466) (lf 1004407180038225934) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1744981) (lf 17114833147)) (node (node (lf 936828446616682632) (lf 837769590141796380) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719541) (lf 116010422599730) (lf 106115288719541) (lf 106115288719541)) (lf 2056415) (lf 3473695)) (node (node (lf 2080612379) (lf 105565599891514) (lf 2080612379) (lf 2080612379)) (node (lf 140200551833759) (lf 8781587005880947834894) (lf 140200551833759) (lf 140200551833759)) (lf 6778560549) (lf 3457393)) (node (node (lf 127005875314855) (lf 112163071721548) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 1071964470836232252) (lf 15772246155) (lf 15772246155)) (lf 131407344877774) (lf 107214866743354))))) (node (node (node (node (node (lf 1138821) (lf 12885688355) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 116561118232660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1071984262045827132) (lf 44535388872717) (lf 44535388872717)) (lf 7449976913)) (node (node (lf 7379454317793297612932) (lf 864778000074522648) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 133603213615283) (lf 1062965520066510862) (lf 133603213615283) (lf 133603213615283)) (lf 102762974726248130400632852) (lf 17114816747)) (node (node (lf 10134659219) (lf 100062001020956) (lf 10134659219) (lf 10134659219)) (node (lf 101717107875993) (lf 1071972721737187378) (lf 101717107875993) (lf 101717107875993)) (lf 2056395) (lf 3260709)) (node (node (lf 10671579283) (lf 1135009371954053178) (lf 10671579283) (lf 10671579283)) (node (lf 1581247) (lf 801722101559345172) (lf 1581247) (lf 1581247)) (lf 16443613413) (lf 3424633))) (node (node (node (lf 1409392645) (lf 86871082516508) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 950337595827666952) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8707854107422429315212) (lf 9224480056519836713138)) (node (node (lf 1155085) (lf 927825092565123096) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 1071972719723921428) (lf 33538661720085) (lf 33538661720085)) (lf 1777875) (lf 14093884494345342271550)) (node (node (lf 99516071190675) (lf 1135017065582231580) (lf 99516071190675) (lf 99516071190675)) (node (lf 67624059232299) (lf 129756532932668) (lf 67624059232299) (lf 67624059232299)) (lf 16980353237) (lf 3408183)) (node (node (lf 10551960982613777399822) (lf 102266124894266) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 1062939679261163556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15503777959) (lf 3441023))) (node (node (node (lf 1105927) (lf 112161461502028) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 122604942229516) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8191291231262545068174) (lf 1135041812513980596)) (node (node (lf 1171471) (lf 1144001175226662940) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 950357389050527782) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510288981) (lf 3227907)) (node (node (lf 3691241495) (lf 927833892818894878) (lf 3691241495) (lf 3691241495)) (node (lf 68723570860085) (lf 1098994321514725456) (lf 68723570860085) (lf 68723570860085)) (lf 876645) (lf 3457353)) (node (node (lf 12886147216) (lf 954862083492184116) (lf 12886147216) (lf 12886147216)) (node (lf 57729796874309) (lf 1098979476094484530) (lf 57729796874309) (lf 57729796874309)) (lf 16846282987) (lf 107214463729692))) (node (node (node (lf 92918464454791) (lf 116557897007188) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449436199) (lf 950349690858405902) (lf 7449436199) (lf 7449436199)) (lf 114912724066449) (lf 206716105818216)) (node (node (lf 927828394321764486) (lf 112161729380380) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107859607) (lf 950367284923760682) (lf 101717107859607) (lf 101717107859607)) (lf 680011) (lf 3424537)) (node (node (lf 10268893321) (lf 1134993975838244894) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672799) (lf 1062926485121630220) (lf 69823216672799) (lf 69823216672799)) (lf 1925315) (lf 3359067)) (node (node (lf 99517145063557) (lf 7600959380553625829434) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560226109437932765320) (lf 1062977067757174888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127393965) (lf 107212987695134)))) (node (node (node (node (lf 1138823) (lf 139650862964862) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 1135017065582428232) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 8707908142365311565886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909393)) (node (node (lf 2885787659) (lf 94568201322520) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 1098994317085540366) (lf 133603213598867) (lf 133603213598867)) (lf 8117540287063797563540) (lf 2072701)) (node (node (lf 12013723795) (lf 900822184887795740) (lf 12013723795) (lf 12013723795)) (node (lf 106115288604825) (lf 116011631575108) (lf 106115288604825) (lf 106115288604825)) (lf 1810525) (lf 3162411)) (node (node (lf 12550627467) (lf 138551351378044) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 855785094202769428) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3539321))) (node (node (node (lf 4630814725) (lf 12886081564) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 116007604027400) (lf 102815948431499) (lf 102815948431499)) (lf 100948774286038799349235726) (lf 8389566549)) (node (node (lf 1207006483456303108) (lf 1134990677303361560) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 11363716799950764785684) (lf 950352990869733412) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1777815) (lf 17114816703)) (node (node (lf 117108257235077) (lf 1144026463994478620) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178115550791936065562) (lf 950373883335802942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 794719) (lf 3391803)) (node (node (lf 10671579279) (lf 116559776055380) (lf 10671579279) (lf 10671579279)) (node (lf 8412670172895966150788) (lf 936849888703545382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608430249) (lf 9664225308))) (node (node (node (lf 9597689991) (lf 139649252196478) (lf 9597689991) (lf 9597689991)) (node (lf 352295) (lf 1004410478438940684) (lf 352295) (lf 352295)) (lf 1712209) (lf 1135041811574325428)) (node (node (lf 5301854223) (lf 102265856147484) (lf 5301854223) (lf 5301854223)) (node (lf 1098977826827436180) (lf 1004407181648838694) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 794713) (lf 3350935)) (node (node (lf 12282175639) (lf 94568603975710) (lf 12282175639) (lf 12282175639)) (node (lf 1423205656064114740) (lf 1099005866588143720) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 942147) (lf 3408207)) (node (node (lf 417827) (lf 864793395250806838) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 8781713126461723738162) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 116561319460892))) (node (node (node (lf 110512261111943) (lf 92369177509912) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 950352989393338382) (lf 1466419) (lf 1466419)) (lf 1728595) (lf 206715971502168)) (node (node (lf 114908697059469) (lf 139649520484380) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322675) (lf 1062965521945559082) (lf 135802505322675) (lf 135802505322675)) (lf 104576584825608356753915930) (lf 3391773)) (node (node (lf 14563877013) (lf 98967321575476) (lf 14563877013) (lf 14563877013)) (node (lf 140200686117051) (lf 855785093800116238) (lf 140200686117051) (lf 140200686117051)) (lf 8929278100447367282850) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 954865382027067450) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 1044939574134423612) (lf 1663051) (lf 1663051)) (lf 8523735119) (lf 11275075651)))) (node (node (node (node (lf 1335435) (lf 116559172075604) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 1135020364117311566) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 8781695128555888640080) (lf 130306155323589) (lf 130306155323589)) (lf 860241)) (node (node (lf 11476770955) (lf 819738701508034584) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 950357387842568212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 729159) (lf 16980599029)) (node (node (lf 46731190509587) (lf 1144016568389681180) (lf 46731190509587) (lf 46731190509587)) (node (lf 864792845361676440) (lf 130856045183086) (lf 864792845361676440) (lf 864792845361676440)) (lf 6510321693) (lf 3162419)) (node (node (lf 10478164980977407000588) (lf 113260972736590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1098959680723976212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3416479))) (node (node (node (lf 13221568645) (lf 116557896908828) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 1004384090159480844) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 131405666967751) (lf 139104664576213)) (node (node (lf 95117487743109) (lf 810734797835190300) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 950363985986175012) (lf 134702591025331) (lf 134702591025331)) (lf 1827015) (lf 9408965512754617893054)) (node (node (lf 954846693886673028) (lf 116554675683356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 950373883738456132) (lf 138001528610987) (lf 138001528610987)) (lf 1827023) (lf 3244349)) (node (node (lf 8191210140077751713934) (lf 864793395116589108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 101166478753834) (lf 13893181639) (lf 13893181639)) (lf 128108541313192) (lf 810737553325326360))) (node (node (node (lf 10134610055) (lf 105565197041716) (lf 10134610055) (lf 10134610055)) (node (lf 516135) (lf 1044957718492545036) (lf 516135) (lf 516135)) (lf 5436465225) (lf 8523800631)) (node (node (lf 113809185431687) (lf 116559507521564) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512780695877238806) (lf 1098994318696153126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14564368585) (lf 3244301)) (node (node (lf 12282224791) (lf 864793393640194078) (lf 12282224791) (lf 12282224791)) (node (lf 4228341815) (lf 1099008065611399276) (lf 4228341815) (lf 4228341815)) (lf 1990885) (lf 3391829)) (node (node (lf 1466531) (lf 918834385984782390) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 936853188446388286) (lf 110514274869385) (lf 110514274869385)) (lf 8389501005) (lf 13087014940))) (node (node (node (lf 110511187370117) (lf 837753097467166744) (lf 110511187370117) (lf 110511187370117)) (node (lf 92484965266054652776169490) (lf 122607895691278) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1728707) (lf 8523833403)) (node (node (lf 114908697043081) (lf 98962489376796) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076626847213796245654) (lf 1098994318964588586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 3359007)) (node (node (lf 14564139161) (lf 100066833203254) (lf 14564139161) (lf 14564139161)) (node (lf 105015911309471) (lf 8560145012202737745934) (lf 105015911309471) (lf 105015911309471)) (lf 7315693605) (lf 3342701)) (node (node (lf 1368103) (lf 927851487286640712) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 936856480001851452) (lf 13758980235) (lf 13758980235)) (lf 140203773485263) (lf 107214464090164)))) (node (node (node (node (lf 7158066364012550996100) (lf 139651063988320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1144052852273938528) (lf 128105521160329) (lf 128105521160329)) (lf 8707854109071898132676) (lf 16846332147)) (node (node (lf 13624270987) (lf 105563317600280) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 950367283447365652) (lf 64325524299827) (lf 64325524299827)) (lf 974919) (lf 2089087)) (node (node (lf 46732801155093) (lf 116561118134300) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193466427) (lf 116011630624828) (lf 67624193466427) (lf 67624193466427)) (lf 8389369933) (lf 3391797)) (node (node (lf 10478164998020038557708) (lf 139649252048992) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377215173) (lf 9002812838871671652388) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3539325))) (node (node (node (lf 11074183301) (lf 92369581113374) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 1004396184787566604) (lf 130303739125901) (lf 130303739125901)) (lf 113813078204559) (lf 139104664461493)) (node (node (lf 774698310208405636) (lf 918821190502694940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 1071972720797663268) (lf 101716973625493) (lf 101716973625493)) (lf 1630359) (lf 17047716032)) (node (node (lf 954862087250813060) (lf 139646433230876) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998078618) (lf 1062965524495695952) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 436900847076180048) (lf 3547567)) (node (node (lf 12953264273) (lf 1135012671294242868) (lf 12953264273) (lf 12953264273)) (node (lf 13893165191) (lf 1062942977796046890) (lf 13893165191) (lf 13893165191)) (lf 8255266859) (lf 1144021517937393688))) (node (node (node (lf 13356032135) (lf 102264245846074) (lf 13356032135) (lf 13356032135)) (node (lf 909375) (lf 1071979316256817164) (lf 909375) (lf 909375)) (lf 6510223433) (lf 17114783927)) (node (node (lf 711647915559436422) (lf 98967589650460) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 116009885728810) (lf 101717107957927) (lf 101717107957927)) (lf 761939) (lf 3178773)) (node (node (lf 1261056275853262868) (lf 105563720253470) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8523341883) (lf 1044909887320457224) (lf 8523341883) (lf 8523341883)) (lf 1990887) (lf 3539285)) (node (node (lf 10773348927598900822020) (lf 1144014369366736950) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 1044942878038360132) (lf 128106595131529) (lf 128106595131529)) (lf 130307900154029) (lf 139651063988252))) (node (node (node (lf 110512261177481) (lf 954846689523630104) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816619602099) (lf 950367283044712462) (lf 102816619602099) (lf 102816619602099)) (lf 64327672045637) (lf 16980599027)) (node (node (lf 3422724115) (lf 105565330522140) (lf 3422724115) (lf 3422724115)) (node (lf 101717107974313) (lf 950363986925699122) (lf 101717107974313) (lf 101717107974313)) (lf 1826971) (lf 3490079)) (node (node (lf 3959660571) (lf 918836589839876154) (lf 3959660571) (lf 3959660571)) (node (lf 864796144299327646) (lf 6567779561946705330196) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906709733) (lf 3482023)) (node (node (lf 127004935774343) (lf 1135019269169315916) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634004080183119200394) (lf 1044949469739221052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139654017663182) (lf 109964250579016))))))
set_option maxRecDepth 524288 in
private def p20829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186421685d319d133ce29d83b708ca33ca6b8c6550cd9341e26c8d068823029c20849a99a1626a205cc0b9003d121623884849adf046c28e86330ead35b608e87569993048c6644d6b854a0a7c0cc4d698e520b62366c0030ede1b326a4c3791a91359e28b8d658a6a3352683c6411a0d358e0c78c6183aa31826b0c57f0add357e0a1815e92d711d4293896a9abb046c0af4d5b831e0fdc2864d59822a06626abc27f0591308e29a8367184535562388115090d343629a8d0c8ebb1dc43ae474d8f461d326a9c68319bd354627684e30331353e23884c9024618cc28e848699db11d46764cc388ea330a3bec77f0ef9352613f8d48891b0e7c2464d1189963442683c4750a4e341a38ac73f0e2935362678cdc9a9704740cc4d498602331a3cac4751a0d0bce33482f30f2933fe291811b19fe33940af4d4786c20cf6299833c9a6713546994d459a4219a26a1c4cf1a113496238811d1a493506099812b003d34fe29d8157031606da1e8c5ad07a134f60bf83450236066269dc4bf097a0bd269cc5270d3934de1f9850c9a6b0b4416f82ce8a8314bc2a04d3382be32f43344d31824614743198cc885e71e5c3c242f185e213041794d2f8de61dc43ce4d2d8a3a04740a187569a5719d431883470d250cf619e81a49a5313dc27c833e9a4f11c4692c62f090d124623a86410921348e1bc8cd89a43310c3c24d1f8a5e133c2a0c5150a81347616a832b0e4e1cbe3cb872e9917322c16a47258f461c9268dc7850cd1322e64587249a33336c3c14d1787661d863d187610949345632c865d0add344e39a835099af13b466b496b89b212423d4c7a90ea31dfc3a848c992d62324685c52f1a15344608e815e9a1f14d46854d0d86c6308a305c6550c15342e26785170a81342629785409a0f04c42484d0589a616b4336453d899a117c29e4d0388f21432680cc21003d33fe08d834b03311c0639f87008e531e243944cfd8a2e3352373c7890dcd33ee21d85fc99f31a1c342856e99ef11e4342862699eb14e4344837b0d6d33ce06c844699e311d4292849099df11d42484ced87361232675c46307e61082674c3ef084d339e23a848c99cb1bbc37246f782fa050c37b81a4985b30b40af408b82aa0eec2614089811200140454ce3823a33262388cc899c309fc19d4cdf84fe0cfa66ec5330a811d5e26584710ead336e3d187a099b309fc17a4cd78a66195c1b386a299ab13442a04cd38be21a92668c675199f14d40a3827106b20cac39787970df20692666c7970f291d663cc8759090d332e13882ae8eb31e243ac4757890e057c3ab87970dc9332624387590f121bc40cc46ff8ee21bfa377c7970ddd331e0a7865f05e9331633986928def066437b87a30dd9077601781dc998714941cd848e9983025c6304cbf8b4e16942614cab8b9617ea174c1d306220ba426185a7195515a62b2856902220a5265ec78d0dd31dc43744cbb8dd61c0a65cc57f0b6932de2c085b4991b167c646471781421432382c7170e0910a62d185cb0852082a65ac59b0c460bbc3598662996716343234cb18b86092a657c05709851ce63bc8738995b06d41bf4cab80be081a654c09d046d329e0c983508e871dbc3a14ca58afe31f2651c3b907d532862cd856e993f0eec00f4c9d871612041cc4c9b83ae15742b2820b00220a5a64bc1d7192d32660c98c94992f003c00a820b0abe0a5a64ac08d0155324e26b84c299230104245813c8b9301042e44c8f831e063400f4c8d80b2082a645c7a30f051b1636280029913063419f4c798b3231e2643c58b0bd51c5e3c087368837173428643af871a10741d744138836104c28646eb8f221c5a368c6d10dd5321602d84c299070e341d74c8180be130a3bbc059040d1b3e367877698ff0744021859103e531f62cc85b498f70e3c02d84430b420f0a63cc6b50bf531de2b7801f040215bc00f866118eb056417c4c73802a08bc14a4c718b3e16d238dc0ff04ed1b2e365871a98df0e340218591075531b635a86c098d70e34021859107591c3e3c8870e98d3149420f4429801e08da211c42909ea108a633c4db07d51b6e3b786da8e831e043a04c658c420a52631c1d1008616440f847738f021c12364c6c90ee61542630c5cb046d317e3d186f698bb16642f040e78b3216ca072c0e5001e039a62dc6210576192a62cc2b705ba0c4a62bc227044216142d94c5581461432629c6210b021912628c09d0b8a08e23a3c5a30b86180a2dcc77f0e8d16de2dc85530b6d30ce29b8c3287bb0f741ea84c2989f172c2fe4a499492292c2614c4d8c2e18545f34c4b86863126346868b0add311e61381b70312007a1f6c3b90776082a1f3c3ed09560f9a2e4c38d091616341d745c78b92171c2864c4589b605e2621c7970ead31060c480a4987f14742428c3d832e30ee3ac87890de130e628b853e986f0fec2264c35861a04c40bc44618a6e0edc1f98461088d30ce1db844a98631a0c34e4c2f87e6107a300c5cb047117fe300855d0bfd30b637b87a30dc530ae32f8380985314d40c28677034e0cf635186ff0ee21eaa19dc33d0a160cea613c151030e06da2f0c5810b65176e2ed85e10add30962ee85e30add182e13882d48c0f135433445118c16181c60244c78a5e131c28885409847051c0d24c21812a02642864c1f82160a4a60ec1c903b9) (ReplayFast.packedGroup 6 0x38d6329865513bd38ce27284e3067938c6118856e8e471d743914ccb868e332a179c2f31a5538be0bf85230692066a716c4cf0a5d1cc61b5827f1a5104fe3798730827304fc00481389c57167c1054e298ca6338e1b48ce29c4f31cc66686f89847308c37f87ab06ce195c63a40bf807602fa712c09d003d1a361b8868c9ac709fc3448e0d0cbe0cec6b186b6990f17146434e239b9210ca710c7630c0d387e1c8850c9c3b018c1f341a3819e068a70dc5990b0215ba66cc4af095a0dac66c4e19830a0d740d34e178e561ca437f8cd78f4e335a70ac18b1aa516c62d785b10add384e2c38e118b8615ba707c8e9098e23aa706c27f1c171a2419f4e09830a0d746bb473d8e7a1c2a703c5f90bee15ba702c5890755308e0be8c229c0705f40d24e018786130a6ffc6750e8937f63248dfb8c6a048c1a58b968d8f1b1c3c6442f885e068a6fcc5810bc237de2af86468e670cac399879e9beb1c043c7461f8c3e191a4d4c6890d6d23964d488e49be7117c2a24df188ba37be289853e9b3b1bbc6668d9c9bdb00f41d44deb81ae007a6f4c059041537466e8869c9bcf0a2c3134de5895612fc0bc464f8766193a6f1c5911905314e1638c5305a110be250842e9bc3079c00f439d88ce0f9407e839d0166007a6efc359030a36526eec3b708d134460a28d109bb7141c34e4d459a8a121a6ecc14502c1375e01e83aa9bab10b43d486a09ba7146c08f8635090d374628384269b9f07f433085a89b9b013c0424dc38ca6370a6e5c011026937263a886fc9b8f18a46aa4dc582be128c3344dc38bde1a826e0cd4f0c6635122edc5db07ea107a6dfc65b0506189a03cc0791b7b0e841f24cd799ae308a6ddc633023e34ca346c18b04fe34fc19f833b0d1a32a26dcc6530d4136de0c581b69b6b005409a4db38abe19126cdc1531b3536c604e8c609b5f058c65e86069b5b19dc6694dab8bea1a9a6d4c5c708820ffa6d3c3b7088d36961fb842082c705140b14da3895e06da3bac1590ee936863148d32987b148c08e8c3d1a49367e0a1817d034505460a8801e9b3b354434947718be61dc26cdc2810225346e2c683aa8c9f17cc21946498c9e155c3244757899618bc28d84870eae310c2518d1a9b3305440894d978b46082a6c2c49518de0b42674c3250e891546366855099c735dc37f87ab18eb17c43534c738a4619d41a48692988f07ec63a4c3f9a760f9224fc49f0cc930e6021859103e9127e24f83ce986b13542a24c298be610b23d1c3f108591e5e13f82f08f2301041d5478987e6111a3c3c5f106ca1a9a3c0c033006e123a3bfc1590ef30154261477582a6007a3b8c53119d11bde29a86f68edf1474671476d8a76311a3b5c471187d14be2978c388ed30d846144767855636120eec57d03b9022e29d808a885307542144017802e31ca38dc1cf0e351cfe26c8c34834f14d40d345458a5e151213dc1cf04f509e60e7827884fb073c13e4277839e09da116c1cd04590e5e1c5839687330e2c1cc41df8392077a217c531085d121e2388486890711c424145438a5e150a351c5330d4506ae29a81aa834714d40d141a98a6a06a2352c5330d491a8629986a08d5314cc35444358a6210d2219c531086510b6298842c886314c421841db8392076a399c73f0e651d963b887648d8f1dc436346f38ee21bca001c78100051d2e3bf874a894b1e2425247638f121e1a390c7890e411b763cb86dc8e931e5c3a4471f8f2e1c7a3a2c7a30ec504163d181048e5b1e8c396473d8e7a1d12369c76f0da51b863bc86e08d8b1e4436245518eea1542277c76b09dd1d963b684ee8ec71d9c27746dd8ed213ba252c76309491b1e3b284a4820b1b7408240038d8e000a6a3c65303f319dc0c28d468397165c0e581f88a7b14bc29e4d95828e069629a81a48a7f14bc29f4ced89ae149467646a78a661a9a303c6550c0d1236293848c991b074c6464ca983aa32a23bbc1d30eed33060ea8cc098a307546284c5b8b1e316a632c1d718c90fb60e983ec9b27168c6274c378a6e30da300c1d50c0107d60e881f483e707440f943a7871a0e9a1d6c38d0759189e23c8626822711ec08941f183a207c20f7c1d103dd08260e982088417074c105423383aa08ca103c1d3040d08160e982048407074c101449588ea1252247c475091d124e23a849287ff0e441ff43a9871a0ea21d5c38d0755111e29b844687870e3c1e1423983aa08e211ac1d5046908de0ea8236889314dc22444458a6e1112225c5370895113629b844c8d6f14e435b429583ae0a5214bc1d7052d0a4e0eb82928523075c1484c1f83ae307a69fc3771a7d33de32c8cf6984f14ec61341b78a7606da6c8c3b90985363e1db8d8d88ca0faa6c5c3f30849362623383e49b0f051416c448d88ea18f42464d85855a2e826c1c37702ae0bd23acc6350eb13606291817f06920662664c63519911d66238852306961d62690c75d0f391d6634981230eb133562978cd48cd734843354d2589aa148c6924d7f87ce0f942c0859d0b693326291834b199135f60be8d0c9af719543344d798f0a19924d5c4d7135535de29a814303491a06340867f0add35d627c850b0d391bd639f86f48f4319b43c187a30a661e8435147198f021c626b9c67706be334e2998cd299bb145c33b817f06c2337424d8499067933f62978cfc99d3)) (q (ReplayFast.packedGroup 6 0x11a22efc5390d81101612282430a6e14ec2028602897303941c085370a76177c12282430c06024c25c80e9145a01641278a288c0714dc29c86030e8e1afc538824f14d91afe1298ec28c072bd41298a8c897314dc29d84b88bbf03942ef823f14be289429b85390a761d1c51d82591466027429645df81ca0e0429b824d1d7a28c45aa86130c2a2d345a283e101ee11aa296c04f01d1039629685df047e14dc29d82610d7e039407786028d7f182454446038c1e18245a045df8a5a14dc29d825504b609845628a7100b2024c074452d8702090c12d826114763adc51944b981d60392204c38108122ac475e8255158112a62ef856e88130e0451c84091d6e29a420182611581100e29b85390805102629b853b08121014534440984b22ab2201c5cb15b90e060f084030476102418c83810a7214dc4cc853b129a033c519809d1d6e180451d825b14bd0e060f084030476102418c84b7097214e425d853b095214b41b08a49070e0e02296c5370a7214ec4a385f509e317fc52f4491813a1802204c4030476078429b84b70a7214ec2548409133e265c4a48985046217d40678a5f1466180c072859901e203cc52b8a2507d6294c1e689908813100c11d823d03c2102427e84ff10860cfc25d853b09e212a4424836b0d7e1a7416082c50a5a124235fc5390d7d212629c853b070e0e0a421ca5b148e13f429c853b09e20aec199827f14c61a7452586911342252c1b389788813102429b89810a76250c42280f3019e28ca204c537130213ec2788a53084a1022296c53b038605cc5224403880609242968843148a100c5318a47147e07840f681eb09fe13f427884a905660afc1a18a41146e33bc1908983130e12042f38c83149d210e29c868f148a20fe1c486be8a5b0b04522449182f2070a204c45112fd101607680e48807078429b884908061244202852d0812194c3b4883f108a03e405d80ed12fe2a0c2288980907f13fc27e8ae08a5b10146f98490880b14dc29c8999109e03e405d80ed080a2652248c5370a76251c41f80f9017603b42028944881314dc421897501f202ec0768973080b11445414403909209040f081ed03d614b429c853b09e212a44cf8949109603e405d80ed132623645448a2115061014201840902fa2a04641865315e225dc1b38d950df21bbc36e81970ce60454248899c95e314ec4a48539133e13fc27e876915c22612575c6530ed12b8613f83429093094c42448d599ba235256ec5a30c05212612081e11d8221245708ec715b92b865708af109fa12ec27884a9061606fc0bc82c515f21a74348884c9093078429b853b01ea2bac05a88491d8a29c2761c2591589212629b853b107e033c4244aeb81ea3b247618aea9d9314dc2344ec795c22bc427e84f105822be434e8691131d3b1602780e09d8714dc425884908a2211a760c24115e214ec0e080f90c2a2baa75fc69111b53af629b85390bfd3aee2d187769d7300a40ed4eb78a6e14ec04e805901d1392e0918e4a99f7170c2d18cfa9d6b18841494e95806203ac74a42ed821e0bb41494eb38b8617a21efc3df0b0600dc1d64eb18212026c00f4eaf80b238ca5f1c2350472025c1264be197c6184c5f04ead8b5a2642062c23b0076031268cc4e30a26145c49786531a313aae26785449d53149c2948c829d4f163c160864a979b00240604bb585a2042c14b431d979a0c745da4ea5800e005409b4ea3800a004409b4e97899e3a5a750c5ad10213a7e2c581f09d3b204422b88149bd3172c11a4d31899234c20cfc5a31bd106560ca84e5033d166e2cd866289c30f8c10f83e4886310c4270853e9d3704546614e998d2e143274bc45d0a7d037606e80db003d3a5604980c09d27025c0604e9183a607441124e8f807e1252746c03f0086123a745c5990b663a262aa85fc9c67082c32e85a30d6d37ce0a38655099e0d9c7198d0889cf133c6f9442d89ce10b20afc4d502bd3a1e2c386469d03339c7408cee9d0b062c0e04e8399de339c0858e81808204d273fc4f709f20d0268cc6691a321a8273ec6810c3d39ee1db843b07d539e665f820a9cef11ac66184689ceb309c73a81b70eda14241df84469ceb12fc0aa84471ce70fec00f4e718a1206da661c4d7198539be01c803d091d38de26a8e369cdb16c42d94e6b80e2019c00f4e3d807638f2734c36d03160cfa733c3bf01ae111a179c65505e51cf614f82d4872f1cf41cb4d99830e3662668c185068e3342616c17d185939961ab8b889cc7061c2864e61887611a272fc031018139761f884309b8313246e04e4d82462e5a616c11b06c630b2305c60b1c9a377a72dc18d05253966312829282a305540a84e2387660d8c7114e57828a050c45c4e558caa194c48546c78d8e19b268bc5311a2d19ae264866b090d35b628e81451ad9394e0be8d769ca3175c33a86948c17051c3054e4f87fe1432726c6ff0e55388e0678e230355392e31a8b988c170d643054e498a2a0bca3b2c7650f3930b60a38c2d1b29391e34386b69c8b1dcc36b4ccb8486314412647238e46332a179c63105e5390e318862f138d07d62c781f48e0b133c3824e41828630b46bb4e3f89c63422382c4c909aa22a22cec59d0b36130a1a9c70506a5387670e81609c7b162c12081f490bb194c32a885c9c7705143054e39828a057a71bc5ad1ae1) (q (ReplayFast.packedGroup 6 0x10dc2614cb3891e32cc6774f019a5e066a77fcdf71b4e17f228cc2530659127e22d8519072a16b424f4efd861a3b0a77dc14d07753ba6774850c9ddf3bbc72189ca9b2319846c840c38476030a77cc78102f13bde32f837913513bd62c483a6893f134c24f4ef3829e0c1c0bc4a89876e11945444ef1829e02041838c449ddf0a64721863314353bb631f86390add3bae08a82d08823091412185d308213b8e6378ee30755127e241875b188616e43c2849e9dd31a245a083411dcf173c1ff4ee584fe260264fc38f193d3b8e2c482448dbb317c704449d893a1b72770c07f1dbf15fc2d94e4585fe07847224edd87e219ba76dc63d19dd30ce2328c329db3114c0678a089daf08ac1214ed588a6033c0d58dc91411363626b8d8c8e8b0fc43a68745093a1e8a769c03b19ad37de2a98df69da32f541538ba49d9f15642b586469ba7154c6e94c8d8b3a16ca5f3c221191a08a25efc561040d28c62b0838f0ace0e445184b6597ce2d942068bde9a8b13246a24ecd86c6277a6f1c0431bc53b2e329867706c21e82764c2bf1d8f00fc0f94e179c2e0d9c16a4ec580fe089a761c1e105a12ed65da82c89d83042c14a4eb7989a224a759c3bf09853a7e101820500ba32fa739c20700ba0bd2728c0a304710eee1dd8a449c8b019c0fd82209c4308a42d885e09c3b38741b0835913bd38764f9836713a1178611482210b3e178270ac1850cea0cc2706c22b1bff09bc1974def83c209326f5c10b067d349e2648d269bbb162c0f94dd58b8a17a26e9c55d0bd136be2e282389b5712b425782f49b530eec03783e89a67050c6994da78aaa15943234d9b8aaa15943224d8585d60a5a6b8c2f105f2054c14a4d5d9aba09125f5cbe70c1a2faa586c223161a08a26aec55517c5348e32f86010d6d33a63108b5499bf155c2b285e8950714d45414cdd99a22612228c4511bdd030e04b80c281a7034c6f54cd9845e0d0266bc58f03e5333e1b4835d13e5332671087989977161c3224c998df6335a649c6550ec61ca430382d50c5209bc1654c4d8ca607e260bc537076e291260ac393090238725f0c3611b592ef61f48ddd07cd25fe1db897e96ab163c3234b4d8b0e2d267598e470bd12d0629c868918aa0d02595cb2b19dd2cd62c38a249657135c6c24b0d80a6082a57cc1d1058d2bd62898cd483f3050c0fc4a098be639724dfc9bf0c6218bc4dd49bf937e18cc5044af1969218345a84ae585fe07841104ae1871e11dc2614add8a2614f2567c53908ea149c33e8c20958b02c405b801e95830a14558c14902252ab60eb81d305ed2a361dd806095130fac1f28583190529de53b8a75098519be23885190db9199e33384990cdd2a0e0c28dfe95030b441638621052d29f62328da694e3194c33b85ef1ba929b632f8659052510260e9840894d331345f0451f8a3e3942531c185199d297e0a28d5c94b713546d74a3f89ea28fa4c8c3091321295e2c08c7c8f0f195c3c3407989ae01e2529c3791c1911ce26a8d7082c713540b1410588e60412062c0970189293e04e823294970bf466c4a4986ee38520eec4cb1ba507260e481dc8c4b188c2b2855f0bfa189435b448d89ae1232523c28719ed1d6626487588897112c22483bf1ce5262613f81e903ce2622522c475192529062868a3f813e36a239fc65f1a450f5e0a780810e7d015602a83d70785251e4a382d08eb33324276875894730e341c785610ab2135c51c4a3b8ac215642da4a3987c60f9403f85b4946f0e342b5855909b2123c67381310c8d28ce60a8609182d28c62fd844c945b144c74b46a386c21a8c514c4a303490cd619a850c944b2f8c1224a218a7211dc1c789978cbe265a4d0cb7304a62ef24ccc17f0edd265e0a784c2932b0d140bf81989327055c17c499183c208a24c4c2f103f607f46478c49067d26060f082c892ff034c1fd844690a7001409a476f89961dba428c1bf10a9115629b885510a61154428497b8e021eb46d5497589c635924b9c4d50caa05146b887830e4a0b5a4a6c2d10b0e251e16386210c890ebe01e8589075d251607288e4928732ec13e494180a6020a46ac03b1d3d213e30d827c9093167c1718204908706146bb47478816239a385c0650d9f1b4c38446bf804e3262278c4f103bd17662d182048a5b1b6c39d4405824e366a201c4ff09fa337a1c0c053040d039607283870bbd03962ef80e5014e0e040f0830904863af435f809d0a590e062ef838109fa13fc19f827f08060e2458644038a76100c29c853b129a0d8c4bd440386d20d944a0438187021c2c29b85390a76101453e86cf128e25342fa8b3508061762367c0cf0d9d101604e8601080a2cd2385c5390e160da41ae89888e1714e429d894d06be250a1c0c0e5014e0924385838115c91c2e29b853904a2095c12f8ac50e8e2bd2367c5370a7214ec4cb8947130223544cc452d8a6e14ec75b852d04411afe35f840584be101235fca8d04ba2cd2301c30d03850c8e1918ce88bb3096456744f19c8a02aa25cc53b0389102610380130add080610082f6880b098412d8a7d1d6e2b3a1c0c2550a6e14e459a824f0e8e2b3a072c5370a72039427885370a7217fc07284b90532102401181db0702101411f870b0d9e1c1c39c8b550aee18545a28b5516560a6429b85390d761a3c1a7831917c616ec2ec840101f2) (ReplayFast.packedGroup 6 0x36e610c87a89ac718941494d4b844238ac1144d0183ee3b125e0c11b0a3a340233fc6390cfd29c632d828b05e923b609884928bdf17bc47649b186de358a2f7cd0b136112762f7849d1b711d963b2851e893b29c424e87a496ef05f47144b6d96da094c12e8bc096db2ddc1288b6c83eb3a340fa4c818a3a352a2e6cc810b993e860be876e9cc711ec7314f9f80f60712391c635023e1c8c0ee4f9d88ce1092720c35d1c813e6e17185d89f33105c7024e418a460d2c3544cff82fa050c67f4d1d82fa390224cc4991a393e5e2c18dd6993b1364673402d805a3272427c0ff109d3e5601b8e049f2734ac697cd2f1b01016602c80e29d1f010c7474f9182a2130a7c7c3050cbe0be26dfc6090c262d2a33fc67f1b7d3e3608e84849f17148c6a14f478a3a3d1a7c4c00f0181065e28e811d032d3d6e293850c9e970cec1a0818d1d692f2e0f08bca9ba314a42f38dd09e5b10ec2ff4ed18b0a3d2a763c58f1d8d3a7e0eb81d305e139260c5868906f60d02353c6530d4d355e2bf85e89a8b090c4724d219312355a680c6331a8911a62348ced08d5336604a80c0980f11e414a4c03813e038a4cbccf91e5915de29c899689e315dc2784bc58986171c7ad4b9b82923402288cb9b0a222ffc3028c009737300c603861118112e063178c731a42349a3b3cb810ece3b42154c2a917352e8614f8ba485472e841518bc497972644111805380a638ca5d4c01f191e33625cfc5290bce30c20bbc17702d2130a173c2e71d3d2e760bd8ce29717029c76b48679eca1eac6b9432b8cea0d240bf832a906f20dc6a18866906f219c28b8836970f31cc08a826f0c520b325c2c05f040d1cce32a8e488d4b19d43998692817b17c435240b5816a02f400f49439e561a2432f8341188e323a2a3c5470a96250c0ef4b838d6a17fa5bfc59f0eed142e1fe85d10a160292367c583075915261ec83a685d31c443b987190a910b9e17382e8855b16f411642a78b0a31c2150c2ad05420a9c154829b17150ab615686cf17520a945ce46cf853a0aac5cf42ad96fe2e0c14f8b84854f0a845c382a3172d0a8615682a705422f2a13dc61b04f5009601286cf00c9369603e84db0a4a0e6c661846707420f940948c9f0166369270bc6571c2d049607f81249f0f16043234f8587f211327c1c011002a038a084c109032132e66e98cb89c9b18d47264f818ffa1fec40d87f719a21f9a367c6cf03913dfe6ee824903dd3df601a8f7b8b0a07ca09ec47b08ea04f27bcc421084e33ec35b86ba835706140a3835903553b1e1628ec69eef027411c4085809e021400380e29dd30dec5eac18b0d1214e47744bc79c663abc0aa81b68f2b13643ca498986d626225d2cbc717aa0a6c5d24f75888a11241df80de9ee7009c0c980aa8f530b0466b45cd997e380211ac5cd04691aa608d86f689db042409a44eb8cbe1ada251c28905be007c0f18224886b06a40d384a1094613ac27684350f521aa27b8c3330c0139ce175819e97032e345ca82a9170139462e28ca89c93133c724449785e2157c32d8e728867056417a44318dfa10c43a8849708650c4e1c483129413114c5044a3f8a1228fa558c18d1561379e32d8de69937173c7284c9785d60ccc64b8c9b047134662678d18931307444c44dc589aa37127b7c14519fd188615d86210c991a8e0c28cdb18be19dc3514f538a723d4a514c5a319551a9662f8cdb0d4a1a9c2768a289edb09246ee82429ed719cc34a4f6988f611e41494d778dc6317c6bb49f788be27da7b3c3691e113d9637f8d7799aa13946bb497589a2050c1b386571a1225d4272833c9e1325d40a184cf0ca63c224bfc46512fd030e01d80c29abf133c6af4f6383c20b1a7b0c2ff04513d7e31e869c9c3f11dc70f4f5d82d6089a7adc5a10bf918662d686189eb301ac7794ab185122ac27abc5f908992be60eb8af880db01b46224f5587e6112269bc5e70d3913a629b8d36885f1d3462f84ed09d210ba6d0ccc319da04546d04f5387e617e4681c56f1892340a218c6fd0ea210c27a8c289022527de22c89f69e9f18cc24f4d01896a05346804f4d877a130a7a5c59d0b693d2602083e49e8f04742434d6f828635ba4e7c35d139d3d162f380bb1bdd3d0e005801b0269176e294846700fe33b41cd863707ce16bc2ed85b09e8333bc24a84d718dd27d622f845d13e93cfe01f813c9e7b07ec03048759be621d279dce4109ca3352689c6eb1a25346e2478d1b19dd38fe71f87a18ca61e82789c5290176179c7894ac1824e2b021d0c4db025e0e8279cc14f0cbe0de479b89a90a721a0c23a852709b228842618c8f0b420f0c21e850c9e6f075c0e982fa9e6b0bfc0cf4f3382fa046c7204f318c6e379a797c1fb15193cb670386b69e57075c0ea833a9a73190469c4f299cce323a793c369034d0676053819c9e4b16242c38ce69e4718c46bd4f21807204da78fcce51abd1b1e26a86550d8d0b0e66182c319d93c7669786948f13118c3c449e788be11644f34caf80b632ba6b2c63b1b7d145628a8d649e37145466a4f19809e007a78bc5ad10f52b060c68ac09e2b10646f64f1387e6118c2124f118aea077a787c22f0685152613e854903bd3c3617f82069e1739bc06043a187421e047378e8d00893c26783833c9a4f146c6934f0789ca34223abc11f0ead3c162fe89a89e07)))) (q (q (ReplayFast.packedGroup 6 0x2b6c1c48cba8113012c0178aaf08ea072c38686d300ca0f141e58c6b15cd020e1e28c6a80b300bc557829d053e2a547638af6806300d423a847b057e05c409d402f95b601640b9802f14de388c0ec8243006203d412c8ac304262502017c08915da01647118adb03b212c4253804f01d6087c0b982430062020c6e683c509c218340178e6115e5087e0448aed00b22b6c10f8ac30c1a084c74e40eb81d6090a10fc08915da016401b8e2303b211d412c8a6f043e379c1d6421f8ab6162464382468113105c02c8adb043e1b3c57483e102e60222367c05915b6087c71181d9048a32943078af2882f105c0ec82431c45105e07a805995b60164579825b1586097c57188491c3d016602c8ae9082e185c57644179456016457480231c5a1c2436984750b32105c70881d300162b0c0258065078a0f243678ae6882f0164574861515dd01665158059078a105c5768cfb14de096473b8ac299f7016467d83c5087603cc2354cfb9456016420b8aed1c7e2bca02cca2b004638b438486d31c462b6c0ec8e0b14de0164123806500962b0c67d8aed0afe085463840599456008c71687090da6382c53780ef00b200bc7308aed15b62bcc12d8e3880b3008c71687090da6382c537860d15e60164561804b00c933ee71181d9048e33ec6e144179c46076470b8417048d00be2008419005e2b9a74ecebb15e539de56d82150b6d38fe56d825b158608542cf82610eee29ba71ccac3042a2dfa20bc475078a0f2c57384171de938b660e81db0af615d414c8af718562bb2713c5991c21385e23a8e16935b120420689ac985711e423a8c2a84170bfc1054e2395b60e244724e1f8c1a2bb265dc2591975384623c84770afe3842043c5c30bf9020e01884b1094e021c04180f707c5385e1e283cb079a2b9c78a8ae89c1701240324de787b6374630b8ae89b8718345794db980662eca65dccad14dd32c634c8cba99431a442f74c938d6a1af2643c03108ee11ec0498f18974b07b41644ba188162ce206fc0130032037a154c537096210fc28642a385520a8c5d242a997420aa263bc5fb195632c2615c5810c950cde615837e866b0cdc19a4c698cb632825d9c10b026d09a61328269176530560c58e0a86a70d4c0ef4059812603bc21d805890cf0d7443344f1805213c20e4c4cf1c7d00be01781c896fb135471c4b6b829e3e3a265c4cb1f19213e11e8c86854b0a944274b4189963d1a424c21510912c9630e8f868bd71a2c2f5406f82b201ba518ca31086128fe2808a3e947700d46dc48d584822352051c0a31dcd204e2fb8f529023051464947cf899630523e6ce9f18ed1d1629887448f6b134479d47a9828e385a354c18f168117ae32d8f3080df01bc79745599c4e377a10bc2170701138e3458de6872f086c3d441c98afa0e5c0e441ef807e0afc0f744998d6a3cb2234c34504e20d640c281470d5234742718498886310c423486c28a7f06840e1449d84fe260411b4469964a342c24e853f164a10c423485591a1617ac40d45598ab2342c3de45599a5a15623cdc1e118a515663cd881888d314fc0d081c108d22dac3da836f0ace10c41c680190ac2156400987cd0b6628ec26b8a3900fe0e2423380f90bd237bc4d882371a9639fc40947cd871a0e3c3e684d7147203ec1f447cd88d21ed41b78b25086211a43e7865f1a1614fc592817d0f9a1ef44088e9d0ff6050c2f98e2296d711a43da836f08621f0c25687ce964b10c43dfc7db1a3e1f5a3dac6bb08633e9440686b90a7e10c440f87d70ca605f43d981bf19c61ef2218c6b90a7e1f3459287bf037e10c43da47bf88621efa592c6b91a163d9c3ef443188b210c229fcfa50a7e20340de87b288d33e9423487fc9027339c162848e8fe33b3c09a84948f9f159c2b08f050d751f0e1c6800d003a04d476784928f3733f43e7477d8a4e387a29fc7c30f9a14fc3f34771819e2df22fac17d034d10d603e8c448863033c2fa8369086210d23b2c0cf1e4d068e0a1817d034511a63e68f7d08d114fe267851708b214fa2f5c62f103111a62348b6b093b06fc3d944698fae05fc5b587cd071a1ef426a849d08d21ae440f86770ca6370c3d287a70dde310c2f58fa910323d1c31487f11ba2029c0cb45eb8ec61354750866c88d31f345b5849d0f7a1f5c1c68391103619d41a48e2d103214942f584690f3a1bcc7178d81014e045473b842088d31f5c1a485230cea1a4c634862908d117ae40d838d0722159c2ac8765083e108405d85ea8ecb148c22784671d42204407c83b3071a0e4421385d30d2a1e4c3cd874d0efa1dc224ec7d702fe159c2ac881307e2114c290849d103e1ae440d85e90692175c5928764893b14c433b849c9f53135c293838d001a00747d4848e9a5f34bc6394fad89b615da7d4cfa919cd3eae22c85448d8f05143634fa98c8204d23b2c6750a620fc43b24c698a4619d41c6839118e61a5431785d318d220627d3c477071e13642bb4fa58f9a3df622c8eaa9c5b04745c04b6b8f9a203422c8b6a9af31a4c6668d7896d738b43e54b6996d62da41338b7c85532e9415482a29c3f1a0c476c53b0316387a40ac4d911d91f3640a8d0b0f99087610e8f7c9f43140c27e84c29e3f18bc7d04cff89aa33fa0cacf1f03293e8e2938ce69c57161c2b745718cbe1b02016c571079600b2310c58f0c41) (ReplayFast.packedGroup 6 0x7b412482b30b8615bc12885a316162b2424c826514e900a6001802900b200c4017847501562c245598193057623a401d8de318d6119c41540ab8566094455b849903cd016654882b3153100a60188003005e023c14c802900b22a6415b8aa90af6077c38486db01fe02aa02cc05903b208ac05383891a89049678881df0af62d3a02cc029011e0a64584825103262c2c24c8a75192a13c436b8b150ee63c4402c40ff84a2000c017824f04a603fc0c98125153103fe58e8acb1ce629e2056c029004e2a42018c003005e00c40568aa103ae389c30b8aa2815b2a8430a8aa4806302b4018819316421854593403189e6029c28080ad084a08ac12488e700622c842058b268063029c279822b015a0924280842511ce000c14c847501fe07c415982bb1bc6080c59e8b4700622cda101c407174107c6013808f03e2102c7b98abd0dae1dcc0ed41f1967e13c455c40ff8532029c279822b015a0924280842511ce000c28180ff03e20adc34e85ef04062cfc3488b468407009c047840b1ee62af436b87731e2107c658a840b162103fe23a88e905660aec6f1803a815b000c0eb802f011e0a6471380ad167a03fc1598b1081ff2c840138ab91e2203fc38440ad8006075c0178e27015a064c30b8b22815b023c01380ab0dae1dcc30b805983ae389c14c805903b62aea02cc2b31625000e01780030456029c23c8477152e2bf40c980ad160207c42e18203048607b40e8805884071f147138617160507c658080a70a0213cc5828249084a1d1a056c003005e094457f8253093229ca02cc56f0b46093c563403b96321204587402f805e0954056402f805e000c01d825103e20c6402c41f18326023c14c834d0e7603fe36d8f7280b311e423d8255160e3614599400380060c842828503045609bc1a180ff1532000c19085050a0608ac137834301fe0162092ca9304aa094c55380a514c903fe11580a70326238c12181e1119d0236296834c80b309545538059049e2a4a02cc0a500b1000e54d825500060232056c24f15a9000e0018329163a03fc092802905322ca475c82530e122c2436986db011e073423a82e31f3602941098d97144e001402386cd00ca02b41c583c508020ea453f41ef88f211dc70941e784a6299a0e7c20f070104ee0da81c2824b023409281d308f211dc12a825302762c5c53a85a31d7607a4108856f1626170c0b9c613162904ee1068b291d7629e2092c08d00060ca45598ab705c609541298abf033e299a001c003011b093c5654003811e0a64001812515322acc01380ff01190496001808f05322a6c01380ff011a094c53380a504aa2afa052c5a31e6a1dda046c54705d208b2001ca9b03b209bc047822b039a029c01380ff00061c74365871304aa08b42a682510d9a011c052808d05c62c72046c255011a2c5a052c0a50406083458b400381fe009c04781cd053209f438d854f0a9608b43888003024a0834584412585a6011c10140a583a61414280847708f6168c0cf8209014a3782046c1cd0e3a1b2c38982ad045a16ec2a6824f0d9a011c0468aca81d71ad41c1408d88f211dc0e985a3040e15bc0f482cd0b0e2af2044c5a30add01661298a64806316140188059014e092405384f307261404213847503e200fc54c89ad162901660108211049e2b22018c1d11c4e00c4010403b84aa2a9a018c255162d00be12a8b28804300ec010802f155e00c40f088e480630164347803b005e2abc018802115be11e423a88d515de1a444728af703da191202ccadb00760164010802f155e140c16084f30d3a17bc0f0898e80b300ec018802f155e09044724031806200ee1c48ada806300840178aaf006207ac0f388c8806311d423d8031026e2b6c56f8a3d152a064c010802f155e11d41608af700762b9c635805907be0f6c6e88aec80b311d40178aaf15be2a542828a3d032600841598ad90a060d0c1608af700762b9c6f1840118d6186c07f81cf004e0a6405786d70daa1c6413e827b06360b4c5718cad147a28ac5378049011a1b143d7846701f900ee240891e80632b7c51e8021053200bc55785050a06056c0188a95004e064c56d82b305820c0456c834315ee03fc092861b0dbe1b8437586d904fa325418d8a6f195a2b8a018c021005e2abc15f8ada804311ec23c85030a0a00841a1829306820b7456d402195be11e423d829515b20084571831b011200c456d8a2b005e2abc01d81cb15da016470b838913c1022623d802f155e11d479f8a3d15be11e423d829515b20084571831b152a064c14e88f2804311e423d829515b22b7c0178aaf01d60b4c09d8a3d15b60b8c5618021007e2a540c9829d11be078c4654021947a00bc5578f7f039608645768a2b0042022209dc02f155e12cc25a803b02760bdc0b982111ef504ee0178aaf1c7a2bbc01d81cb027503ae0758a3d005e2abc01d8adb02e6072e10d8f7a82e700bc5578e3d15de04ee3098aec80b311d425884a707d20fac20c8de280632b7c0178aaf1c7a016456d8aef15be00bc557850308ea13cc10c8a3b006231fc57b869d152a2b9c3488481139101660178aaf00b2086456d40eb814e11e423d829515b22b7c0178aaf01d62b0c09d8adb041a05cc01f8f6d03dd05ce0178aaf15b6083456f8a950326232a0b8c47508f63cfa09dc02f155e01641068ada81d7)) (q (ReplayFast.packedGroup 6 0xcaa02cc67d0d8500ee26c8cb2805f2fcc12a8261005d00c618382e6805f2dc47bb8bba805b11ec6034027860205e2001c02f004e000c01081d508f211dc25884b30062171401d802d00b2325c04185a91c560b4202cc47908ea32c4167402d80620a6401780ad005a076c38486db0e0e1ce40018021014a016454e8065163902960188299005e02b401681db0e0e1ce401380030042097412f8aa716522a2c032c19300c900ee0188299005e02b401681db0e0e1ce4013800300420294347869905a20b3c04180ab063200ec1a7825f165102ae01384b30a06000c010802f0062029434c82d1059e020c35b847908f60a5c17e86c0810711e423d8082814b15fc281847908f612cc02782d1059e20fc35b808386660b7414b404f88f211d4322403b963a329c54e4031853200bc056802d03b61c2436d8027007600c43048615154e2ca45a18193009e02ba018c0a7049a02b423a8b27154a2d440c9860f167e020c0188401015d020e23a88e908f22ce4046857d0b02191434783528077009c01d8af080cb0d3418c8c50809f11d4200840d167600c62c18548805b00bc0138abf005a183455d402d805e00b40138082805b00bc0138abf00060084016859f04b62aaa017c02f0062009c0018021119208f40328af0805f00c4013802f009e2d2c3098b50809f00bc01880270c122bc2017c1e103d200c40138003004211e423a84b1096600bc2d48dcf1ca2083402786990c89013e28280270006008428184b3096a0b2c64b86b7036e2c2454c8b0b0326013a046caa516ae120459c4065806200ee0138dbe8063029c01d8047004e022404680310326019459c8475014a235c2408b5705822c52052c21b16290236013803b0112029c279803b0a02011c2138027011a064c55386091549023646981e111cd02265938609165100ee0018021109e00bc2cf80270d3200ec565825b165100ee0018021005e167c11e85c503aa11e423b84751192086c2d88c6b00762a4c65480fe807711d40c9803b11d1020e55f8609157901962068609167500b60ea847908ee00b2027c8e111de0d9c45a40478a0211d42798de318d60f64212402f83aa11e423b85c50b1615ba016c5c51ac1009e0018021004e00b454c802f14ca0e240ea80a70a0a12d412c8a930b46011c032822f049a07bc63b82cf14a63dc42ec81b70c0500be0168a99071200b454c80a51526095c013802d000600846d880a70922093454e8333059e1ad434c86bc805b009c0568003004207540538299005a36c4126802f009e2c2455a81db0e061bac56583890532020c12b8b1c8107124418c8333036a2bf438d82d301d5013e001802103aa009c0168db10922029c126802f063202b40c9804f04ae009c00180211b62029c248824d06320a64041868f06a21cdc3b98eb9156e0ccc34c82ce8107020c2a98027000600842488319053211e423a834d0e6e1dcc75c8ab7066619141674083800600840ea8db1004e029c1268e27013a07bc62782cf08763dc459786171661013e14c8aab03b6013c383402f8b4602940f782d0805b00b40c9802f004e02b400180210532020c64a86d70db21dcc39c8eb915662aac03283190699020e14c8a7514ce29ac0ed80650e0e0c64027c739069900be01380030042172c0ea80a70a0613cc12c804f1c4e00bc126869d150e3284547404f84b229d41c48027015a013c14c81db0e121b6c12c8a850aea020c3478c9304ae0162041c29906a500b60ef802c809f0964533402d809e009c05680030042029c01640658b461804007820b040d00b62e581d5053211e423b8b09156a2b2c12685a31c4e15bc0f78b23024a16241678b2d0e122c7c16f8743005a08141098a2e809f000c01081df16122b2c023c5a318c210a40078f0c804f000c010808905660b04046820301562bf45968a9b1596077c01381d50b9607c4591847708ea11ec04e8db1092207ac18c801f054a011c027871d145e1d0c369802d00ca020c58f40ab8112000c01081d50b9607c40558173154603fc6d8823d03cd05ce16082b303aa172c23b847508f612c4253819302e6082410f88e9046e0964240800f14fe378c6358c6304320e74415421f8a0613cc11e81e10d3a236c12c8691150d082612c8a8e82e707542e581f10532140c2798db1092208f40f083190d3a05cc5ab8613169d05ce0c981731d7e2c120b9c193054a1bac39a834c8157022404682030006008416082b305322b5c5498ac7032602ac6d88491047a0c6456982a50d22344a055c19301560c640b94203841a3e6a0b9c02715ae2b1c53582a5192a1b6c38e40ab8326140c27981731bd22b5c11e81e10d3a3afc569408d81120acc001802105321414281833f092205cc10180ab159a2a4c5638a6b004e064c18d808d1929080e1018a7882e7172c0ea847908ee168c2b781ed1bd10226584808916162a64001802108ea064c70781d50b9611e423b81ed0ade168c12b8ac88113000c01081d50b9607c45898089047a05ca044c5cb03aa11e423b8db11bd229d4199825905962b242c780888407096456541f188f211dc2cc85850add079e3098aa483bf096453c40ff84b22992055c25704b229ea02ccb1d153a1afc53d4031954a103454f402f88f211dc70d402984462322001c0030062075c017822b014e11e423b80290486) (q (ReplayFast.packedGroup 6 0x7c602d84b10a1a0aa4601411f83e2047c43c43818d060d0a1bac38f072211142184285850a32221a9ce1d12aa25641ad896886a3269c1a288ea865322fc6f9892e8637135479942f39ece21fa00dc00b003604dc57c42e986d22872169c2d3199e0d7c4b442e78a623b72171c4751eb50a362b6865b003e0a3431342df823611a2169cccf12b10b3e26c8527187207d47d142cd8a4e125215bcf0910e50abe25a84b305e9065608d84d503290ab62a98db2854307bc2768e4e852f0dbc2da8c7d0cba26a213dc37316d5046608c82f084eb1e5c77b827f0233168c08c42739e3a3602102c0151799036e06d8c3683e7211c2eb884c83570cec72c8340830b14a469b416392920da44cf4121899e35ea08cc205040e197c2194117807e3b042ab81f2812305fc352406d829a01b2047c4670bce108a026c2ab1af5012e0258d1f1291012e0258d1f1309012e14b868f0342347c46c827b131a0d2429187ed0fde0d64026899b00961bdc44681310ab218a46ef80910df209bc397832a80971fbc3f6898d0caa0d242918359030a19d40a381150ab218a4315862d022e1e0c37186ed0f261a546ef86f90df61cbc394832b065a09bc13985bd012222340b18473023238bc16c808f0096165c2a8411798be1cb4421832b111a09bc048c30b0595013632a83490a460d640c28675028e14d423884c90c5e2e046398d790d4a048408b87930f3a09d462f872d15061d843ae81ab065a1704048804d0b2a120c2b98550852f347c4bb427b852e09ec4b74297852e347c4c3894b0c1625e214bcd1f12e109ee4bb899d19ba2522138c4db1b1d09560bc814b0389091e3738811046f04545be420b82722ecc164420984120d5c1b189568413273c4a941e7948206da0efc5271db505ce2918d9c82a70dec60a40ad8aea3072055c5290849029629284e88107323c3ba8f508077148c26a8cff05e62552017c03b00b205cc04181df06921a1433e84f7005e075c0e88f43014a197c1b98f37015612bc6598649054208da052c03b005e05cc05287b719fa1fd2052c03b005e3d0c0b9808303be02940eb87bb02361fe413883570d5e2e22052ccfd0e661ee2017c0a50076054c09c802f00b2077c0b98083015a079c720820b19a222520f3ce4106e619f4454835d0c92392a056c03b00b202b444581dd837a2092056c173005e046c02c80ad02a6020c0ef834902fe148c12a8965015609bc69e86f10e420a5a056c03b02a604e4017805902e6020c0ef80ad03ba2594391895483bb046c344868505220d240bf867106ea0774138825513b507765c4835713b6077412887550e5a0cba056c6890d0a0a44445889711520dd413880ac82a700ec10481e7014a222c05281e7005e00ec02c81730106077c1a4817f0a461a1433e86890ce213dc156865f06e609ec1ae86311a561e4c352872d04de0cb4412888f045622341818c471ae20bd40fe84af02a633e45628f2503ca091a156c0a503ce00bc01d808303be0a96668889683cf020c0b981df03ce00ba14bc631055d08260b9802f0412020c0ef81e78a46079c69e420980b20dd4017803b02e6020c0ef83490d0a1a2410482911a3e0a5a104c6850cfa1a2427b80ab037a3b0465984c50a822092017c20910b201640de802e841300bc0b98cfd007601640de8822805f1abc0b9808303be0d2434386890d5a08241ae802e853f0d240bf85231e0231ca14bc89704e20d5c5e4427b803a00341c687f084ab18d43b742378f6e1f8478f87f2843f00146e5421381761092105c123170100ee02c808302e6077c10981bf09ee0d24342867d041600ec3248e4d106d084e68f81bf10b1082e29181151f25082668f8950840707f417c41f18246046c44e41ef800e36d20f4c14f0b9a0bea0f3c6f50f3e34aa0bbc3b902ed077e041868903be347c4f141df82e61a240ef8d0b1371077e04181730a461a1433e86890ce213dc1a58d1f03be06ec4ac863102fa1a4c3ce86f30eba353c4f78d590075077e68f834b0a461a2433886310d261e743cc86e90ec6226408d8dc483b7347c41c4173814a23dc052817303b606f441c41db82e6029404186850cfa1a24461891319a20d1c48381db0c8e16042c3835d06e61ab45f788d906062f643028bda83b705cc05288c301061a244898cd1120e0dcc1a3863106ba2fd20b9c0a51241047e08f891e8157055c1b9865f07120bd2052cd1f0107029433e8083124602ac18188da815719f405280ab11061354041865f0d5e1a14344850709ee24f4263893909ce249c0b98df1125905ce661839b19da3b0432385810b0e0bd469d84af02a632cc09a8e6f0f02109c1f4892d124e16b45b2413f823e18cc5ca40838cfa020c0528689122a242430588c5124606f441d41258c162312055c0a50cfa248c0df883a814b029405581bb0cfa342c50540ab814a19f46858083024a02ac505403180620bea055c17d0d0a19f4344867109ee1aac35780ab13e2053c182834505ea3b0401d8d311435049633e896681d7160c2c08ce6815f133422f852e814b029467e80ae814b029404180af023619f434489f101d6259a07fc11b01d713541ae8d1c814b02bc33e8cfd141602bc67e80a4815f19f468588ae815b048c73240ab93e2259c4ee834514c5029633e81bd10d1020e33e88f91a16272a032cd81027e) (ReplayFast.packedGroup 6 0xcf40df843310bd0e16458889906c20c0a12fc6c101c6097c19e836906070e24181433d837e21aa181c38717a1097e36080e31162308c44b836b11620da41c48bd083bb11d434940e38d82038c4a881bd10b1038e0ee86c101c60cf412f83031291097e4b487030172135412f89590cee0e1422082d317a111064b483550f4216ac2d6860d1292258c5e984d700fe363c2ff425f867a0dac4a4825f17a10e160ad81c0867b25a44aa811b0e0602e419e8385108213544b48657028a14cc1b287870be22c6c3d38bf30ec61b9c25285ff1c6e19b46ec83b112c616ac0318d8c867b046c0ad8b8d1082087c26a89550cae1e1c2f889490f4e2f4c3b18d971c6e19b44b185ab1d89038e0ee86bb0d820e240ad80e30272046c5c640e38b16046c1c4837117a206f443580e306be217a12fc25f0679038e29384750d06062c69f83890a7614341b881bd02b62f445c680e30882097c5e9458b8e121c1c1c483870b162f42383c3890e0d1c260de886a811f0e6c04745819892160219ecbd117a6094412b8bb7067a2eaa2c5c35f06ca2742002c00503c6162a383c36d037a216c1b28bd08e07194c5e04107820e3a0232dc65b0516360a0b9c631023605cc3c286e51b8907760ee86c1037606fc42041dd9116077444f42038cc2080a37bc775182d079e29d81e68de3131c17946cf83c21b3a369c1e5049916f626c85bc8c7318e436946198c3217f2370c1f70445049e09382811b311b7e67689c08dbb06240db46db9c0a093236cc16d1eb91b5e2918d2a8dab33c463746d3850e2602367c20b1d851b3634086348b0338c41a042ff85fe3482225c3750895023e05d808e822f0ae408b40ad804602b2027c581009d1b2e15d8ce88997147426546c78172247a35fc4fb147d128e74884a286130c245e546bd83a63882357c37912851aae25d8b9a8d4b327c1f5469398423c2a345c68b1ac9038e0f7861110a6038a013c14f004d1a1e0948ab08ce314dc3308f4c8c9f15bc31e83a31939191e68a8cf4806300c417a463f8c7a30c231acc251a7118b606c8c328123148c048462b8676396c1a04619991e171a308cf83184d18162b485c68c07111c218439f873e124a2bac2ff1dc910262ba82c8855f09fc67082f11b560abc1188cbf08110806118822f0ade007c33082008bb318fc5d245bd9f3e3bca2ddc12d03d60b1a2dac505036d165e01f824c8b2b15cc17b458b80e2352a2bec12d03d60b422bdc52919d515d66e382c68ae7130c65f8b8483a7074c0e882208adb05643ba8c8f1e1d13c637c86ef0e5e13c2254c5e50951156e07c824c856b055c1be865f0a9a0ad417d440188ae10022acc6291681153e06c8e7119e5153632f837d1325152632f837d00b1151e2a38cf480b3016435b454786f613046db4541802205247004535848a3b4c124451f8abe147a278cccd09e114b65908b230c222c9a025c04b133914ae4f389e913ce115c4f6451f8aca17f2283c0d90f1113c61958b871b01138606a806085e702e41798a06885b14c432a85ad08ae34141d987830d8e1d3421641a39db237240d1449d8172281a24cc3f90ba102e605c883688ef196c17a441789b601f4544440b8102352a1cece9304890ba622d8618817306fc05c419b800a3e2205cc19b017224da0cdc2e9033622a2174c41719fa0ba219ec1fd19550ba64b2817d05d21ae419e419b83360e74290819b1d2e0e72174c41708160ba2197c5070a120cfa174c96505d2276c1c48a1b115205f43828f6f09c2271a174c8a912ca066c295832f028605f450d8819102e33fc4e382e905fa0dac13f82af19c2197c77b89b10e7e1aa42e581190eea12744c48b4d058e00e4126432f893211dc4f78a1b0d720cba23bc4770933066c1ce87051be111de4f7883708ee066c1ce88a9126e0d2428f86dd0f2510a60be8ce2833710a40cd433d9c522872174ca1d0ca619cc174833c8337105c0cd82f3143a24dc4b2817d1c5222a20cdc41705e6066c4f786b9143622a449b8819102e25940e08cff138e0e244d7849913b613861b184cd88d235f224cc0bb0d120dbc35c865f1dee1e5c13f873114a604641ef89891c8a0b1c2848c8f00823de20cec2cb049204540ce4477837a259221dc4570c31066e0cd827385e626ba0cdc42907120bcc21d86b9126e286c1a48477082e070405d899b0a460d2433a81e11bde066c2e9811504e511de49b88a90272192477789c702362e5a234c2470df510ee179832f906e06f44548a1d189a25920cdc2d1058e09bc291834902fe18a43108c730f261e7439686f3065e2e2c0cd4433870e0d845e842f385e6342c48f843b0d7210ca21dc837123e06f449d843b1182219c43f42f385e6342c21dc91f085306fc41b4401819e193a179c4011a16244443f84d10172070c69f81c701b23eac49840b9817224e478d887e8173105c35c893b05e62302059c0b30171100620084290867347c49c442999fa100468f88aa8817145c3828d088803100448f8cfd1a1621fa200c6b90802102c20bc1bd106d10062008cfd1275102e2058cfd120a25d4460440b90fe2254611888888031ae445640bd86d202f21efc36f1dee0bf46708a5304fe1e5c2e5822f0a12063408c8d931cd612744c483a994fa1782138c07d04e10e764958d0b14210e0e12682431e4a375219ac0a30669))))) (q (q (q (ReplayFast.packedGroup 6 0x146c0f0838901721c7c3178b0d0b560d843cd479f9052342c425479990b2162443447959186347c46247798ef215321b0c1150cd50676435884110be0d840ce477d8efa25643be836313a11de677b8ebb1a7d1d861b28ecd12d10676291819c8e670dbc344801885bf168452242a5913222bc152888a82e727c44ac8cff113104963a387610ef21ccc092403b9a1605cc01d82de8ef3347c48442df93ba0b7c4b3477781c61de43bb83451d6d1e2646788dd037a1e064378c4d11651dfe26786e91be2357c74d892e8efb0d5c1ae895482e70d2c0b989f08ef3038c1a289cc8eef038c1a289508ee7038c1a288588edf245c48988fd1be622ea3b2c34501c50d6e1b0835b117105ce44c817313711d8668f89148ebb27441a489dc868f24f4489834711ed1d1e461893d120e244c66888f686970d2c4f8834513950d2e1a5834913711d0e42f886910b22104668885a8e7b142427c84210482107a150c683030a149c64e896b18620a84339c0410ce51cee15f8f408e2f02e409c8dfc8357063c00a81aa8dab22bc1a588928d17237443788b312ea23321d2c68b01710e0e07880f501f6090c126838f189e12a422384f507050c2e0198134803300640078007002a0f5a01ec3a5061600f2345c71112de25dc37b88d88c7f116441a463b92de223446c8589133914ce2678d090a2614cc68c461f8caa3c8c1b18c8a809b013478d8908809b133c1b18f6506061ed43c6804c8bd3347c44145b79c6a222c4aa8969028a0d943c387a70ec61ca439e86068b130d2c0b9456d984622c227bccff09aa30b44ee44ad99ee189419c8812878f3a0c6448e80874b3c2c1c1430b8a4a34a473f8eb5045e0024060839d0b0e0c2a01ec4d90a4a34a401e8493025e307c66f839c807b0f1c1d2803d06150f1e060839d0b120c2a06fc0df14610bd679581e503c61b2c1e3861f0ada0bd224bc0bb047639fc7a0428b8516125a201cf2b095a197432c863f0f8613e42c0439f9cfe125217ecf2b04920934117823103c615bc3ba820285972b0409884d90f2a205416882cb09ee0e340f582fd00da0f5a14bc5b7052e154c1cf43d79e562ea21cfc297196e0e7a1bac59913510c2e121824d046217a217ec2b90daa124a157ca3101e60dd2103c63b148d004e13f82f1040e004c5ef420799c208c4117827f0d16081c16382c9026604ac32187cc840f338411784031e5607ac0f68775055d073e09884d9004e053c18584750a723e9c32f837304f61dfc1418cbf040e073c1eb82d10c860bf22d3c5550aba1c5a03cc465076e01e430142fd8a720c2c57c83730cbe15dc13d80270efe169c4cb83c2857b0bf4165415d89ae330c1cd8ced08ce04540ae82bd00c630fa205c30b03c201b420546459b36191462d8b3488c302dc0588083158909d617e8274882f118420b45fb86ba0c0a1bac5610ace17ec1ba473988ba11644018da513f51cc632a8d048893142422441d783ae0744164439d873a0932391c5b709b63b42390c85d18e91c7e2af82ad176918fe2568659196518463be8527184a18fc2b741ab845e06aa052c475014915463088d62820b04142a8450783c6352a22fc45908be228a274c5290a0e12c4274471d837a1b0236dc0f1038d19ce63786da88ef02ec3394283850611da0cec67519a61e94377872f199a0672323ce490462054c14385b103c20b443cd864318ba191a38dc56f0e2f33e427585cb0b860912220c6291dd510761c78e7482b3056479e42cf9a0e0b3a150c41d088108060ea8200827b04f4150403b9f1600ea2a0c47b0a8102461a480908c0b00b4302428d8ad60a320f8c4b703e100e60f582d10072090a339c4a904990cb66128d5d0d990676339817f06920cac6628f6b065a09bc31485d304560672389c36d03c2352c5f381551b6d1c4626380b88c3b033c30e407789b601da386cc4d11851b7652786dd046513c61ac84f11bbd09d61bc8274825b04b46c0470b999231ca384c11502622e0405c4707822a349c05c439f89ae0e7a381cb4101711bde32a8dc0825b33945be40778602053c096807702f118762008dc91c310f4626983d08c0725fc37b43cd8be610b21e4c6551b0d02b61e6870b015905d60ba83c88797088c11085991dc10f265ff8b5d07962fda1c8c6810c4e30921c7c38f0722180a1e3c61d16a90e1602e8d4a817f025c11d80be80a301443bc433598fe19046f1414b829606da0bac17517f20f345ad4175878e0f245af416782ea059c26140a381460cd41c246e58a763e42350c151036d19b63ba82f681c303843368c848d27326c226466d80ae038232bcb2d163e120454d45c5878a0f247cb8bfa842f166410b458b84763302299c5f1125d12961ec8c6e888316246eb439593fa281c1ca89f8886724341ab88fe8837171464d83858e2e08e2158c5690a19097e64d841a826b04d42768dea83eb18cc5cb41d989b230e40fa8c9c8333118c1f98f2909d106561b4897b0ec9038e071825f032a26cc4d1811b02861354329815f0dc61b943688cdb0dde1e3c6a8866d0c1a1a820cac0e304be2ddc4e680e304be0e1408d814302fa06840b98d6f032a057c2198a1f0172029c37285270dde1c7c0cc8521142a179c12681d9056218a461882d28867135468e438581c6097c5bb8a0c867b2144447425f8d82038c12f8389070a) (ReplayFast.packedGroup 6 0x23640e0813503e202dc01f824305460ce460f8625014a337a0e0c389007a06fc1d2836f052e073c446811b1722184c5c94009807a0e240df836f1e5600bc38881c1039e04d400480b7007e090c1518c1f14da155c66f86b70a4a12b20e7c76718fe08f41cf41c186de0e2401e81bf005e1c440e081f10ece073c63f850f0926131468441f1826a02dc2cb41c1807a06fc05d824d18fe0e942928e8f026a12520ddc50309fa167434041a1910222643b2889280df078449f881f13e630940bf8def144a029c2aa86cd017200e40cb8c3b03b500f60d0806f038200f435c886b07120dc441c87b30376209474f815703e209ec42f867f1ae61e9462181db1096080c0f0832d007107c601e86b910d60e241b885f10ca620e474f81570a761a0c69f818b1492196c1a088590462370405c85270c2207c4330820305f229145bf85a31d5a2fa20e0cd0b041506560f08def0486332c2ee8c370471037e26c8c7f1d1a335c64e406f844601bc6858289007a1ae416981c1108209ec42f817d1a0e02e428e867717c2351c3d2872f0ca61da424d86a30eaa0e2442581e1081209bc129833080df06841118289007a0e240e086b906d6037c14786530402053c5388f2b108221641b4817d017a31d40ca87830eaa1eac4328d4f0dfe02e42fa8e0308ea149c26c825f018e126c33886290d3218f42c08665050e323c2d6884b00de218a147c4cf0e221a1c26c803d0a4e0e241b58201029e29c434180191e5614bc12f844f0d3218f414383d70f9a15741188581048a092429a8cd90e7a122c7ac42898446342c01e86b910d50a1e7468e6f0499097e3438527029e29c43418019054230c424683a10bba1f32111c8390417133c01e84c71d5637c46a184e70172113c31f88330a1e20c41cd85e7185d08060a78a7104fe338456085d90b7608020d0c1a10415076e31486410e0507260f081450caa3b0c4c0811504de057c37186d10e4a1e3c16b825f08e506860d081db07120724435883906ca088c3d3828684471354373824714be21620e4c22306ca0724141c6171d5506860d088251a1620820d0c1a1037621040d0885b0342076c0dd8761050605f40a381a50e021eb4143c72110d50a0e41c81a1837606846858826834300f435c81a084f720e43b9885e84bf16ac37042239a1620f20d0c20b034221ac61188388343068468585e4841720b4685885a83b71ae401e41cf9e821d9a0d5c5670b4d05ae1b3816a833b0d642348dde82df16c44c8416b848e326201ec03d10d2342c41d416784be08e201cc1e107120b440858ea504163c8401c8daf1bdd024658685b31dbe3572042c8f106ce22da035c1ab00cb3124647801f067e0a3c2c0403d83b61e7c01e806b1a16021403280910d75053633a834902fe07841c48def048a029c115829f1c5e18a437682c90e5a37fa048c7b30a3501960b38085007a1e7c1c481bb03b601ac68581e1029a019408a809080cb0194697826f0c520b22096c12d08821c2a0b3c1db1a16216c1ab814d83b601ac685885e810b076c035803d010a342c1c4819c810b01ac3cf803d03c20e2404283731d3e070413d81cf029e331c0fe82830c8a3bf40b7816b1442264438d85a70afe2892042c0850381024616382d1150209bc31480110122352c4e8889900c6296a042c1db00d6342c01e879f010a1c2409889d10caa0d82042c1e107123bf4163862904de059a035c03d029a1aec1b68f2b0376062c3cf81e107123924399868902a6294c184871304620a1c5e3806b0446149405288ed0c8e16c409980850d41088e6dc879a82e725a426688b0829b1aec01e81db0f3e0dbc34481c11a92053405c871107120c242d5879b022a148c317866b0caa216a0a6cd490d120dbc1c4847509b204c416583090816190c1ba403d807a1aea029c6d305f900f601e81db07120534685805306e60704663826f10b218c40b3c84110be0d74048414d807a076c3cf83890e66342c0a680538376014a0a6cd0b06e63a7c32f8c470382331c144807501721d6442c407588ea3e9c26c801f0aee01d40978de4807b00f435d40eb82e626e201ec1db1a1600f4029c799104900f60ed8d0b007a06ec3a1403d83b6342c017879f07120dbc3998f2b007a07047428e691c923da42a88231178e014c052806b03ca078c09a8403135217e40758c5708da373420e40eb89ae0edc3e186e480d7088c1108d571cbe0932029c0b90e2e390c4da8d6d112500f63cf838906de1ccc0ed8d0b007a014c05c405f936a0d8c4a8405390b61bdc42c403d89b23cac23a802f0a7200f40f281e300a60dd407584f9031a28dc1eb806b029a089c02f81670985014e26c84750cb2014c2d780ea8cb33cac29c84f9031a28dc1eb8efb02cf196468a82310c5503ae19f80eb068208c479585391a2a26a438f85a30b42059c113471f86820cfc7958581189e0a3c1eb814d1d650dd629c8c8d0b6613041ba4053867e014c075c01d0ad60a4a029c34104620cfc79585390ade34541478efb07ad00f626c802f0a7200f4292871f01d6088c029822881d7136423a8df901d632340b28cee8e3f020467682291a962c9477d45e5904e20b46f9883c82170b4408582c88a370dcc1c4815705060784101854d1d3e197c62385a70e3628942f285870afe34d47b080330eda3a5466543618172)) (q (ReplayFast.packedGroup 6 0x289405c8039129a30f415685871d4a029c67c8d230485013644c88af111605fc33a8349029a148c2e98695009a1e4a041c0711a162674004803f00e2342c4a480791a1626141a485fa80f300f40df838906e63a7c13a8a530e7e1e5c670827f14963bdc03c81e10aea063425f81fd1ec6364c2b5800d026e0e0c2f0804b88ca28e201fc00900e2020c01f80a50096032c4aa89dd13a21d742918675029a174c34a879318be1df442140cb83c20e240758967025a2562052c083007a02940df888a814b00fc041800900e200f41c4804b03c206fc44c889709e222ba025c03f0106012a01fc083001201c401e838906de3cac3998689050a029401f89550fce25240f08e6b132208842d581f7021d00fe1c4817d007e032c3fd403f86de1a241428389007a1ccc79580ff03c239ac4c882210b5607dc08789dd06de3cac34482850e6600f4735899103c20e24110859f037e352c757803f040e11dc4eb81a313b2046476f89d51bde116c07c85d716f609746064119807a01ac1fc8a7c821f11cc4b9878d04de1ba411b8f6281ff25dc075c17d0712032e1b184691a1902961b780090d120a1401e8389037e1ccc795889711161ef432a817d014a39ac4c881e10442167c0fb8897028e1ef43448f2b1a963abc01f83631a1a081c37d86fd08ee1ca43a888a505b63b6413788a705920cbc1d440a5807a06fc44640839a1601c602f800900e2230c44080830fa61f5c01e80791226197c1b9893d07120d7470486f90e5e310c46c81e1188e06ac51280a500d6249430e893301961af45a6858701f603c47038f548197042c1648ac504de090c1158e14814b155c3428d650e0e251a041c05f00e2220446180090712241c041819d1225020e483888106320dbc3998689050a050c3ea87d10fa61f5c14c803d07120d8c12383030df60d346ca81a90e6a23640c081830196078473586c51746008c5ac407180be00242678d1f118a1f643ed888300e224241b98079122a050c01e838906ba35dc26384e715ea02e4493815d125901e601e838904ea1cfc13f8a4b0e660f7c17f81e1097e1dd47b180f101e601041f285e080e30e241b184cf048e1bec7838d9480d700f403f816e80cf09bc1408331158a3b5a01fcea318a5007645b88f7056e23ea004c009003a1fdc68587c6803b00f40df87bf1a16206c2c487bc80131aec004803f003a00f40df80671a160d2c07585fb12a1019e47c88b711ee1454439403f8d76002400e803d037e00fc685834b01d6019c45780ff12cd019e0bf803d037e19d436b85890f26222c026cc5f0e5a38641ae8518807f00741c483730f2a00fc489834706ba2f4201fc03d037e347c44189151c120d7437d83030f6a1d8c15582830ccd007601e838906e606fc01784eb1d3e197c00e803f12a2272c47b889302860134623806b09c600ec03880790ef6317c0338e0280f3174c2f6865f010617e403c84a913820ba44e140838b86174c2f685fd138a374c21d86de80e302e409c8eef1a4a04743aa8b9918be019e12e8d9e809b00f40df863a80773a7c0f8846100a5007601d802f007a0e241b981bf09d6197c00e8df71b4e17f40268119051632dc033401d807a0e241b981bf00e218ec00e80b902721c5c09f88ae80e300bc01e838906e606fc275865f127a22043ab80b900e237dc6d385fd009a2362038c01d11b101ae0268efe8077342c01d40678d963a1c2ad8a68807700f41c48373037e00bc2758e9f0cbe00ec6fb8da70bfa013408c828b0d9611dc68f8eab08ba24b2026c64900323a7c62382f500f217840388e6b0616020a01dc03d07120dcc0df8d1f098e02e446d801d89c600bc2758e9f003a0c2c09a81f103c60f2c2e1822903fa15fc736401d89c61d9c24b81e300a608f435740098d76002400e8f811a1601343e3401d803a15ac149803d1d9e0e34006802f07120dbc0df81351a52125401d803f0fed00ee38880a48013002401d80670e8e26e44a889b506960d641814067807a342c47c88b70a2a06fc439403b801201343a3805f00760a9202fc1bf00790136685812480131aec01e836f037e0024314804d007e254444989b511ee017c3038df51ca50136314803d071206fc026810f120e230c49e888109aa051c32a83630c3e34cc14e8bd0809b342c2f4862900ce013445c40679a3e0484462878d06c63d92004c03d071206fc35d836f005e002403580670332272c47b805f007a0e245c78bd117ba064c3488b6317b202ec11f8cdf0c5506661c480a5814a043e087858909ee259a087c88b112e1b541b18302814b241c461893d0c620d8c5ee406780121aec01f8389007a00bc1b781bf00d6019c388406b843e0c2c283813480cf0dbc017803d037e0e243b381e508061adc24b81e308ea14e40cc8249014a019c719820f00ba067c6c983bf01fa130c22784c50a5d019e28b803d06de078c0f2819904921adc00c8f2b0a720e240358ec5044e019c7358c8f00ca0cfc2fc85a1021e130c2628cd5007a06fc22f852e814b1d9c24b802f08ea078c0f2840303321adc2f484d1014a083c0cf80fd089e15120cccf2b047a2d243158e7f0676066431240a5849201ac11380fb14d101ae0f281e31e5608742cc8c5700d6313c23280d701f9002635d800912de00fe6858d1f11f100260048389007a06fc1d2836f005e) (q (ReplayFast.packedGroup 6 0x6c00986b905a600ec0f08f4500be00740be803f189a19dc6b986a30f761ef445287a50eaa1484397805313020b1c3148641022a1c1424380b880a707847228066809b00ec0f08011007a39140048f4500be19fc1c481bd0d72006c00e801313e6207440f88b112d22854704806f03461be42ae81fd1432310c51283cb077a076c0ca810b158900e60098009003600f40de805f0d7200e44468985189a252201fc429113100e6009899e8023017c00d803f00760394004803d0712078400884750a4e19044c08bb50abe188c0488b0d09ae01fc67382211a9601741ee401180760784004803d071200e400886991a96289403f855d012100fe00980a500be007401e899f007e06f44a4403f9c6a0132008c0111d462a0200dc03b001200f41c486b90d06006c33f836b04fe00641428ce1055e176411887cd016e07ac12686990591006e02f803b003600241c4806b0d720074009803d070e1a0c00c85270c822e7c595812b0266075c71a82af07ae00fc029863903c201e201fc9691d9a00fa03cc6351cd607fc110401b8026002435c8389007a007401d806b00be02e4041801b055e01e400286cf070e078400483890c721a0c01e8019050a1a64735824504621af2041c8b112d2277c4cf8d2d0c52072203cce3500a72524026c429111900fe0b989de8077017c01e8009037a1ae400e80130eee00ec0d0895913720b4c18d403b80be00f400481bd0d72007400980530012013401e8389007e0dac795805f037a004c03c87e70076252203cc03f00be013403c801d00120dac01e838900261ae40de831b1e560abc01d816280f300241b58f2b007a0e2400987bd00762232026c03d0012017c0de86b9003a004c05c804d00a727344498b7712a1013601e8009037a1ae400e80130246353c31987550ebe310c36887851b8a222c05e88b0807f007400980090d72038c035805f007e16dc4a8403f803a004c004805f0d7238d401f89cd0852224a01fc01300121ae471a806b003a00fc4ef8429112d00fe3b0831b0ad900760048013003a244c01e86b9037a24fc461865300be07e4440401d8012004c03588c30d7224fc00e865300be220401f890706d62e746a9403f8012004c02f88810d7201ac461893f003a0e240b5401d80be0074009803d12262204052893f037a1c3200ec00900261f4c3eb88f700d6230c35c893f007a0e2402f88810ca6050c00e836b1b7602e401d88d8803b004c004805f11021ae449f865300d6230c01e8389120e0d9c3c388d90f4e1d8c3948d0508e60f2449285ab1a01004e685803f003a017c01e8009037a133c009804d117637c43c08f45117d0136026803f003a017c01e8009037a133c0098f0910ee37c443e8f450f01013601f803d037a004c1b4835f117500fe02f803d00121ae44428af509ce131c4978929011e02e200ec05f007a00240de8013009a007443988b7189a23ca00ec6b911f5004e685800907121c4400e836b00f209fc320898100250076004871100a601ac02f86b9009a00f400e8641173e194c01f84e50a2621f467188be80f3014c035805f009a22dc7b38872807f335401f8f450d150076042801c80a7002402f86b9009a221447d84c7017219045cf8082807717ac34180790d32014c01d80ed01ea056425e8c4680f317ac3418527186230941e384af0405013668580cb099e01e401e81bd00be013407f84e7121e313445e40ff90da21dc78b8eca809b032c03c803d001206f434f805f01fe131c05c8fa91ece1f0445985db009a22fa07fc4cf007a37c443e80bb0a52179c1248c9b1f39032e01e8079037a017c06580ff09ce3d9c45e40ff89ce21ea065c0090d06032c1b5803d00f21a7c02f8299098e02e426b810f0c521a640f88cc30a65032e01e81bd00f2017c06580ff09ce22f44ba8900819701e434f805f001200f41c480cb00fe074c26380b91f52176c51683291205043e2938683070e0f1a07fc87510d900fe267803e819701e434f805f0d1501e602f8299001200f403c86b9037a1f7c3ee8885118e131c26880b909ce24a426b877f0f1a032c3c485db125e0136289804c8197149c35c87df007a0e24341836b0bd60f1c31486990cd223743288c47007501e601e81bd00121ae403c40a58d72002203cc05f001200f44428079098e395c72a80b91b42020e57a892e80f3242c4638929028e3954267853d1a0a137c2898783125e345c789893480e30d6c4858359118d002601e81bd001101ae0de803c809b33546a68884807f37c443e40098d760024038803d071200fc1b98e9f037e342c03c808303c206ac02680a512ce206c4f88a2506ba382437c8c4301fe032c0358a0f0b5a187450b810f1426355c22d899101f6302a087c0bb09520fcc66583bd1ead03fe05c8559007102960048071007e00f40df8d0b00f2020c02681e10712148c052895902fe03fa052c52303c20e240be80a501ff19d41a4814d0ba61a543c9879d0e5a1bcc7178d81014e04541218e0d058d02960be803d06e60e2474f81e1035601e468581bf0ffa289405280cb00d627a42d680ff13d6355c22d899101f603c45bc825d181503fe06584751d3e1ff40f081ab144a039405d85250952332c121841b040607f411c86ad097e2b9461b80fb13da14ac2f9877081971a146b240a586e60e2474f81e10356) (ReplayFast.packedGroup 6 0x24361403180620026004801080632014263880c803b03e4076838e802f092400840138496004600e8013006217bc00b8011134633fc029888e8063239435c801d0022268c009801711ca038c4d9804d134a1bdc1b382730636149c44781d906ce1ea414d8031061e2322026c01d1366194c00889a3002e2394026827317820cf2026c01711ca007400889a301c60d441b5801300aa223c08d814302be32f4026405390a22392026c527003a00444d1801701c60d4434189b30ca6004c0ad811b1a6618a41e38d051355004e00e8013129d00c61c38ba28023004400b88e500aa00744d2888f0062004e00988e4806303ac4a7401d9a16005a008c8e50022014c00b88e500220154447801d0062269c62689b306e61ae42f78349009a0d741298bba80ab2394008885080a7253c009c1bd002501361ae88e51c322bac37c89b30dde1cbc66686b90bde36041958c73022a09bc31482bc803b2394018801d06e2055c36e401d80622394008894f134e23946f4804d13660dcc00e404d91ca313419e4031802e239400888e513621a344a789b30ca610a419e401791ca004447540139056342c42a400d802600e2005c6b90016197c0a78aad060e1fa2005c6b91a0e149c23a84d90aee197c29c814f002e00c41bc837d0d6a002c006810912d6123c778869907ba0f4c288803d92da00f4468400d80620df435c81c508ea13642bb80170a4e3e9c006800b014200c435a809b159e01bc64e83d30cbe053c60b805501f9002e01886b506fa0de432f814f002e305c24684d91f4e003433e86b90016149c23a85770a720b8c64d804d193e2b3c1fb809f07fa01bc2b78c9d0c4e0f4c16e82eb038a014c5b482691771014e39c89fd08a62812026c00d0a4e053c26c81290226123c16e805502f100c632f8539002e3bec0a78c171f4e003433e800b0a4e11d427586190cbe005c0a78c170cfa13ac0068d070a4e14e42fe86050061005e26c8fa70cfa1ae40058d070a4e11d42bb8539029e01341df8f3900b6019c35a8437087a143401880170222014a00bc53908ea19f4293850d1a0e04a40848acf18ca3b0464e8557002e1e42018c6b91a0e197c29c814f09b211d401840178a4e10941d1801711c901ae4f1835d12bd019e026814f1f4e11d426c857700161ae400683bf00b6019c33e85270a7201ac094801f08962b3c1fd850d014201bc64e8f990d72002c23a84d90aee01341df8fa7001a053c02d806700d604a400f8acf0a7219f429383fb0a1a028434e806f8c7a18dc34c850b0add01ae026814f1f4e11d426c857700161ae41df805b00ce149c683896b091e16f468d869901be3d5420c824d1191019e005847509b215dc1df8f390cfa00342938fa7088610e421f82a91d62026c7ba896b03be346c31b86991e2615bc11985d080b715241be8c7b0ed901360068d0708ea13642bb865f0a72053c2a083c30b9a016c0268d3f06fa15340f4816d00a731944b5404d80a6019c183804d1191014e23a84d90aee00341e1800f0a72197c2a08fa70cfa149c0c882e31936014c1ff864f08ea13642bb800d0786003c29c867d0cbe15040c882e31936149c02983ff0c6e3274209869c80a714e432f84d908ea00340a785cd0a82341c2b2829505ee0c1c02988c880cf197c0a78aad0a4e14e426c84750d0e0de417c86a90ae607ec03a40539a0e149c18380df00a6091202fc8091a161f22029c16d0d3225aa026cd070a4e0c1c06f8305001a053c26c86830bd601341228029007e178c2ee84ff15c21fa42b7404d8bd61a0c006852703aa013401d8c251ebd013618383050fd500fe17282e1067500ee0ea8e3080530d0416e8380802f149c34c85e707563272006c14f09b211d400682cf002e00ec01f859d005100fe0a7847509b200ec33888c9005208842cc85af00f611542358b4504b62b4201dc1fd1191005e01d800d8cc2158c2b0855f0aa6053c26c8d070a4e11d40068017186225ac64e869d02523b0427e8fa11b2232fc1e0879105ee02d41838ec90499005e00485df001611d426c814f0cc2130c1e0800d0ac615842ae8017049a091404b801f0d0e2f8a01ec34512f9005e23a84d9029e198426183c1197e16742b185610abe341c29380df060e0bdc113807b002e00f40948ec1016a1a0c0ee403d829e11d426c866109860f046c885630ac2002c293848f1a36105405a81111d31005e26c814f08ea32fc183866105ee080c006855f0aba341c1248333002e08e201cca330c1e185460d40138c1a185c60c400d8bce0024005814f09b2149c23a8013047e1a6464e800d1dc5004e34c85e70012053c26c852708ea25ac64e8673001b177c6c8400b8016053c23a84d90072198426185a10a4e004c7378e8d025e0c144b5803d000e1a642ae824b04723bdc360400b89b2002c0068527025e25ac31b803d184a0a1a01ec527029e004c01dc307119100e6293814f00260c142ef40118022002468f86b90bdd004601d8039037a00246858011116900ee0df80399a160024415401389b2004a00ec23509d5006e2c280e6802704bc77c401190e23d9c47740098072017c01e8009002206f435c801b0076004c169804d007e00f40048389037a0074009888b0fca25643f3817f0cee36b43d2872f1886014c0ed8980807f00e40268653007a00241c48011037a)))) (q (q (ReplayFast.packedGroup 6 0x12c425380ef07d6074423d8003075e01a405f80210a5a01840158b02800700d4000859108f211d432682c501de000c0468a5481df00d423a80011bc6119c1ed80c5096a03bc1628c45007903be00080c508f63244000800908ea378c23383db096a31140e340c588ea11e4753408d8006185c52840618c26185c59f404782e605bc023403588ea00046f1850302a20132000c1e9006a018415f82c505720004046800916122c3c58c8afb0d2200ac0108173148610344ff402b80121414281822b06420d0c4f24001806a018415c82c5057e0a641e281d10a0611e423784f30d1e1a74042816f0306164c01081cd16122c3c58c8a2315f6290c1c585790c360c84015834f0e6e1cd438c87410d92000413e83990b8216fc080810308fe19542778251049e35a2046c0c5011a0082062c03500c20afc0b78b14811b00d403082bf058a0ae40b685030a0a08ac1a1847516122c6457d8321130618bc4c34061806a02341608061018a008407781d1190e03de25884b3096a129c1298a7681df00d404680030582290a062c061006a000c046858f018a03bc0b78a5881df11e425884a701de0f8c09b860914b903be1f0861314a9018601a808d0582000c0308a4281872bec190884480c300d404684a709620fa41f282c1096a311401e816d03a211ec25884b501ce03bc1538060811b030c01a81e903a2140c279818302da03dc34e808d03e611ec25884a700d203e41f240c583d2031207bc0c303a211d423d80f7106e01a603480e681ef11d425884a707ca03e441b40c3806a047c0b880c301ed05c623a86c6823f00d40c980c308ea0bca061c003018503de0018a60818728d42408a4c807b00240e3403588f211d401a858f0c9500d60b88009007a00d423a80c31bba01fc10c82f30cae047c42b40c3818605c42798009007a140c23a869d01ee020446889bf03272aa45308193165903de00484b1094e00f410e83e301f6071a01ec009094e12c41f4858508f211d43258171007a2c2407b88f5023f2c641558a9881ef05c425a803d188a070c281847509e603dc34e81f081ef05c425a8c45161205bc01080f70a0a140c23c847b06820d0c1bb829281ef11e423a847b052a03dc44889bb136e04741908a9681ef11d408f8a98807b129c25883e902e207a42828475043630ac07b816f19720c4401482f3007a195a07bc4a709620fa461580f68187002471e84b1094e030c1f4858508ea11e432580f78a0613cc0f640c383d2074425884a7043a321c1f180f7018600840fd8219041e12c425984b5094e29dc1328ac883f712c4253821d07c603dc0f480c3004207446438e3d1da6140c279869d03f611d44df41fb84a62a3a0fcc14d009907c66858a0b137a37ec50341e983d2119c0f541ed8d3a1b0a0f5c009039107a628084f3083e060c210405180d2137402841e585de198a0f1c4ab095e01820f0c6db1a7d00a6341802883bf2f8c02d40bd80be02f209bc1d5026d04ce0b18132824b3cac09241dd9dea378c6f6816a83b702c404d4181830205aa0ecc31704fe0c520ebc14d0845074e68588d080031c3c375827704f200042a5822c826f166409b41cf93a6342c47f41c990c2342c41741c197d618243098be8828714ec0a141bf88b627e20dec5371e0506ee32f82fa8367117422c89fa825304a400f406f821e138400f4039981a18543098c0a800f1c7435a86c30072147c037814d0e3a19f429480bb03a2005c0d9800680df053438e837b00aa1ac4037400f86ae278a003c53b0c02326c00780070312143425a8090836712440dd406f8b1e02ec38e81d10a76062c0a981250576316c2d0806f08ea06cc07984c30912108a059c0b3124106ee07680168167278c1a48a0a80730fcc2318e670e3a14a433e84e9031202ca006c00d0c2600e20d5c253177d02ce29d8e6303a2007c0598043084100461098010800b0014008403b80760042032c065002106a6665801083470e740084019803200420d0cdef002104ce0998010824b04940084121824200420cfc57d002106767898010833310440084109821200420cacae50021039e0738010810b021400841858bba00420c1c241002106060f1801082e708ec008416f847a00420b6c1e1002105ae126801082c7178c008415f83da00420aec243002102c60588010816f02dc0084159845e00420a8c185002105362f380108287055c6c8413f81a6112a05dc0bb002101c61a98d0b00e21dba09bc5cb0105007600e81ba8077007401d4065803a019206ec01d01b904d600e8602826700741c8412d803a19b2095c01d0d41049600e85808243007431a40b3803a02ca08cc01d18d1034e00e80d282230074776410f803a0542085c01d0d55042600e84a281ff007468140eb803a176a073c01d1589039600e877481c7007475840cb803a323a05ec01d1cf902e600e85b0816b007470340a5803a1a0204dc01d1a81025e00e8d14812300743b6408f803a312a042c01d1849020e00e856e803f007400f4079897e12bc6c4407593ee27e422b8a0480df309c69f8eb4805b00b4158403380663d2202fc00900bd019e004880880b709140084055973e0042029c5531d11012e00e81d51c4900c60df89bc803b00240268431071a1f2c3d880310ffe00742bd88010a42116c2a1880c806300c40258430809b) (q (ReplayFast.packedGroup 6 0x5dc08140938cfa14e404986b11482124477d80ca812719f429c86370072040c01d85cf05c606bc023c04700ca02fa00ac0150126034201cc3b90cba16a200ac1691a0e037c1068f41072e038c26b8ef303a22a3404c80150182040c10281b901f2363c63384b7001a06cc2e381ed019607a401c40c189ae328c07c80c08133007c0738cd9013207fc34b82e2815b1a5c05640e38d323d02061c0e3013e03d200ec1651bc6172402185911d5231bc26b800103a2030c00e869d030a07541ee8225812e0272061cde30b92010c2c88ea918de000468380df013a084c0c286d903a2030c0b284d703aa027404b8efb1cf103d60ea82e2806f00dc07a8229044a05aa01bc225045200dc0d1422d8d2e0182115c1df098508967ca822503d508a611481ea820f041c7a0422998de089603f80208447172c00641b18cfa02720d6c1ad035e06c40484221896a16d210dc45908a606fa05bc049016e116c0df421989b6012210bc6b7013901be0c48c9f00dd06ce0d981bf08a6066210ac09d042719f434e420f85821cea105c0b5089904b603281e3025905d61f38175009103fe07f816d0625056e0b68224804b056c0fd40078cbe0df40f880070416062407b80250099082e0ab837d036e1244076815c801f002c02640098012003a085c0090215008e00480228413002412a40478012011a0f0c00903c1073e00481ce840f00244f142018012256a003c009000d06ce00481b28167002405941ff801212e20fec00912c107ee004853e8277002409d41f380120e5202cc00900b107c6004854883db002463641e9801208220f1c009066d077e004857083b300244a241d58012177a0e9c00918b10736004898c8393002440541c78012201a0e2c0090fc5070e0048a00837f00244fe41bb8012280a0d5c00911350686004895c8333002450241978012227a0c9c00911410606004892082e300244de41518012203a0a5c00912bd04d6004888681ff002418a40db80122832068c0ed0181031600481c2800311d40008c6a8187002406140b18a3a11f4077899481130edc232853709b601f41388fad07ca13cc28085050b0603fa03ac4d700e636f200dc54d05660222008c0090d86006c00885b90f1601d2008c00900220722050c0090296071a03ac00900921cc40e740118036004401580090092073c2f9842d00e90046004801b039e01242d6801108e601d60dc80a0802300240688319033a035c06280d90042006c00781cf0caa19f429c80490f061e143928749037202840a28e3b07920b5401181f704de01d456e83b110122484290816d0022036c2268f8504720fbc0cc40118d6217dc2fc8011022204ca03ac00901b2012426985ad0632035c0628add079e0f4440483950726018c23a85271a72190420d82cd1f4602c40f1809a803700242a480490b5a034400d80751d16072432f837d02ae0c6409a80f30922302c1288bc2803700240978549009216b406883190bee17e400d81c70cbe0df40ab831901b204d60db818901ee2db200dc01b1dbe077a097c0090372072208bc0491e9e0bca068c0090392045c00481b90142054c137837b009216b406880d91a7e36dc0e781410caa38dc4b987830e4a095c16a40d18012012409785ed037202840a98e491b2600ac21681cf1a7e04040f0854d1d16034406a8108825f00240dc80a10a92151c0e780d9079a00ae004802b123904a600480a0822f243468589e28163036405883fb188103ee180819f1aea1a7420284f309ea112c22680f901f612ac6f281a102d6045c2ca41238aaa058c0af81de823f0fc40cc410180120402010c009004104060a981d90ef10126004804881af002448d8d0b13f901ae004806a816f00244fa4075801201d204ec0090d8101a600481c480cb00241bf404993f2342c48c402b9a162812012c14d00b5008e47a8d0b1379003e2198d0b001e073a001c009039201945ba8123000601a45d8806516ea008c00b8a290d6a09745f8402380ca2dd42c581aa80072e9c0b58003180a01945ba80f501f22d8460080490045000e0348bb100b605ac05b80bb1b2628a40018ba7005601945ba821716c2012407c8c010b8a00945fd858319063e5c04b8c71182e04d410a838480d3019412c8b7480cb03cc60080ed16ce035c5fd84070846002400b809d02d600ac3078617181230144c58491023e1664080858500d2019208fc0ed002e2e0c6c9811f17e1035e0768017013a05ac600802b008616443078617181230142cc85cb0922313c63c806581ae0192091c2611811047e12b8bb08217257c4fc8a050c3a278a056c4d91cde042a011c0230159040e31b863d010504062e58c78817f02fc3098609182102fe05f8c0e81ef08e43008e4681df048c17940c588ba06fa061c00b0d8102fe3068c12814321e4685889e811b04bc094408986fa0222022c0b7008902260ab81ba80d302dc0c0406181423152027cb411876065a023c35509d6082201ac15d083605aa015c1d103aa016a010c1d3131900460ef80038b96170c02d400180021a3c0264001806a000c027800107b211d40628de30b221414281850108f213cc023814d004200443258c5b02da0d0c52b80c30111000e01a80c5000211d46f181d10a0212c425380ef07d6000c0a680ab190e05cc07b8020800700d400084750c42) (ReplayFast.packedGroup 6 0x6cc00187830e9a001406b8d0b03321e8c2508e5d018e1c9404e81cf0caa096416c82d706aa002413782211a522f5200ac78d0dd2004406c8c3303da036453e8509002a11944bf83b71a16017c09580751a221272001c005013a00440e7800303d606cc06c8a7d1866142400a84730b56008403f8d8f03da368a00ac1b90251000e00a80210b56001404e81cf000607ac0dc801100fe01340b1805f030a025c34d86990cfa342c29d81970c0e00a424e847509ae3e8c6778d8f011601040008ee9027a076c01a4029802201fc026816300be061404b869b0cfa035c2908d0b0dee04740b8816d02b607dc1f6802903da365c2d181550a9e021a014c14509aa004432a853b19ea016400482d90e4e1cac3a48c430dd212141c987cf07d2119425381990146047a001c09d009a19f400a80210b56001406b8011039e1954685802902da34e424e86130006016c0f5807f0372056c0cb81f7028a181c314869d1aea13d45e38cf306aa0dec0f68c9703320b641038b53179e0fc4393817f064a19ba014c04d0cfa004468580230dee127426b85270d3a18a4303812901020e840dc8bbd0002068a00ac005039e11cc0978128800b00b468781cd005a07ec0e7802d028e05f41b18029037e3b540cc81eb0a4235f437c86fb0dde1d8c394804d0caa00543988049000a00c416a8d6b0ccd001626d807b1a0e0c340028a888053073c016802906c619546be86f90df6008462187631a1600dc0cb802f1a0a0122017c08109b600bc179851d09921bdc0b8830d0076121c24181150726311403c8208807718a402680398a520534109402f89b6019c29c84750a4a330c1cd8ced026218a401781710c16199c10385ab1ab636a404640378dce1d8c18d8e371a2205c4024849d0586091a014c029005b052c0168a2d040100b60a58cfd026a07ac28b853d009207146d286f08053073c0148c2301b6054426380af1ace0bcc0f580491b4a064a014cc2301b628b40e140158b5616b40fd82710091003605280388003010c0068de30b223aa410781cb18fe005463784d70002074407f802d0bd600dc01f802909fe063c06580e5077500de0e8803b02b20ee46e780e51d7a3642016c1d5001a005407f8de318de025401681df077500b601b81d1008600046f18c6f0b223aa400a800d041e03fc02b80a5008e3d040818637010a025402e84bd076e0f4c0168c21003e07ec025814b025208040d084d108a1012e0c38d990b8e074c10b402d802e01b403085cf009600b46cc80e880bb135c11540579bc6005463784d70002050c06240479bc6010c2c88ea9001a083c00a8c6f09ae00040e885c903de087c0838d91014a0a3401cc0850d3900366f18c6f09ae010c2c88ea90002074401b800d0b560f5401c83350c6e19042d78211010a020c05e81d500ae05cc02e84c300ca01c428485690ba21ac42cd82f1008e078a038c03703a2010c637800d00720cd410885af1bc618dc04285910106190405e805702e63aa42d584a507aa017426b800103aa130c0328c210b92171c24c807102e606cc5d78bb904c62f5a038cde318de135c1ea800103aa130c02181d10d660794089801f151a06d40f1406580ca0e0465a834080cb1424065818d0ba2066c54686b101a617fa02ec00103aa164405e8c2102e6074404186290086050408780e500ba3d2c1aa82ed011e05ec28486670ba21e0c2f686b518be336c0d286a703f9017600081d51842010c0e880e5021e13046f18c6f09ae01742e3849900ca03b4070406580ca07a45ed8b6f04d62eb202ec04303a2043c086819080af378c01c8c6f001a0cd42c881d10b5e075432080bd0c6e021425280431d52000401b801700da018401d816700ba015c086801e80bb378c01c8c6f001a0cd42c881d10b5e075432080431d5202f431b8085002e00ec000806102ce00dc108801518de010c0e88047018900e600684a5002a010c2c88ea918de378c0e880371e8200e463f85af042202940ea869d030a060c0b7808500da017408c80970c4601c427682e280e31afc0388baf1772099c5f24071830a027c1ff850907021afc0f580d9025a01c43078bda80bb010c63785911bc60754754801509ae000408383dc8073378c02185911d523d0400684a518de135c000803703621a740c1806d02da07640e88ed100ae030c04d400d83a216446f180431d5231bc26b8015000200dc01c86990d2e017465181030126135c1f584b718421a9400685c7030e0312049c223002d017601b8039066a089c6f181d10b22010c7548c6f00020f4c049805d013102560ab80c480bb1a642d1810303aa172c2e38a45002e0254086805d003d026634c81c081271a6404e86b1038100e60e8859100863aa401b803901261a7405285a5044e0082049c1d1030a089201cc0370086378c63785911d5200547a0821503aa00e426b81d1194604cc15c8e8280db03f40f540399bc631bc1e98a450086164475484d7002a041c00ec16d0041005601b80430002378c63785911d5200740718f4109ae074400a817900da12ec0a4801f045a02b400b4015806e074402185910002378c6378ea91a0e037c00e8f4101c60e5c106801500720272023c1ad035e2a3201cc01702d218dc26b8ef31a0e14e433e806101262a3400f8099007200ec1488d99008d026629c85cb0d62))) (q (ReplayFast.packedGroup 5 0x342c00680db03f6000c6a48011000a02cc0ce81bf0cfa19fc24e865f00ce053c29b846501f203cc0248123093e02d431480fb0d3600d4009c16d039900466858007001a036c0fd80031a9201ac32f814f000a004c231846501e607cc00881dd17da268425586b50d25004e0028d0b001a036c0fd80031a920c040a7801300120134685800d01b607ec0018d49000a067409180b703e60e9c5fb40138a6e03c4076804d03520674000816d0e4605d2008c46301e606f40ee81f316e609845fe400d8d3e0272005c19f080a04fa004c3b7082e10d426d846500650016026809d000a00940d581990006002c26381ba800f342c0018157000a066402f804d013a197c008837d182e0edc02c849d0bee001c01180ef1a9e18cc3af8c430da21e1401080091f5a136c0408479044202e473d40099b8a065a003c65f06fa01642fc85f702ae00442a7867f022202146ba80a1007a049c03b80dc800b07ac685809d000a081c02680670856000c29c865f0cfa00240ab800700220df40dc81f10252014c28f800d0046046c1a2801305e604e432581f4802711d429383bb148a135c0f385a10312061c6278087003e039c7468012801b10ac001800903e2147c0088157009a19f432f853900ce003417982df024100360048003037204a426a8067000a001c10d81bf06fa00440ab865f0a72081c0e481c70be611f400a80c7019203341108019001a01440398090803304741f8852102fe132c3b587550eb61d7c054874d0e8a1d2c37a87a30cf619e46a88325081e12841da85d502090036001800906fa197c0028157002a031c0db818901ee13e423e847100ce001c0df83f10a4210ac0f8851f00a601340dc81290022081c0bf8531072600642d18087001a18a45a08999009e1d5419180a7081a0c7462d801280330df40ab81b7184e01bc00d82b5008900560048003037204a40028007037e28243a787530e2a081c0bf82e70dde00442f98c81064e0c7c13681cd03ee01fc0ca4009800a081c0bf804d0856000c0a5806b019e07ec0d3810b00161be437e807d09b60bcc3778c430ea2147426480b11db205c40df802700763552002c04d0be610ac0018683013a3bdc1bc80530a3e0064002814b02fa033c0fd8d49001605c4179864b0a3a353c02a8755037e086c2178744800b0de477b81571a7e06e40c581e102a6392406a8101024a04dc08482028007073c002809d000607ac01d81b91a16065c0a284d50022119c02f86070f0a1e3462186e91682127426b8cc3073633b408a816100c635fc075804c8007001404e8011000617b42f9802b0c5a07aa001c1eb0006001404e81cf002a) (q (ReplayFast.packedGroup 4 0x1e0fc816a8003108c0b5801d009a0004002c09d000a05340048013001e001c0b58a3b043a29a2003c05f000a00440a68009002616341fa809707ee14a40078d8b002e05ac0368c9b00860034244800718b604ec197400d993613ec2808caf01d2054c0878020800b00140a6800f02d5001600a8629000a16b4333801f02e600542278629000a003400c87830e9a134c0978545033210040a540198b5a134c294814d0cce1e0c3c5874d0b72006c1d983cf0726109c1f78018800f086426c8006803f053400f40218a1213ec2808333178a26a200fc00f002d006e0cc8c35035500661d98c28802b00e404e401389ea376a001c0030301004600781d68013003c0044005800a07aa007c0bb03d5003623181ea801703e40f54009829a02aa003c3c50759001623380488007000c003802c8007000c0fd8d0b001a036c007800700d2342c24e8003001a036c03381fb000a05f400481711a620d140268207033a3bdc0df85f70bf2022408b40099a16003406d806703f600140018d49001212c423c8501001603cc10581230099002e2808479096211142238491016a03b40af815c8013342c00680db03f6000c6a4849d00ce001400880b3033a06fc00a800901da004c0d440098cfe3524180814f00120124091849f016a18a4224800a802b) (ReplayFast.packedGroup 1 0x228b4001400181ae0134000801d00090006000800b000d000600781f90001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20829 : (runProg 6 (evenMask 217) (s20829,get4 s20829 0) p20829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h28 h56 h60 h64 h78 h80 h87 h88 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := negOk (f:=f) (i:=176) (fun eq => h176 ((endpointIff z 47 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20829 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4560 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z5767 u32 32),Z982,Z982⟩,⟨Z1943,(R Z7783 u94 94),Z1943,Z1943⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z187,(R (R Z4916 u78 78) u112 112),Z187,Z187⟩,⟨Z1283,Z6144,Z1283,Z1283⟩,Z2175,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z420 1),(R Z5129 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1442,Z6510,Z1442,Z1442⟩,(R u109 Z2322 109),Z3467⟩,⟨⟨(R u45 Z631 45),(R Z5366 u20 20),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1622 u87 87),(R Z7192 u28 28),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2550 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4733 u8 8) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z5882,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1991,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z237 65),(R Z5020 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,Z6210,Z1315,Z1315⟩,(R u43 Z2223 43),(R Z3232 u64 64)⟩,⟨⟨Z477,(R (R (R Z5152 u32 32) u78 78) u112 112),Z477,Z477⟩,⟨Z1471,(R Z6578 u94 94),Z1471,Z1471⟩,(R u45 Z2338 45),Z3566⟩,⟨⟨Z724,(R Z5417 u20 20),Z724,Z724⟩,⟨Z1772,(R (R Z7444 u28 28) u94 94),Z1772,Z1772⟩,(R u113 Z2613 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4779 u8 8) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z6060,Z1140,Z1140⟩,Z2038,Z2991⟩,⟨⟨(R Z295 u78 78),(R Z5067 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1348,Z6340,Z1348,Z1348⟩,(R u107 Z2240 107),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z512,(R Z5196 u20 20),Z512,Z512⟩,⟨(R Z1516 u94 94),Z6660,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R (R Z2458 u16 16) u64 64) u176 176),Z3635⟩,⟨⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R Z5620 u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨(R u107 Z1830 107),Z7607,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2700 49),(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4863 u8 8) u32 32) u112 112),Z139,Z139⟩,⟨(R u24 (R u23 Z1158 23) 24),Z6094,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,Z2076,(R u107 Z3045 107)⟩,⟨⟨Z348,(R (R Z5090 u22 22) u78 78),Z348,Z348⟩,⟨Z1390,(R Z6416 u94 94),Z1390,Z1390⟩,(R u45 Z2299 45),Z3417⟩,⟨⟨(R Z589 u28 28),(R Z5276 u32 32),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1588,(R Z6852 u94 94),Z1588,Z1588⟩,(R u113 Z2513 113),Z3716⟩,⟨⟨Z920,(R Z5708 u32 32),Z920,Z920⟩,⟨Z1882,(R Z7754 u28 28),Z1882,Z1882⟩,Z2777,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4570 u32 32) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5777 u32 32),Z986,Z986⟩,⟨Z1957,(R Z7791 u94 94),Z1957,Z1957⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z192,Z4931,Z192,Z192⟩,⟨Z1292,Z6156,Z1292,Z1292⟩,Z2195,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z437 65),(R Z5136 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1450,(R (R Z6534 u28 28) u94 94),Z1450,Z1450⟩,(R u109 Z2326 109),Z3495⟩,⟨⟨(R u109 Z659 109),(R Z5372 u20 20),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z7240,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R u113 Z2554 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u8 8) u20 20) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),Z5976,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1995,Z2946⟩,⟨⟨Z265,(R Z5042 u112 112),Z265,Z265⟩,⟨Z1325,Z6226,Z1325,Z1325⟩,(R u107 Z2227 107),Z3237⟩,⟨⟨Z489,(R Z5164 u78 78),Z489,Z489⟩,⟨Z1477,(R Z6590 u94 94),Z1477,Z1477⟩,(R u109 Z2363 109),Z3575⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5468 u22 22) u32 32) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,(R Z7459 u94 94),Z1779,Z1779⟩,Z2626,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4792 u8 8) u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6070,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2046,(R Z2995 u124 124)⟩,⟨⟨(R u23 Z316 23),(R (R (R Z5073 u20 20) u22 22) u78 78),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R Z1355 u94 94),(R Z6362 u28 28),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u60 (R u43 Z2245 43) 60),Z3322⟩,⟨⟨(R u107 Z542 107),(R (R Z5203 u20 20) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1529,Z6674,Z1529,Z1529⟩,(R u49 Z2492 49),Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5641,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z7697 u94 94),Z1850,Z1850⟩,(R u113 Z2719 113),(R (R Z4150 u32 32) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R Z4896 u8 8) u112 112),Z174,Z174⟩,⟨(R u23 Z1164 23),Z6112,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R (R Z2099 u112 112) u120 120),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R Z352 u87 87),(R (R Z5096 u22 22) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1395,Z6426,Z1395,Z1395⟩,(R u45 Z2309 45),Z3437⟩,⟨⟨(R u80 Z597 80),(R Z5306 u112 112),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u23 Z1592 23),Z7089,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2517 113),Z3735⟩,⟨⟨Z924,(R Z5720 u112 112),Z924,Z924⟩,⟨Z1887,(R Z7760 u28 28),Z1887,Z1887⟩,(R Z2781 u120 120),(R (R Z4274 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4604 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z5823 u112 112),Z1019,Z1019⟩,⟨Z1967,Z7809,Z1967,Z1967⟩,(R u56 Z2852 56)⟩,⟨⟨(R u1 Z207 1),(R Z4981 u32 32),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1302,Z6174,Z1302,Z1302⟩,Z2204,Z3176⟩,⟨⟨(R u65 Z449 65),(R Z5142 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1461 u124 124),(R Z6546 u28 28),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2330 45),Z3521⟩,⟨⟨(R Z665 u78 78),(R (R Z5385 u20 20) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7252 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2558 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4759 u8 8) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z6020,Z1077,Z1077⟩,Z2020,(R u60 Z2959 60)⟩,⟨⟨Z276,(R Z5050 u112 112),Z276,Z276⟩,⟨(R Z1333 u28 28),Z6300,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u107 Z2232 107),(R u128 Z3242 128)⟩,⟨⟨Z501,(R Z5172 u78 78),Z501,Z501⟩,⟨Z1492,Z6610,Z1492,Z1492⟩,(R u45 (R u43 Z2393 43) 45),Z3595⟩,⟨⟨(R u80 Z753 80),(R (R Z5501 u22 22) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1784,(R Z7535 u94 94),Z1784,Z1784⟩,Z2670,(R (R Z4012 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4804 u8 8) u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z6078,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,Z2051,Z2999⟩,⟨⟨Z328,(R (R (R Z5078 u20 20) u32 32) u78 78),Z328,Z328⟩,⟨(R Z1359 u94 94),Z6380,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2249 43),Z3339⟩,⟨⟨(R u107 Z551 107),(R Z5242 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1544 u22 22),Z6690,(R Z1544 u22 22),(R Z1544 u22 22)⟩,(R u49 Z2505 49),Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5658 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,(R (R Z7733 u28 28) u94 94),Z1862,Z1862⟩,Z2731,(R (R Z4169 u78 78) u112 112)⟩⟩,⟨⟨⟨Z179,(R (R Z4906 u22 22) u78 78),Z179,Z179⟩,⟨Z1255,Z6120,Z1255,Z1255⟩,(R u45 (R u43 Z2103 43) 45),Z3105⟩,⟨⟨(R u80 Z384 80),(R Z5115 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1407,Z6436,Z1407,Z1407⟩,(R u109 Z2313 109),Z3454⟩,⟨⟨Z605,(R Z5350 u20 20),Z605,Z605⟩,⟨Z1604,(R Z7137 u94 94),Z1604,Z1604⟩,(R u49 Z2524 49),Z3763⟩,⟨⟨Z932,(R Z5745 u112 112),Z932,Z932⟩,⟨(R u45 Z1892 45),(R Z7772 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 (R u23 Z2796 23) 56),(R (R Z4352 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4676 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,(R Z5846 u112 112),Z1029,Z1029⟩,⟨Z1982,Z7837,Z1982,Z1982⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z5007 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R Z6194 u28 28),Z1307,Z1307⟩,(R u43 Z2213 43),(R u128 Z3195 128)⟩,⟨⟨Z470,(R (R Z5148 u32 32) u78 78),Z470,Z470⟩,⟨Z1466,(R Z6562 u28 28),Z1466,Z1466⟩,(R u45 Z2334 45),Z3557⟩,⟨⟨(R Z694 u16 16),(R Z5402 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1755,Z7270,Z1755,Z1755⟩,(R u113 Z2602 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4763 u8 8) u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1094 u87 87),Z6044,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2029,Z2979⟩,⟨⟨Z286,(R Z5061 u78 78),Z286,Z286⟩,⟨Z1341,Z6326,Z1341,Z1341⟩,(R u107 Z2236 107),(R u128 Z3294 128)⟩,⟨⟨(R Z508 u78 78),(R Z5181 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,Z6638,Z1509,Z1509⟩,(R u109 (R u107 Z2420 107) 109),Z3602⟩,⟨⟨(R u80 Z808 80),(R Z5603 u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u107 Z1818 107),(R Z7591 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2680 u120 120) u124 124),Z4074⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4833 u8 8) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z6086,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,(R u56 Z2057 56),(R u107 Z3037 107)⟩,⟨⟨Z335,(R (R (R Z5083 u20 20) u78 78) u112 112),Z335,Z335⟩,⟨(R Z1385 u28 28),Z6406,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2272 107),Z3376⟩,⟨⟨(R u107 Z558 107),(R Z5263 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,(R Z6840 u28 28),Z1584,Z1584⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨Z883,(R Z5688 u112 112),Z883,Z883⟩,⟨Z1875,(R Z7744 u28 28),Z1875,Z1875⟩,(R Z2759 u22 22),(R Z4182 u78 78)⟩⟩,⟨⟨⟨Z183,(R (R Z4911 u32 32) u78 78),Z183,Z183⟩,⟨Z1276,(R Z6134 u94 94),Z1276,Z1276⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3124 45)⟩,⟨⟨(R u80 Z394 80),(R Z5125 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1411,Z6444,Z1411,Z1411⟩,(R u109 Z2317 109),Z3462⟩,⟨⟨Z615,(R Z5361 u20 20),Z615,Z615⟩,⟨Z1611,Z7158,Z1611,Z1611⟩,(R u49 Z2530 49),Z3823⟩,⟨⟨(R Z960 u20 20),(R (R Z5756 u32 32) u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1930 109),(R Z7777 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2830,(R Z4494 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4562 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z5768 u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1946,(R Z7784 u94 94),Z1946,Z1946⟩,(R Z2839 u87 87)⟩,⟨⟨Z188,(R Z4919 u78 78),Z188,Z188⟩,⟨Z1284,Z6148,Z1284,Z1284⟩,Z2176,(R u109 Z3141 109)⟩,⟨⟨(R u1 Z423 1),(R Z5130 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1444,Z6514,Z1444,Z1444⟩,(R u109 Z2323 109),Z3488⟩,⟨⟨(R u45 Z633 45),(R Z5367 u20 20),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1623 u87 87),(R Z7193 u94 94),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2551 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),(R Z5915 u28 28),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1992,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z239 65),Z5022,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,(R u43 Z2224 43),(R Z3234 u64 64)⟩,⟨⟨Z478,(R (R Z5155 u32 32) u78 78),Z478,Z478⟩,⟨Z1472,(R Z6582 u94 94),Z1472,Z1472⟩,(R u45 Z2339 45),Z3569⟩,⟨⟨(R Z746 u16 16),(R (R Z5438 u22 22) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R Z7445 u28 28),Z1774,Z1774⟩,(R u113 Z2614 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4787 u8 8) u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6062 u28 28),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2041,Z2992⟩,⟨⟨Z296,(R (R Z5068 u78 78) u112 112),Z296,Z296⟩,⟨Z1349,Z6350,Z1349,Z1349⟩,(R u107 Z2241 107),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u43 Z519 43),(R Z5197 u20 20),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1517 u94 94),Z6662,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3639⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R Z5627 u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1833,Z7618,Z1833,Z1833⟩,(R u113 Z2708 113),(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4871 u8 8) u112 112),Z141,Z141⟩,⟨(R u23 Z1159 23),Z6096,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2079,(R Z3047 u124 124)⟩,⟨⟨(R Z349 u87 87),(R (R Z5091 u22 22) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1391,Z6418,Z1391,Z1391⟩,(R u45 Z2300 45),Z3432⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5280 u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u23 Z1589 23),(R Z6993 u28 28),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2514 113),Z3719⟩,⟨⟨Z921,(R (R Z5712 u32 32) u112 112),Z921,Z921⟩,⟨Z1884,(R Z7755 u28 28),Z1884,Z1884⟩,Z2778,(R Z4214 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4571 u32 32) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),(R (R Z5781 u32 32) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1959,Z7803,Z1959,Z1959⟩,(R u56 Z2846 56)⟩,⟨⟨Z193,(R Z4932 u112 112),Z193,Z193⟩,⟨Z1293,Z6158,Z1293,Z1293⟩,Z2201,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z440 65),(R Z5137 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1451,(R Z6538 u28 28),Z1451,Z1451⟩,(R u109 Z2327 109),Z3496⟩,⟨⟨(R u109 Z660 109),(R (R Z5374 u20 20) u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7246,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2555 113),Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5978,Z1042,Z1042⟩,Z1996,(R u60 Z2947 60)⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z5045,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1326,Z6294,Z1326,Z1326⟩,(R u107 Z2228 107),(R u128 Z3238 128)⟩,⟨⟨Z495,(R Z5166 u78 78),Z495,Z495⟩,⟨Z1489,(R Z6592 u94 94),Z1489,Z1489⟩,(R (R Z2381 u78 78) u112 112),Z3578⟩,⟨⟨Z750,(R (R Z5476 u22 22) u112 112),Z750,Z750⟩,⟨Z1780,(R (R Z7522 u28 28) u94 94),Z1780,Z1780⟩,Z2628,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4794 u8 8) u20 20) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1146 u94 94),Z6072,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2047,(R Z2996 u124 124)⟩,⟨⟨(R u23 Z317 23),(R (R Z5075 u20 20) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1356 u94 94),(R Z6366 u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2246 43),Z3324⟩,⟨⟨(R u107 Z545 107),(R Z5206 u20 20),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1538,Z6678,Z1538,Z1538⟩,(R u49 Z2499 49),Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5645 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R Z7703 u94 94),Z1853,Z1853⟩,(R u113 Z2720 113),(R (R Z4152 u32 32) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4897 u8 8) u112 112),Z175,Z175⟩,⟨(R u23 Z1167 23),Z6114,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R (R Z2100 u112 112) u120 120),(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z380,(R (R (R Z5097 u22 22) u78 78) u112 112),Z380,Z380⟩,⟨Z1397,Z6428,Z1397,Z1397⟩,(R u45 Z2310 45),Z3439⟩,⟨⟨(R u80 Z602 80),(R (R (R Z5322 u20 20) u22 22) u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1599,Z7101,Z1599,Z1599⟩,(R u113 Z2518 113),Z3737⟩,⟨⟨Z926,(R Z5727 u112 112),Z926,Z926⟩,⟨Z1888,(R Z7763 u28 28),Z1888,Z1888⟩,(R Z2782 u120 120),(R (R Z4276 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4632 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5830 u112 112),Z1023,Z1023⟩,⟨Z1975,Z7812,Z1975,Z1975⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u65 Z221 65),(R Z4986 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z6178,Z1304,Z1304⟩,Z2205,(R Z3181 u64 64)⟩,⟨⟨Z455,(R (R Z5143 u78 78) u112 112),Z455,Z455⟩,⟨(R Z1462 u124 124),(R Z6550 u28 28),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2331 45),Z3522⟩,⟨⟨Z688,(R (R Z5392 u20 20) u112 112),Z688,Z688⟩,⟨Z1731,(R Z7253 u28 28),Z1731,Z1731⟩,Z2575,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4760 u8 8) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u87 87),Z6032,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2021,(R u60 Z2962 60)⟩,⟨⟨Z277,(R (R Z5057 u20 20) u78 78),Z277,Z277⟩,⟨Z1335,(R Z6310 u28 28),Z1335,Z1335⟩,(R u107 Z2233 107),(R u128 Z3244 128)⟩,⟨⟨Z505,(R (R Z5173 u78 78) u112 112),Z505,Z505⟩,⟨Z1503,Z6618,Z1503,Z1503⟩,(R u45 (R u43 Z2394 43) 45),Z3596⟩,⟨⟨(R u80 Z755 80),(R (R Z5502 u22 22) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u43 Z1789 43),Z7554,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4032 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4806 u8 8) u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z6080,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,(R u56 Z2052 56),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z330,(R (R Z5080 u20 20) u78 78),Z330,Z330⟩,⟨Z1360,Z6386,Z1360,Z1360⟩,(R u60 (R u43 Z2250 43) 60),Z3357⟩,⟨⟨(R u107 Z554 107),(R Z5248 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1545 u22 22) u32 32),Z6691,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,(R u113 Z2506 113),Z3688⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5667 u32 32) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,(R (R Z7738 u28 28) u94 94),Z1864,Z1864⟩,Z2734,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨Z180,(R Z4908 u78 78),Z180,Z180⟩,⟨Z1266,Z6126,Z1266,Z1266⟩,(R u45 (R u43 Z2115 43) 45),(R u45 Z3108 45)⟩,⟨⟨(R u80 Z388 80),(R Z5116 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1408,Z6438,Z1408,Z1408⟩,(R u109 Z2314 109),Z3456⟩,⟨⟨(R u80 Z608 80),(R Z5355 u20 20),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1605,(R Z7138 u94 94),Z1605,Z1605⟩,(R u49 Z2525 49),Z3769⟩,⟨⟨Z933,(R Z5746 u112 112),Z933,Z933⟩,⟨(R u109 Z1918 109),(R Z7773 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 (R u23 Z2797 23) 56),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4704 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5855 u112 112),Z1030,Z1030⟩,⟨Z1986,Z7843,Z1986,Z1986⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z231 65),(R Z5014 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1312,(R Z6198 u94 94),Z1312,Z1312⟩,(R u43 Z2214 43),(R u128 Z3198 128)⟩,⟨⟨Z471,(R (R Z5149 u32 32) u78 78),Z471,Z471⟩,⟨Z1467,(R Z6569 u94 94),Z1467,Z1467⟩,(R u45 Z2335 45),Z3559⟩,⟨⟨(R Z695 u16 16),(R (R Z5403 u20 20) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1768,(R Z7434 u28 28),Z1768,Z1768⟩,(R u113 Z2603 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4766 u8 8) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z6048,Z1127,Z1127⟩,Z2032,Z2982⟩,⟨⟨Z289,(R Z5062 u78 78),Z289,Z289⟩,⟨Z1342,Z6330,Z1342,Z1342⟩,(R u107 Z2237 107),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z509,(R Z5182 u78 78),Z509,Z509⟩,⟨(R Z1513 u94 94),Z6642,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3603⟩,⟨⟨(R u80 Z809 80),(R Z5611 u32 32),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u107 Z1819 107),(R Z7597 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2681,(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4844 u8 8) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z6088,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,(R u56 Z2061 56),(R u107 Z3041 107)⟩,⟨⟨Z341,(R (R Z5086 u20 20) u78 78),Z341,Z341⟩,⟨Z1386,(R Z6410 u28 28),Z1386,Z1386⟩,(R u107 Z2277 107),Z3378⟩,⟨⟨Z565,(R Z5269 u32 32),Z565,Z565⟩,⟨Z1585,(R Z6849 u94 94),Z1585,Z1585⟩,(R u113 Z2510 113),Z3712⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5693 u112 112),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1876,(R Z7745 u28 28),Z1876,Z1876⟩,Z2768,(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z184,(R Z4912 u78 78),Z184,Z184⟩,⟨Z1278,Z6138,Z1278,Z1278⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3125 45)⟩,⟨⟨(R u80 Z397 80),(R Z5126 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1412,(R Z6494 u28 28),Z1412,Z1412⟩,(R u109 Z2319 109),Z3463⟩,⟨⟨Z618,(R Z5362 u20 20),Z618,Z618⟩,⟨Z1614,Z7159,Z1614,Z1614⟩,(R u49 Z2531 49),Z3826⟩,⟨⟨Z970,(R Z5761 u32 32),Z970,Z970⟩,⟨(R u109 Z1931 109),(R Z7778 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2835 u87 87) u120 120),(R Z4496 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4568 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),(R (R Z5769 u32 32) u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1955,(R Z7787 u94 94),Z1955,Z1955⟩,(R u56 Z2841 56)⟩,⟨⟨Z189,(R Z4920 u78 78),Z189,Z189⟩,⟨Z1286,Z6150,Z1286,Z1286⟩,Z2177,(R u109 Z3143 109)⟩,⟨⟨Z429,(R Z5132 u78 78),Z429,Z429⟩,⟨Z1445,Z6518,Z1445,Z1445⟩,(R u109 Z2324 109),Z3491⟩,⟨⟨(R u45 Z634 45),(R (R Z5368 u20 20) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 Z1658 128),Z7200,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2552 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u8 8) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z5956,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1993,(R u113 Z2937 113)⟩,⟨⟨Z244,(R Z5031 u112 112),Z244,Z244⟩,⟨Z1317,Z6218,Z1317,Z1317⟩,(R u43 Z2225 43),(R Z3235 u64 64)⟩,⟨⟨Z480,(R (R Z5160 u78 78) u112 112),Z480,Z480⟩,⟨Z1473,(R Z6585 u94 94),Z1473,Z1473⟩,(R u109 Z2360 109),Z3572⟩,⟨⟨(R Z747 u16 16),(R (R Z5449 u22 22) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1777,(R Z7451 u28 28),Z1777,Z1777⟩,(R u113 Z2616 113),Z3882⟩⟩,⟨⟨⟨Z87,(R (R Z4788 u8 8) u20 20),Z87,Z87⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6064 u28 28),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2043,(R Z2993 u124 124)⟩,⟨⟨(R Z298 u78 78),(R Z5071 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,Z6352,Z1353,Z1353⟩,Z2242,Z3317⟩,⟨⟨(R u43 Z522 43),(R Z5200 u20 20),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1525,Z6664,Z1525,Z1525⟩,(R (R (R Z2460 u16 16) u64 64) u176 176),Z3641⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z5633 u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1837,(R (R Z7688 u28 28) u94 94),Z1837,Z1837⟩,(R u113 Z2714 113),(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4884 u8 8) u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u23 Z1160 23),Z6102,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2082,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5092 u22 22) u32 32) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1393,Z6420,Z1393,Z1393⟩,(R u45 Z2301 45),Z3433⟩,⟨⟨(R u80 Z592 80),(R Z5298 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 Z1590 23),(R Z6996 u28 28),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2515 113),Z3722⟩,⟨⟨Z922,(R Z5715 u32 32),Z922,Z922⟩,⟨Z1885,(R Z7756 u28 28),Z1885,Z1885⟩,Z2779,(R Z4234 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4572 u32 32) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,(R (R Z5782 u32 32) u112 112),Z1017,Z1017⟩,⟨Z1962,Z7804,Z1962,Z1962⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R u1 Z195 1),(R (R Z4947 u20 20) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1296,Z6160,Z1296,Z1296⟩,Z2202,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z443 65),(R (R Z5138 u32 32) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1453,(R Z6540 u28 28),Z1453,Z1453⟩,(R u109 Z2328 109),Z3505⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5377 u20 20) u32 32) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7248 u28 28) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2556 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4756 u8 8) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1067 u22 22),Z5980,(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z2017,(R u60 Z2957 60)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z5046,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1327,Z6296,Z1327,Z1327⟩,(R u107 Z2229 107),(R u128 Z3239 128)⟩,⟨⟨Z499,(R Z5170 u78 78),Z499,Z499⟩,⟨Z1490,(R Z6594 u94 94),Z1490,Z1490⟩,Z2382,Z3589⟩,⟨⟨(R u80 Z751 80),(R Z5482 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1781,(R Z7523 u28 28),Z1781,Z1781⟩,(R u60 (R u56 Z2645 56) 60),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4797 u8 8) u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6074,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2048,Z2997⟩,⟨⟨(R u23 Z319 23),(R (R Z5076 u20 20) u78 78),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1357,Z6370,Z1357,Z1357⟩,(R u43 Z2247 43),Z3325⟩,⟨⟨(R u107 Z547 107),(R Z5207 u20 20),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1540 u22 22) u32 32),Z6680,(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,(R u49 Z2500 49),Z3680⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5646 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z7708,Z1856,Z1856⟩,(R u113 Z2725 113),(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4904 u78 78),Z176,Z176⟩,⟨(R u23 Z1174 23),Z6116,(R u23 Z1174 23),(R u23 Z1174 23)⟩,(R (R Z2101 u112 112) u120 120),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u80 Z381 80),(R (R Z5100 u22 22) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1398,Z6430,Z1398,Z1398⟩,(R u45 Z2311 45),Z3451⟩,⟨⟨(R u80 Z603 80),(R (R Z5342 u20 20) u32 32),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1601,Z7102,Z1601,Z1601⟩,(R u113 Z2519 113),Z3739⟩,⟨⟨Z927,(R Z5733 u112 112),Z927,Z927⟩,⟨Z1889,(R Z7769 u94 94),Z1889,Z1889⟩,Z2787,(R (R Z4293 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4656 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z5831 u112 112),Z1024,Z1024⟩,⟨Z1976,Z7833,Z1976,Z1976⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u65 Z225 65),Z4996,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1305,Z6182,Z1305,Z1305⟩,Z2206,(R Z3182 u64 64)⟩,⟨⟨Z459,(R Z5146 u78 78),Z459,Z459⟩,⟨(R Z1464 u124 124),(R Z6554 u28 28),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2332 45),Z3543⟩,⟨⟨(R Z692 u16 16),(R Z5396 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1742,(R Z7255 u28 28),Z1742,Z1742⟩,(R u49 Z2578 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4761 u8 8) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1090 u87 87),Z6034,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2022,Z2965⟩,⟨⟨Z283,(R (R Z5058 u22 22) u78 78),Z283,Z283⟩,⟨Z1336,(R Z6314 u94 94),Z1336,Z1336⟩,(R u107 Z2234 107),(R u128 Z3246 128)⟩,⟨⟨(R Z506 u78 78),(R Z5177 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,Z6620,Z1506,Z1506⟩,(R u45 (R u43 Z2395 43) 45),Z3598⟩,⟨⟨(R u80 Z758 80),(R Z5593 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u43 Z1801 43),Z7584,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R (R Z2676 u120 120) u124 124),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4808 u8 8) u22 22) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6082,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,Z2054,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z331,(R (R Z5081 u20 20) u78 78),Z331,Z331⟩,⟨(R Z1383 u28 28),Z6390,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u60 (R u43 Z2252 43) 60),Z3372⟩,⟨⟨(R u107 Z556 107),(R Z5253 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z6692,Z1572,Z1572⟩,(R u113 Z2507 113),Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5675 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R (R Z7739 u28 28) u94 94),Z1866,Z1866⟩,(R u56 Z2746 56),(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨Z181,(R Z4909 u78 78),Z181,Z181⟩,⟨Z1267,(R Z6130 u28 28),Z1267,Z1267⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3115 45)⟩,⟨⟨(R u80 Z390 80),(R (R Z5117 u32 32) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1409,Z6440,Z1409,Z1409⟩,(R u109 Z2315 109),Z3458⟩,⟨⟨(R u80 Z609 80),(R Z5356 u20 20),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1608,(R Z7141 u94 94),Z1608,Z1608⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨Z934,(R Z5753 u32 32),Z934,Z934⟩,⟨(R u109 Z1924 109),(R Z7774 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u23 Z2807 23),(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4706 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z5856 u112 112),Z1031,Z1031⟩,Z1988,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z232 65),(R Z5015 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1313,Z6202,Z1313,Z1313⟩,(R u43 Z2216 43),(R Z3209 u94 94)⟩,⟨⟨Z472,(R (R Z5150 u32 32) u78 78),Z472,Z472⟩,⟨Z1468,(R Z6570 u94 94),Z1468,Z1468⟩,(R u45 Z2336 45),Z3560⟩,⟨⟨Z696,(R (R Z5410 u20 20) u112 112),Z696,Z696⟩,⟨Z1770,(R Z7435 u94 94),Z1770,Z1770⟩,(R u113 Z2604 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4767 u8 8) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z6050,Z1128,Z1128⟩,Z2034,Z2989⟩,⟨⟨Z292,(R Z5064 u78 78),Z292,Z292⟩,⟨Z1343,Z6334,Z1343,Z1343⟩,(R u107 Z2238 107),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z5185 u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1514 u94 94),Z6654,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2456 u64 64) u176 176),Z3613⟩,⟨⟨(R u80 Z811 80),(R (R Z5612 u32 32) u112 112),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1827 107),(R Z7598 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2688 49),(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4848 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z6090,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,(R u56 Z2063 56),(R u107 Z3042 107)⟩,⟨⟨Z344,(R (R Z5087 u20 20) u78 78),Z344,Z344⟩,⟨Z1387,(R Z6412 u28 28),Z1387,Z1387⟩,(R (R Z2294 u112 112) u124 124),Z3401⟩,⟨⟨(R Z587 u16 16),(R Z5270 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1586 23),(R Z6850 u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2511 113),Z3713⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5700 u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1877,(R Z7746 u28 28),Z1877,Z1877⟩,Z2769,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z185,(R Z4913 u78 78),Z185,Z185⟩,⟨Z1279,Z6140,Z1279,Z1279⟩,Z2155,(R u109 Z3134 109)⟩,⟨⟨(R Z402 u88 88),(R Z5127 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1440,(R Z6498 u94 94),Z1440,Z1440⟩,(R u109 Z2320 109),Z3464⟩,⟨⟨(R u45 Z622 45),(R (R Z5363 u20 20) u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1617,Z7160,Z1617,Z1617⟩,(R u49 Z2532 49),Z3829⟩,⟨⟨Z971,(R (R Z5763 u32 32) u112 112),Z971,Z971⟩,⟨(R u109 Z1936 109),(R Z7779 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2836 u87 87) u120 120),(R Z4536 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4569 u32 32) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R (R Z5774 u32 32) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1956,(R Z7788 u94 94),Z1956,Z1956⟩,(R u56 Z2843 56)⟩,⟨⟨Z191,(R Z4927 u32 32),Z191,Z191⟩,⟨Z1287,Z6154,Z1287,Z1287⟩,Z2178,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5133 u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6522,Z1447,Z1447⟩,(R u109 Z2325 109),Z3493⟩,⟨⟨(R u109 Z657 109),(R Z5371 u20 20),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z7239 u94 94),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2553 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4751 u8 8) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),Z5958,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1994,Z2942⟩,⟨⟨Z247,(R Z5037 u112 112),Z247,Z247⟩,⟨Z1324,Z6222,Z1324,Z1324⟩,(R u107 Z2226 107),(R Z3236 u64 64)⟩,⟨⟨Z488,(R Z5163 u78 78),Z488,Z488⟩,⟨Z1475,(R Z6586 u94 94),Z1475,Z1475⟩,(R u109 Z2361 109),Z3574⟩,⟨⟨(R Z748 u16 16),(R (R Z5459 u22 22) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,(R Z7457 u94 94),Z1778,Z1778⟩,(R u113 Z2617 113),Z3883⟩⟩,⟨⟨⟨Z88,(R (R Z4791 u8 8) u20 20),Z88,Z88⟩,⟨(R Z1144 u88 88),(R Z6068 u94 94),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2044,(R Z2994 u124 124)⟩,⟨⟨Z300,(R Z5072 u78 78),Z300,Z300⟩,⟨(R Z1354 u94 94),Z6358,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2243 43),Z3321⟩,⟨⟨(R u43 Z531 43),(R Z5201 u20 20),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1526,Z6666,Z1526,Z1526⟩,(R u49 Z2491 49),Z3656⟩,⟨⟨(R (R u80 (R Z829 u78 78) 80) u112 112),(R Z5638 u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112)⟩,⟨Z1849,(R Z7695 u28 28),Z1849,Z1849⟩,(R u113 Z2718 113),(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z4889 u8 8) u112 112),Z173,Z173⟩,⟨(R u23 Z1161 23),Z6110,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2088,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z351 u87 87),(R (R Z5094 u22 22) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1394,Z6422,Z1394,Z1394⟩,(R u45 Z2306 45),Z3434⟩,⟨⟨(R u80 Z596 80),(R Z5305 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1591,(R Z7005 u94 94),Z1591,Z1591⟩,(R u113 Z2516 113),Z3733⟩,⟨⟨Z923,Z5718,Z923,Z923⟩,⟨Z1886,(R Z7759 u28 28),Z1886,Z1886⟩,Z2780,(R Z4236 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4586 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z5809 u112 112),Z1018,Z1018⟩,⟨Z1964,Z7808,Z1964,Z1964⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z4961 u22 22) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,Z6162,Z1299,Z1299⟩,Z2203,Z3158⟩,⟨⟨(R u65 Z446 65),(R Z5139 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,(R Z6542 u28 28),Z1456,Z1456⟩,Z2329,Z3517⟩,⟨⟨(R u109 Z664 109),(R (R Z5380 u20 20) u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7249 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2557 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4758 u8 8) u32 32) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5994 u94 94),Z1076,Z1076⟩,Z2018,(R u60 Z2958 60)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R Z5049 u112 112),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R Z1330 u28 28),Z6298,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u107 Z2230 107),(R u128 Z3241 128)⟩,⟨⟨Z500,(R Z5171 u78 78),Z500,Z500⟩,⟨Z1491,Z6606,Z1491,Z1491⟩,(R u45 (R u43 Z2383 43) 45),Z3591⟩,⟨⟨(R u80 Z752 80),(R (R Z5494 u22 22) u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1782,(R Z7525 u28 28),Z1782,Z1782⟩,Z2664,(R (R Z3979 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4798 u8 8) u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z6076,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,Z2049,(R Z2998 u124 124)⟩,⟨⟨(R u23 Z320 23),(R (R Z5077 u20 20) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1358 u94 94),Z6372,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u60 (R u43 Z2248 43) 60),Z3328⟩,⟨⟨(R u107 Z548 107),(R (R Z5217 u22 22) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1541 u22 22) u32 32),Z6682,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,(R u49 Z2502 49),Z3682⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5653 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,Z7727,Z1858,Z1858⟩,(R u113 Z2726 113),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z177,(R (R Z4905 u20 20) u78 78),Z177,Z177⟩,⟨Z1254,Z6118,Z1254,Z1254⟩,Z2102,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z383,(R (R Z5101 u22 22) u78 78),Z383,Z383⟩,⟨Z1399,Z6434,Z1399,Z1399⟩,(R u45 Z2312 45),Z3452⟩,⟨⟨(R u80 Z604 80),(R (R Z5347 u20 20) u112 112),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1602,(R Z7129 u28 28),Z1602,Z1602⟩,(R u113 Z2521 113),Z3756⟩,⟨⟨Z930,(R Z5738 u112 112),Z930,Z930⟩,⟨Z1890,(R Z7771 u94 94),Z1890,Z1890⟩,(R u56 Z2795 56),(R (R Z4295 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4674 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5845 u112 112),Z1025,Z1025⟩,⟨Z1981,Z7834,Z1981,Z1981⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u65 Z226 65),(R Z4997 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1306,Z6190,Z1306,Z1306⟩,(R u43 Z2212 43),(R u128 Z3185 128)⟩,⟨⟨Z466,(R Z5147 u78 78),Z466,Z466⟩,⟨(R Z1465 u124 124),(R Z6558 u28 28),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2333 45),Z3553⟩,⟨⟨(R Z693 u16 16),(R (R Z5398 u20 20) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z7263 u94 94),Z1754,Z1754⟩,(R u49 Z2579 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4762 u8 8) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),Z6036,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2028,Z2978⟩,⟨⟨Z285,(R Z5060 u78 78),Z285,Z285⟩,⟨Z1337,Z6318,Z1337,Z1337⟩,(R u107 Z2235 107),Z3263⟩,⟨⟨(R Z507 u78 78),(R (R Z5178 u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,Z6630,Z1507,Z1507⟩,(R u109 (R u107 Z2419 107) 109),Z3601⟩,⟨⟨Z776,(R Z5598 u32 32),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z7588 u28 28) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2679 u120 120) u124 124),Z4070⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4828 u8 8) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z6084,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,(R u56 Z2055 56),(R u43 Z3018 43)⟩,⟨⟨Z333,(R (R Z5082 u20 20) u78 78),Z333,Z333⟩,⟨(R Z1384 u28 28),Z6394,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u107 Z2270 107),Z3375⟩,⟨⟨(R u107 Z557 107),(R Z5258 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1583 23),Z6694,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5682 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R Z7742 u28 28),Z1867,Z1867⟩,(R u56 Z2748 56),(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨Z182,(R Z4910 u78 78),Z182,Z182⟩,⟨Z1275,(R Z6132 u28 28),Z1275,Z1275⟩,(R u109 (R u107 Z2139 107) 109),(R u45 Z3121 45)⟩,⟨⟨Z392,(R (R Z5122 u78 78) u112 112),Z392,Z392⟩,⟨Z1410,Z6442,Z1410,Z1410⟩,(R u109 Z2316 109),Z3460⟩,⟨⟨(R u80 Z610 80),(R (R Z5358 u20 20) u112 112),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1610,Z7147,Z1610,Z1610⟩,(R u49 Z2529 49),Z3817⟩,⟨⟨Z936,(R Z5754 u32 32),Z936,Z936⟩,⟨(R u109 Z1925 109),(R Z7776 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2827,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4708 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z5868 u112 112),Z1035,Z1035⟩,Z1990,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5016 u32 32) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1314,Z6206,Z1314,Z1314⟩,(R u43 Z2222 43),Z3211⟩,⟨⟨Z475,(R (R Z5151 u32 32) u78 78),Z475,Z475⟩,⟨Z1470,(R Z6574 u94 94),Z1470,Z1470⟩,(R u45 Z2337 45),Z3564⟩,⟨⟨(R Z697 u16 16),(R (R Z5411 u20 20) u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1771,Z7442,Z1771,Z1771⟩,(R u113 Z2605 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4768 u8 8) u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z6052,Z1131,Z1131⟩,Z2035,Z2990⟩,⟨⟨(R Z294 u78 78),(R Z5065 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1347,Z6338,Z1347,Z1347⟩,(R u107 Z2239 107),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R Z511 u78 78),(R (R Z5186 u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1515 u94 94),Z6658,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2457 u16 16) u176 176),Z3620⟩,⟨⟨(R u80 Z820 80),(R Z5615 u32 32),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1828 107),(R Z7601 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2699 49),Z4120⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4854 u8 8) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z6092,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,(R u56 Z2066 56),(R u107 Z3044 107)⟩,⟨⟨(R Z347 u87 87),(R (R Z5089 u22 22) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,(R Z6414 u94 94),Z1388,Z1388⟩,(R u45 Z2298 45),Z3412⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5272 u32 32) u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u23 Z1587 23),(R Z6851 u94 94),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2512 113),Z3715⟩,⟨⟨(R Z908 u22 22),(R Z5701 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1879,(R Z7749 u28 28),Z1879,Z1879⟩,Z2770,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z186,(R Z4915 u78 78),Z186,Z186⟩,⟨Z1281,Z6142,Z1281,Z1281⟩,Z2172,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5128 u32 32) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1441,Z6502,Z1441,Z1441⟩,(R u109 Z2321 109),Z3465⟩,⟨⟨(R u45 Z628 45),(R Z5365 u20 20),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1619 u87 87),Z7191,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2549 113),Z3830⟩,⟨⟨Z972,(R Z5766 u32 32),Z972,Z972⟩,⟨Z1939,(R Z7782 u94 94),Z1939,Z1939⟩,(R (R Z2837 u87 87) u120 120),(R Z4556 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20829 ok20829)
