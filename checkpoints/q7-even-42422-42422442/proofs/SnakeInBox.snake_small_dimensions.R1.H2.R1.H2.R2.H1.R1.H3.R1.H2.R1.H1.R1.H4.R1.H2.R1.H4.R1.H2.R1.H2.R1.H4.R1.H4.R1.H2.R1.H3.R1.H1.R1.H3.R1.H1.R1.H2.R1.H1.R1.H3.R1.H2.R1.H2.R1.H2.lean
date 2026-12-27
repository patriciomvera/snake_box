import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s28237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 1324080283297005574) (lf 8265096200508301541416) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928820162573) (lf 13154648132) (lf 59928820162573) (lf 59928820162573)) (lf 1957999)) (node (node (lf 92919001325703) (lf 13826023502) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419471) (lf 9371873836529263165504) (lf 16040419471) (lf 16040419471)) (node (lf 9002984002601856041108) (lf 107763548586026) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1103514964915290292)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 106115288703129) (lf 15570108499) (lf 106115288703129) (lf 106115288703129)) (lf 2056347) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 1144030862041055260) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 127552744914956) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 8265042163909842763828) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464460) (lf 1099008062188847212) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194319)) (node (node (lf 10403029131) (lf 918841539252813888) (lf 10403029131) (lf 10403029131)) (node (lf 11289920812058490978322) (lf 122606285029384) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777815) (lf 655408) (lf 1777815) (lf 1777815)) (lf 1040507)) (node (node (lf 99516071190675) (lf 9371846792941266337816) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001528610995) (lf 87970057420808) (lf 138001528610995) (lf 138001528610995)) (lf 794719) (lf 3424537)) (node (node (lf 1279072873654468620) (lf 105563719991326) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 6567779561946705330196) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3424597))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 101166076067876) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695729)) (node (node (lf 1171471) (lf 918817891967795224) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1826976) (lf 64324987412501) (lf 64324987412501)) (node (lf 794713) (lf 107764488110136) (lf 794713) (lf 794713)) (lf 208914994790492)) (node (node (lf 2080563207) (lf 1008898681950502940) (lf 2080563207) (lf 2080563207)) (node (lf 1432179870104240158) (lf 9127460872) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 843877) (lf 3227941)) (node (node (lf 8191210140627843104910) (lf 8855301933377975222302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 9002812830075578630164) (lf 44535120437257) (lf 44535120437257)) (lf 1080992019110461608) (lf 3539297))) (node (node (node (lf 13356032135) (lf 954855490918711336) (lf 13356032135) (lf 13356032135)) (node (lf 3288686629) (lf 123158993305676) (lf 3288686629) (lf 3288686629)) (node (lf 1990867) (lf 1044926379994775590) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 13892837519) (lf 8855193843688383250456) (lf 13892837519) (lf 13892837519)) (node (lf 1098979476296319140) (lf 14161362986) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007691) (lf 129755526299716) (lf 1007691) (lf 1007691)) (lf 17047486656)) (node (node (lf 88520954929289) (lf 864793387331960860) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 91268860657676) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990851) (lf 3326259)) (node (node (lf 417827) (lf 113260972589096) (lf 417827) (lf 417827)) (node (lf 1044953874296258696) (lf 11141382182) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 15973220462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503584177088541573222)) (node (node (lf 11342520453) (lf 14228676692) (lf 11342520453) (lf 11342520453)) (node (lf 104465014505614) (lf 8265060189303468556360) (lf 104465014505614) (lf 104465014505614)) (node (lf 680007) (lf 130853293113386) (lf 680007) (lf 680007)) (lf 1040503)) (node (node (lf 1220629) (lf 7379535382582227583000) (lf 1220629) (lf 1220629)) (node (lf 105565532881048) (lf 15973736558) (lf 105565532881048) (lf 105565532881048)) (lf 6510321741) (lf 3244301)) (node (node (lf 2080595987) (lf 92369580261406) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 10738581518) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3457353))) (node (node (node (lf 2483101701) (lf 954870333587488792) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9371864822732938641460) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556295) (lf 91270471270436) (lf 61028197556295) (lf 61028197556295)) (lf 17114718439)) (node (node (lf 11476787339) (lf 954875282128011340) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 1004403881100640264) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827015) (lf 16375513136) (lf 1827015) (lf 1827015)) (lf 8523833403)) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001260109995) (lf 738665108900970504) (lf 138001260109995) (lf 138001260109995)) (lf 1843423) (lf 3375389)) (node (node (lf 34636696870935) (lf 116558836432926) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893181639) (lf 9002749779680795328532) (lf 13893181639) (lf 13893181639)) (lf 7584161865) (lf 3359063))) (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 112163071557696) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843418185) (lf 104464611000356) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510795824)) (node (node (lf 1216014781350232070) (lf 1143997876691763224) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 64324987297813) (lf 134151156957267) (lf 64324987297813) (lf 64324987297813)) (node (lf 729113) (lf 130854232637496) (lf 729113) (lf 729113)) (lf 14093884496544902398014)) (node (node (lf 10671546515) (lf 864790088797028380) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 6567707499954620760076) (lf 106115691405471) (lf 106115691405471)) (lf 1892581) (lf 3227943)) (node (node (lf 106113677910169) (lf 9371900839435329765406) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135164195684672269221896) (lf 134150351650836) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1080992018976014504) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 12080144436) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315218469) (lf 123159127523406) (lf 7315218469) (lf 7315218469)) (node (lf 102762974726248130400632900) (lf 107763280150566) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679253)) (node (node (lf 10805682313) (lf 7379508360984463310872) (lf 10805682313) (lf 10805682313)) (node (lf 1098979476296204436) (lf 1826864) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827037) (lf 15972810832) (lf 1827037) (lf 1827037)) (lf 3162371)) (node (node (lf 101715631349909) (lf 900825483422728220) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575609) (lf 828739301008605196) (lf 12953575609) (lf 12953575609)) (lf 1876069) (lf 3211583)) (node (node (lf 1466531) (lf 139649252048936) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 1062942981286101034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584194637) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 1597475) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 116560312827956) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 1098986071956291652) (lf 130305886871693) (lf 130305886871693)) (lf 140203907735787)) (node (node (lf 13490135177) (lf 16107462768) (lf 13490135177) (lf 13490135177)) (node (lf 130854635749518) (lf 9371900862525073948744) (lf 130854635749518) (lf 130854635749518)) (node (lf 974919) (lf 1098976173398310960) (lf 974919) (lf 974919)) (lf 7986913337)) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 130856044576848) (lf 1531963) (lf 1531963)) (lf 761941) (lf 3326223)) (node (node (lf 10671579275) (lf 8855193846986918133790) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 9529851918) (lf 125908377247941) (lf 125908377247941)) (lf 16040927463) (lf 3490125))) (node (node (node (lf 4630814725) (lf 92369915805724) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 9371900851529957670964) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 11006246948) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1974385)) (node (node (lf 7453250302387237781643) (lf 1008922877850550356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 1062965519932293132) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023575) (lf 1099005860212703280) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 954846693886673028) (lf 918821190502694940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998013082) (lf 747672308155727880) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843297) (lf 3490077)) (node (node (lf 10551960982613777367054) (lf 7084387480700872769566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 9002776801278559600660) (lf 13893165191) (lf 13893165191)) (lf 132506789404873) (lf 3490139))) (node (node (node (lf 4764852231) (lf 954870333990141982) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 131954281152576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078771788) (lf 129753378816036) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16175194345)) (node (node (lf 1171595) (lf 7084261376612771282968) (lf 1171595) (lf 1171595)) (node (lf 99517816152213) (lf 1004403882979688484) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 8707908139066776682552) (lf 15101272265) (lf 15101272265)) (lf 17114783983)) (node (node (lf 31337759301641) (lf 12885426204) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200686117023) (lf 738678309214519308) (lf 140200686117023) (lf 140200686117023)) (lf 1876131) (lf 3506477)) (node (node (lf 123708011454623) (lf 7379508369780556333096) (lf 123708011454623) (lf 123708011454623)) (node (lf 110514274869385) (lf 90170691289124) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 12483584058) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315267597) (lf 139652204838996) (lf 7315267597) (lf 7315267597)) (node (lf 134704738771141) (lf 8707908129171172032550) (lf 134704738771141) (lf 134704738771141)) (lf 958517)) (node (node (lf 10738581640) (lf 8264952076524132401176) (lf 10738581640) (lf 10738581640)) (node (lf 3825639465) (lf 129756532932656) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 130857722298476) (lf 1810587) (lf 1810587)) (lf 3260675)) (node (node (lf 119307817394313) (lf 927851479636181020) (lf 119307817394313) (lf 119307817394313)) (node (lf 1597507) (lf 97865930522636) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3375425)) (node (node (lf 99517145063557) (lf 7822320299542938452008) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 129753110380592) (lf 15772278987) (lf 15772278987)) (lf 132507057873101) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 810731500307120152) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 9371783757939645825076) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 1062977066146562152) (lf 130306960629901) (lf 130306960629901)) (lf 132507192058063)) (node (node (lf 1006739467) (lf 17046986878) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 8855446073854818779212) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 1062950674377408560) (lf 1777875) (lf 1777875)) (lf 1693418338862694456)) (node (node (lf 46731190509573) (lf 9371810764144247308312) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 76974940848136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 761885) (lf 3293461)) (node (node (lf 837756402512576650) (lf 7084360459103108497438) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 129751902421006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 3244369))) (node (node (node (lf 13221568645) (lf 1597468) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 109963645616186) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1071946878650023972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913489)) (node (node (lf 9887797112474035109892) (lf 810731499300290584) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 122606553661476) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 9002839868166017318962) (lf 5973385289) (lf 5973385289)) (lf 208915397509228)) (node (node (lf 1237015) (lf 11274616860) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 9127198728) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401457348688) (lf 3440927)) (node (node (lf 105014032031895) (lf 7379562407478526738462) (lf 105014032031895) (lf 105014032031895)) (node (lf 57729259987013) (lf 1062930883168043028) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388457) (lf 3440993))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 1062939679261327396) (lf 680003) (lf 680003)) (lf 16577896691)) (node (node (lf 13892706439) (lf 6862945483724127797272) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025317) (lf 122606686961702) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007709) (lf 130854635290686) (lf 1007709) (lf 1007709)) (lf 17114603713)) (node (node (lf 10330573028832560988180) (lf 14227767324) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 1062937482385784844) (lf 17114325151) (lf 17114325151)) (lf 1892515) (lf 3162419)) (node (node (lf 15101075617) (lf 102265856147496) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874296258756) (lf 1044925284241702948) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040943787) (lf 3285391))) (node (node (node (lf 9740205152083657170948) (lf 13423108168) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11476983951) (lf 8265006138411358617658) (lf 11476983951) (lf 11476983951)) (node (lf 134704470204565) (lf 9002812842170206535722) (lf 134704470204565) (lf 134704470204565)) (lf 134705544077493)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543129) (lf 14161576004) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 1099008059235991632) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 1144026463994478620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 9002839847275296391180) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3522881)) (node (node (lf 1026913085091496068) (lf 8855355982071061905448) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710789) (lf 1044936279357980728) (lf 59928551710789) (lf 59928551710789)) (lf 1080994218402152652) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 1324114368224616482) (lf 9371954888128416448552) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551661581) (lf 1310800) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574799)) (node (node (lf 110511187370119) (lf 14227767331) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819161231) (lf 9371900858127027437632) (lf 12819161231) (lf 12819161231)) (node (lf 9003002017000365523092) (lf 11409162282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1103514964915290292)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 101716973658265) (lf 15571083368) (lf 101716973658265) (lf 101716973658265)) (lf 9224371956932425629850) (lf 3227913)) (node (node (lf 1269787) (lf 1144037459110920220) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 129751768203276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3293509))) (node (node (node (lf 1089541) (lf 864780748853870616) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 8855337974269622157364) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 1099009161700474990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773485263)) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 1004392885984198664) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728711) (lf 15570108464) (lf 1728711) (lf 1728711)) (lf 1007731)) (node (node (lf 117108257235091) (lf 8855355973274968883224) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 10738532360) (lf 105015911211163) (lf 105015911211163)) (lf 778319) (lf 3473689)) (node (node (lf 10478164980977407000588) (lf 109961766567966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 6789140490831622602772) (lf 5302198343) (lf 5302198343)) (lf 1908841) (lf 3473749))) (node (node (node (lf 13221666949) (lf 131954482479132) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434569) (lf 8560118002699601379364) (lf 62127843434569) (lf 62127843434569)) (lf 62129722499121)) (node (node (lf 43432789794827) (lf 927825091356753944) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 116011631378500) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 12348686392) (lf 6510288921) (lf 6510288921)) (lf 2089087)) (node (node (lf 10268893331) (lf 1080956277062172700) (lf 10268893331) (lf 10268893331)) (node (lf 1432213955031851066) (lf 127552476479496) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 876645) (lf 3309861)) (node (node (lf 8191210140627843072142) (lf 9371810767442782191646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 101165002326036) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 954870334661230632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288686605) (lf 131955086458956) (lf 3288686605) (lf 3288686605)) (node (lf 1728659) (lf 101166210285606) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 9597722761) (lf 9371702677753190219800) (lf 9597722761) (lf 9597722761)) (node (lf 1098979476296319124) (lf 14966669354) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 614427) (lf 130855037943876) (lf 614427) (lf 614427)) (lf 139654084690112)) (node (node (lf 101715631349911) (lf 927843783054671900) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223028280) (lf 8560036924712169029644) (lf 175926223028280) (lf 175926223028280)) (lf 1990819) (lf 3277113)) (node (node (lf 1351843) (lf 116559507521576) (lf 1351843) (lf 1351843)) (node (lf 1044953874296242312) (lf 1071947981517602854) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584194667) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 109963242962996) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939107644646129676) (lf 16375873652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13503521126143666995278)) (node (node (lf 13490004101) (lf 15033720928) (lf 13490004101) (lf 13490004101)) (node (lf 130854635782310) (lf 8855355999663247949896) (lf 130854635782310) (lf 130854635782310)) (node (lf 679959) (lf 134151828045866) (lf 679959) (lf 679959)) (lf 17114783987)) (node (node (lf 15944596496403) (lf 7822257240352062128152) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716906541208) (lf 16376291444) (lf 101716906541208) (lf 101716906541208)) (lf 794717) (lf 3162383)) (node (node (lf 2080595979) (lf 6862945487022662680606) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 738668407435853838) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3244363))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 8265069185507607035956) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556239) (lf 8560036937906308562980) (lf 61028197556239) (lf 61028197556239)) (lf 16040911055)) (node (node (lf 13624270987) (lf 954875284275494988) (lf 13624270987) (lf 13624270987)) (node (lf 837768498751226002) (lf 1044957718224109576) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826967) (lf 1062957271447273520) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 117110136316053) (lf 9371954879332323426328) (lf 117110136316053) (lf 117110136316053)) (node (lf 855786745484361882) (lf 90169080578056) (lf 855786745484361882) (lf 855786745484361882)) (lf 1827023) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 123155906297886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 6567806583544469602324) (lf 15503794375) (lf 15503794375)) (lf 7584161833) (lf 3424599))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 113262583201856) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192781) (lf 107763145932836) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488242360368)) (node (node (lf 1216014782356905994) (lf 6641539518842936737816) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 101716973740197) (lf 134154579869812) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 134152767569976) (lf 15101272277) (lf 15101272277)) (lf 17114816759)) (node (node (lf 10671546503) (lf 1008905279020367900) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117051) (lf 6789068428839538032652) (lf 140200686117051) (lf 140200686117051)) (lf 1925349) (lf 3260711)) (node (node (lf 123705863954585) (lf 9371954882630858309662) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527523827993837576) (lf 8707908119275567382548) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1925227) (lf 3342691))) (node (node (node (lf 40133852209157) (lf 13087703092) (lf 40133852209157) (lf 40133852209157)) (node (lf 7315218445) (lf 131955220676686) (lf 7315218445) (lf 7315218445)) (node (lf 102762089264516544363790356) (lf 11140726822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852679253)) (node (node (lf 87970460827784) (lf 7527082313574408159256) (lf 87970460827784) (lf 87970460827784)) (node (lf 1515577) (lf 122608700391472) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 129757942218856) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 101715094446217) (lf 918839882200645660) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575585) (lf 9395634188) (lf 12953575585) (lf 12953575585)) (lf 7852597349) (lf 3244351)) (node (node (lf 1351717) (lf 9371783751342576058408) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 1310768) (lf 13893214411) (lf 13893214411)) (lf 925805) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 107212584484888) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 123157382692916) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960629957) (lf 127554087092304) (lf 130306960629957) (lf 130306960629957)) (lf 132507192090831)) (node (node (lf 13490266249) (lf 16107044931) (lf 13490266249) (lf 13490266249)) (node (lf 4362477609) (lf 8855446071655795523656) (lf 4362477609) (lf 4362477609)) (node (lf 581655) (lf 12348489776) (lf 581655) (lf 581655)) (lf 7852597305)) (node (node (lf 46731190542357) (lf 7600923333064909127704) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 1071986467847127148) (lf 34638576115755) (lf 34638576115755)) (lf 6241820701) (lf 3391763)) (node (node (lf 12550660251) (lf 9371702681051725103134) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 101164599672846) (lf 117111747289221) (lf 117111747289221)) (lf 16577798375) (lf 3359055))) (node (node (node (lf 9463472261) (lf 286748) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 9371954894725486215220) (lf 31339370061833) (lf 31339370061833)) (node (lf 999912930287337614) (lf 882795691481890852) (lf 999912930287337614) (lf 999912930287337614)) (lf 62129856946281)) (node (node (lf 1155085) (lf 1080980471888609364) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 116009215361044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002143725928598) (lf 1099008059235991600) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 954862087250813074) (lf 954849988058529820) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126002723126591642) (lf 91268592222216) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 12986944728738600517712) (lf 3522845)) (node (node (lf 88521357615247) (lf 7822257243650597011486) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 801722100888240148) (lf 15503777927) (lf 15503777927)) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 139650862661696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12396716473473078771784) (lf 130852890460196) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16175177961)) (node (node (lf 13892706443) (lf 9371657641756916432920) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 14161313828) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272217) (lf 12751339582) (lf 15101272217) (lf 15101272217)) (lf 9408965512754617893054)) (node (node (lf 31337759285257) (lf 13422362652) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325087) (lf 765699906978791436) (lf 12819325087) (lf 12819325087)) (lf 1925351) (lf 3178801)) (node (node (lf 12953329817) (lf 7527082322370501181480) (lf 12953329817) (lf 12953329817)) (node (lf 128106595147913) (lf 828752502127525924) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091) (lf 3309929))) (node (node (node (lf 9740205152082650513412) (lf 13087752250) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7315169293) (lf 131956428636256) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206597) (lf 828755793683021866) (lf 134705007206597) (lf 134705007206597)) (lf 7852433461)) (node (node (lf 10738565256) (lf 8855247886883911794712) (lf 10738565256) (lf 10738565256)) (node (lf 3825639449) (lf 1044957721445335096) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 134156257230956) (lf 2056415) (lf 2056415)) (lf 3285391)) (node (node (lf 119309428072601) (lf 1008916274136809500) (lf 119309428072601) (lf 119309428072601)) (node (lf 565315) (lf 9002812825677532119052) (lf 565315) (lf 565315)) (lf 6778560549) (lf 3408193)) (node (node (lf 125906229469349) (lf 8265042157312772997160) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 130852622024752) (lf 13893197963) (lf 13893197963)) (lf 132507057823949) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 878300893584719896) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 7822284277342989189172) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472097464516) (lf 1071984265401319528) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175194343)) (node (node (lf 2885804043) (lf 17046683715) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154984) (lf 9371954907919625748556) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1827033) (lf 1098979471933243440) (lf 1827033) (lf 1827033)) (lf 1693418338057388088)) (node (node (lf 46732801187861) (lf 7600959361861928157208) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 8559919828922833928200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15101305045) (lf 3326229)) (node (node (lf 1279038238836817932) (lf 7822230222052832739358) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 738678309751390228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 3342673))) (node (node (node (lf 10000375941) (lf 102265520603164) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 112162668904506) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523156041) (lf 6789203550022498926628) (lf 44535523156041) (lf 44535523156041)) (lf 62129856913457)) (node (node (lf 13758472331) (lf 10200776728) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864371) (lf 122606687879206) (lf 64325255864371) (lf 64325255864371)) (node (lf 729173) (lf 129754318340146) (lf 729173) (lf 729173)) (lf 208915397509212)) (node (node (lf 2080579607) (lf 900812289282998300) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956091) (lf 1044909887320358920) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457315920) (lf 3473695)) (node (node (lf 105014032031887) (lf 7527136360068471586846) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 1098959680723877908) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 3473761))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (node (lf 12550758539) (lf 131954818023496) (lf 12550758539) (lf 12550758539)) (node (lf 679955) (lf 93469628776486) (lf 679955) (lf 679955)) (lf 16846332147)) (node (node (lf 1302671) (lf 7084306412609045069848) (lf 1302671) (lf 1302671)) (node (lf 134702591025301) (lf 1004403883113906214) (lf 134702591025301) (lf 134702591025301)) (node (lf 761883) (lf 134153170223166) (lf 761883) (lf 761883)) (lf 16175079617)) (node (node (lf 10330573028832560988168) (lf 15033171996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287689374) (lf 90169349013516) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1990891) (lf 3227955)) (node (node (lf 1008911880453079192) (lf 105564391079976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 972888033719779464) (lf 1062939682751217700) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846250155) (lf 3342703))) (node (node (node (lf 10268778631) (lf 13423370312) (lf 10268778631) (lf 10268778631)) (node (lf 16040419495) (lf 8265096210403906191418) (lf 16040419495) (lf 16040419495)) (node (lf 9003002018649834406084) (lf 101166478721066) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 14966882372) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 9003074085033454960744) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 1008919572671741980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 104463000387596) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 9371864816135868874792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551710733) (lf 1062950677867495480) (lf 59928551710733) (lf 59928551710733)) (lf 131957302051020) (lf 3375485))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 9372026945722454507560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 15570567272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438324303)) (node (node (lf 110512261111943) (lf 14228414548) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583335) (lf 9371954901322555981888) (lf 16040583335) (lf 16040583335)) (node (lf 974937) (lf 127554758180906) (lf 974937) (lf 974937)) (lf 134705476960436)) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (node (lf 106115288604825) (lf 15839420524) (lf 106115288604825) (lf 106115288604825)) (lf 1810525) (lf 3293449)) (node (node (lf 2080612379) (lf 1144046255204073500) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 130851279847436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3342661))) (node (node (node (lf 872488965) (lf 900827138058944536) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 9371846808334429126708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097415308) (lf 747687701318516772) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114718443)) (node (node (lf 13624254603) (lf 918844288233209928) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 1004393985495842824) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023635) (lf 15838576688) (lf 2023635) (lf 2023635)) (lf 1007723)) (node (node (lf 117110136283283) (lf 9371864807339775852568) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610987) (lf 1044923083607834632) (lf 138001528610987) (lf 138001528610987)) (lf 1040479) (lf 3490073)) (node (node (lf 1279072873654419468) (lf 112160789856286) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912811079) (lf 90169885884436) (lf 6912811079) (lf 6912811079)) (lf 7584161895) (lf 3490133))) (node (node (node (lf 13221798021) (lf 139651063988252) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 139650460008506) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 8707691955289546227748) (lf 62128917192783) (lf 62128917192783)) (lf 62129454063665)) (node (node (lf 43432789794823) (lf 954846689523630104) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864357) (lf 10738098256) (lf 64325255864357) (lf 64325255864357)) (node (lf 729161) (lf 127555697705016) (lf 729161) (lf 729161)) (lf 69827243663423)) (node (node (lf 10671562903) (lf 1144006672784883740) (lf 10671562903) (lf 10671562903)) (node (lf 1432213954964701214) (lf 129751499767816) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 876647) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 8855337962174994251806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 9002839851673342902292) (lf 57729796874249) (lf 57729796874249)) (lf 1049465172316979368) (lf 3228003))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (node (lf 7315267627) (lf 139651667968076) (lf 7315267627) (lf 7315267627)) (node (lf 1744981) (lf 8560118003799113007142) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 10805698701) (lf 98966247473176) (lf 10805698701) (lf 10805698701)) (node (lf 9002839869819446395028) (lf 122607894986800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007643) (lf 15570108496) (lf 1007643) (lf 1007643)) (lf 139654084690112)) (node (node (lf 101715094462601) (lf 1008908577555300380) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 6789167508031340363788) (lf 175926223028272) (lf 175926223028272)) (lf 1597603) (lf 3359035)) (node (node (lf 1368227) (lf 123156577386536) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 93469226172458) (lf 1663051) (lf 1663051)) (lf 7315742797) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 112162266251316) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 107762877595716) (lf 130305886871749) (lf 130305886871749)) (lf 13503584177088541573198)) (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (node (lf 130853293572238) (lf 8265069196502723313736) (lf 130853293572238) (lf 130853293572238)) (node (lf 778311) (lf 828760191729549360) (lf 778311) (lf 778311)) (lf 17114783975)) (node (node (lf 46730922074131) (lf 8264979098121896673304) (lf 46730922074131) (lf 46730922074131)) (node (lf 105565532782744) (lf 16376389748) (lf 105565532782744) (lf 105565532782744)) (lf 6510321693) (lf 3244303)) (node (node (lf 3959676955) (lf 7379454321087469649950) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 90169483231246) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 3391821))) (node (node (node (lf 1409392645) (lf 1144021517937393688) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 8265096207105371308084) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 93469494558756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 11476885643) (lf 1008918479804039244) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376486105250) (lf 14161117196) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2023623) (lf 127550328799280) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 117110136283269) (lf 10603446300) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 8560027915313891016712) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2089183) (lf 3440925)) (node (node (lf 10551960982613777399830) (lf 131951999451166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 6789167512429386874900) (lf 13490512007) (lf 13490512007)) (lf 7047028777) (lf 3359067))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 116561118134336) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192777) (lf 11006509092) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107241)) (node (node (lf 1216014782356905990) (lf 86871619387416) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 101716973740181) (lf 1004393987374891044) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 1044936275599687736) (lf 14564368585) (lf 14564368585)) (lf 17114816751)) (node (node (lf 1253401) (lf 1144013269854748700) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 81373255860236) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3309863)) (node (node (lf 12953329823) (lf 98967321215016) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877768) (lf 747687708834709540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449976939) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 954862082686615587) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288637453) (lf 123159530176596) (lf 3288637453) (lf 3288637453)) (node (lf 102762974726248130400632852) (lf 127554489745446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958565)) (node (node (lf 9530605704) (lf 7600869289869380583448) (lf 9530605704) (lf 9530605704)) (node (lf 35737953542169) (lf 14965932080) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 130857453863016) (lf 1810635) (lf 1810635)) (lf 3227907)) (node (node (lf 119307280490633) (lf 927847081589604380) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526433) (lf 1044912086343614476) (lf 12953526433) (lf 12953526433)) (lf 7047258181) (lf 3277119)) (node (node (lf 3557105701) (lf 7527172394363048755240) (lf 3557105701) (lf 3557105701)) (node (lf 15772262603) (lf 10738073648) (lf 15772262603) (lf 15772262603)) (lf 893029) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 810731499300347928) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 131953475846196) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793800333) (lf 129753110380624) (lf 121509793800333) (lf 121509793800333)) (lf 16175194347)) (node (node (lf 110512261243017) (lf 16107724912) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 8265069198701746569292) (lf 7583703081) (lf 7583703081)) (node (lf 974871) (lf 101160438923312) (lf 974871) (lf 974871)) (lf 1693418338862825560)) (node (node (lf 46730922074117) (lf 7822284261949826400280) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576050203) (lf 6124949611188743929864) (lf 34638576050203) (lf 34638576050203)) (lf 761933) (lf 3178773)) (node (node (lf 12550627475) (lf 98966650126366) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 9530114062) (lf 125907840311429) (lf 125907840311429)) (lf 15638257863) (lf 3457359))) (node (node (node (lf 10000343173) (lf 1335324) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 9372026952319524274228) (lf 57728186064937) (lf 57728186064937)) (node (lf 1071978770998050958) (lf 1044925280483147812) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129856946257)) (node (node (lf 42333143932939) (lf 1144030866671910996) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 14161182740) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 101167015591986) (lf 1777753) (lf 1777753)) (lf 1144052310303654074)) (node (node (lf 954862087049461892) (lf 1144001175226662940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 8560036922513145774088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 12986944728738600517712) (lf 3359007)) (node (node (lf 105014166282395) (lf 8264979101420431556638) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 828743699055116308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249) (lf 3375457))) (node (node (node (lf 10134560903) (lf 11274616867) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 112163608428616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716473473078755400) (lf 134151425392676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507124990184)) (node (node (lf 10671480967) (lf 6641584554839210524696) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 14966620196) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 127556100358206) (lf 14564270233) (lf 14564270233)) (lf 17114734817)) (node (node (lf 10330428896601853558792) (lf 13690830876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325179) (lf 87970325856268) (lf 17114325179) (lf 17114325179)) (lf 1990887) (lf 3244337)) (node (node (lf 15100813465) (lf 8264952085320225423400) (lf 15100813465) (lf 15100813465)) (node (lf 119310502109321) (lf 11007164452) (lf 119310502109321) (lf 119310502109321)) (lf 15906726059) (lf 3342697))) (node (node (node (lf 79791760605869319544422404) (lf 12886237248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351139264657915916) (lf 139653010145376) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 121510330671253) (lf 11408900138) (lf 121510330671253) (lf 121510330671253)) (lf 7852433461)) (node (node (lf 1543675923) (lf 9371756720948718764056) (lf 1543675923) (lf 1543675923)) (node (lf 35737953443865) (lf 14966833214) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 8707908145663846449220) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 119309428007049) (lf 1080973869248479260) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 101164465455116) (lf 581699) (lf 581699)) (lf 15906709733) (lf 3440961)) (node (node (lf 810740302977712260) (lf 8855337967672552390696) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8634004080183119200394) (lf 11946688562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080994218402152652) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 9371810779537410097204) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 1099005863165591656) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203907735759)) (node (node (lf 5033287691) (lf 17047249022) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 12751192112) (lf 1777863) (lf 1777863)) (lf 1693417238545760312)) (node (node (lf 83418980840614172431630340) (lf 7822320290746845429784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 78074452492296) (lf 105015911276715) (lf 105015911276715)) (lf 15101305037) (lf 3375385)) (node (node (lf 10478164980977407000588) (lf 9371756724247253647390) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 10738630676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3375445))) (node (node (node (lf 11074117765) (lf 109964249595932) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 113262180548666) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 97867541135396) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849)) (node (node (lf 13758472325) (lf 864774695634042904) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 14966587440) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 134152364916786) (lf 5973385241) (lf 5973385241)) (lf 208915397443676)) (node (node (lf 1677910023) (lf 918826688060915740) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 101164197019656) (lf 69823350956063) (lf 69823350956063)) (lf 15101304993) (lf 3490079)) (node (node (lf 8191075032088930599054) (lf 7600923336363444011038) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 6789203541226405904404) (lf 57729259986953) (lf 57729259986953)) (lf 132506789159081) (lf 3490145))) (node (node (node (lf 11208351879) (lf 864783498371137576) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 139651399532616) (lf 15772115115) (lf 15772115115)) (node (lf 1745107) (lf 828753594659766310) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 13892837519) (lf 7379454317788934766616) (lf 13892837519) (lf 13892837519)) (node (lf 134702322458773) (lf 1044957720237375526) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 13153992772) (lf 680011) (lf 680011)) (lf 17047617760)) (node (node (lf 10330573028832560971784) (lf 16107044892) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 8707601870102859120652) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3277107)) (node (node (lf 303139) (lf 109962437656616) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 1098968479770247204) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15772246187) (lf 3375473))) (node (node (node (lf 11342520455) (lf 13691543628) (lf 11342520455) (lf 11342520455)) (node (lf 12819193999) (lf 9371846814931498893376) (lf 12819193999) (lf 12819193999)) (node (lf 8117540287063797563540) (lf 9002839863767970807850) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706416615604)) (node (node (lf 10403094675) (lf 112160387203096) (lf 10403094675) (lf 10403094675)) (node (lf 11511056563710483300376) (lf 680016) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 2056395) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 1144027563506122780) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 107761535320076) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3178821)) (node (node (lf 1026919682161262724) (lf 8265069178910537269288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162629) (lf 1098979474886524984) (lf 59928820162629) (lf 59928820162629)) (lf 130307833233612) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 102266661453876) (lf 11342766215) (lf 11342766215)) (node (lf 100344237589254090412032012) (lf 15839002732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826438291535)) (node (node (lf 10268778629) (lf 14227767363) (lf 10268778629) (lf 10268778629)) (node (lf 16040386703) (lf 7600977402648716738632) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 129753781469226) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532881064) (lf 15839518828) (lf 105565532881064) (lf 105565532881064)) (lf 6510321749) (lf 3326217)) (node (node (lf 3959660571) (lf 6641584558137745408030) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 134149814779916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3424585))) (node (node (node (lf 1409359877) (lf 918841536568459288) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 8855355988668131672116) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028331806735) (lf 6789149506826970382372) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452495)) (node (node (lf 10403045515) (lf 954873085252239432) (lf 10403045515) (lf 10403045515)) (node (lf 133602810945683) (lf 122604673695752) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728663) (lf 15972810800) (lf 1728663) (lf 1728663)) (lf 1007675)) (node (node (lf 99516071190661) (lf 8855364980474223640600) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816351084699) (lf 6125057697579801018376) (lf 102816351084699) (lf 102816351084699)) (lf 778271) (lf 3522841)) (node (node (lf 1302559) (lf 113260301500446) (lf 1302559) (lf 1302559)) (node (lf 5302181895) (lf 8707601874500905631764) (lf 5302181895) (lf 5302181895)) (lf 7047274569) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 10603487262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 109964048269376) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750395977) (lf 9002839860469435924516) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488510992464)) (node (node (lf 1215988393071165446) (lf 1008889885857382424) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864341) (lf 127558315409512) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 129754720993336) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 10268893319) (lf 12080021532) (lf 10268893319) (lf 10268893319)) (node (lf 12953575611) (lf 130851011411976) (lf 12953575611) (lf 12953575611)) (lf 106994141370981130044981282) (lf 3162407)) (node (node (lf 10805829785) (lf 9371864810638310735902) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527527676485877828) (lf 129752305074196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1080992019110232232) (lf 3260771))) (node (node (node (lf 22541666164743) (lf 12080930868) (lf 22541666164743) (lf 22541666164743)) (node (lf 2885984269) (lf 116562057658446) (lf 2885984269) (lf 2885984269)) (node (lf 64327135043605) (lf 8707691956389057855526) (lf 64327135043605) (lf 64327135043605)) (lf 958579)) (node (node (lf 10805698697) (lf 7084360455804573614104) (lf 10805698697) (lf 10805698697)) (node (lf 1098977826827436180) (lf 1728560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 15838576720) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16107962560)) (node (node (lf 88520954912905) (lf 1144016568389681180) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 93467883945996) (lf 175926222979120) (lf 175926222979120)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 1400995) (lf 131952670539816) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 11409817642) (lf 5302231115) (lf 5302231115)) (lf 893035) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 113261777895476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1062957274937262148) (lf 112713566560397) (lf 112713566560397)) (lf 13503584177088541540430)) (node (node (lf 11342651529) (lf 16107044899) (lf 11342651529) (lf 11342651529)) (node (lf 130854635782286) (lf 8855365006862502707272) (lf 130854635782286) (lf 130854635782286)) (node (lf 778263) (lf 11945787440) (lf 778263) (lf 778263)) (lf 139654554599654)) (node (node (lf 15944596496389) (lf 9371783742546483036184) (lf 15944596496389) (lf 15944596496389)) (node (lf 864792845361676440) (lf 129756532932688) (lf 864792845361676440) (lf 864792845361676440)) (lf 6241820749) (lf 3293455)) (node (node (lf 10671579283) (lf 7822176178857304195102) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 8707601871202370748430) (lf 117111478853765) (lf 117111478853765)) (lf 108203214782563847118569510) (lf 3457357))) (node (node (node (lf 4630618117) (lf 107212987154460) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 8855392017465150701620) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 828752495148138532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762366017742)) (node (node (lf 13624500363) (lf 1144026468625399884) (lf 13624500363) (lf 13624500363)) (node (lf 1089970077883973778) (lf 14966423564) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1630359) (lf 134148203872304) (lf 1630359) (lf 1630359)) (lf 17114816699)) (node (node (lf 810731505810817156) (lf 864777994168942620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078618) (lf 8707601867903835865096) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1826975) (lf 3473693)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 93468420816916) (lf 15503843527) (lf 15503843527)) (lf 108807456308923179341512744) (lf 3391835))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468516) (lf 123158187999296) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12396716465226540220488) (lf 127554355527716) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16175194349)) (node (node (lf 10671480971) (lf 6862900447727854010392) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025331) (lf 122606552743972) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368537) (lf 1062950674377605176) (lf 14564368537) (lf 14564368537)) (lf 17114816703)) (node (node (lf 31337759301653) (lf 12482723868) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114341567) (lf 9002677717688710758412) (lf 17114341567) (lf 17114341567)) (lf 1876163) (lf 3326247)) (node (node (lf 15100813471) (lf 7084360464600666636328) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485861384) (lf 765702107344224292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 1008913530995081268) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315267621) (lf 131955623329876) (lf 7315267621) (lf 7315267621)) (node (lf 134705007239381) (lf 129753513033766) (lf 134705007239381) (lf 134705007239381)) (lf 958549)) (node (node (lf 10738581644) (lf 7822230218754297856024) (lf 10738581644) (lf 10738581644)) (node (lf 4362543157) (lf 127558314950704) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 134155988795496) (lf 2056413) (lf 2056413)) (lf 3252619)) (node (node (lf 101715631349897) (lf 954868679756480540) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115624272032) (lf 6789203536828359393292) (lf 106115624272032) (lf 106115624272032)) (lf 7047258149) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 7600959370658021179432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 127554087092272) (lf 13758980235) (lf 13758980235)) (lf 893005) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 810737553325326360) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 134151156957264) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735783)) (node (node (lf 7379454317793297612932) (lf 17046683683) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834161) (lf 8855365009061525962828) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038938879508502) (lf 1044936275599491120) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1693418338862825528)) (node (node (lf 46732801155093) (lf 8265006119719660945432) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 630578717843881992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241755165) (lf 3277077)) (node (node (lf 12550627467) (lf 6862999530218191224862) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 127552879132686) (lf 125908377182341) (lf 125908377182341)) (lf 15638257831) (lf 3211601))) (node (node (node (lf 11074084997) (lf 548892) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 105565599039546) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 1062939679261065252) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946225)) (node (node (lf 5167620109) (lf 1144037463741677664) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579237) (lf 14966489108) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 8707691962986127622194) (lf 6510288981) (lf 6510288981)) (lf 1711434936395595868)) (node (node (lf 954862087250813060) (lf 810740295393411100) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 93467615510536) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 3408159)) (node (node (lf 105014166282383) (lf 9371783745845017919518) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 9932505108) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 3408225))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 116561655005256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 696403) (lf 8707745998485074772004) (lf 696403) (lf 696403)) (lf 7852679219)) (node (node (lf 1171591) (lf 92369177608216) (lf 1171591) (lf 1171591)) (node (lf 101716973625493) (lf 1044957720103157796) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 129755123646526) (lf 761931) (lf 761931)) (lf 17114734785)) (node (node (lf 10330573011789929414664) (lf 13825064988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 10738565132) (lf 140200551866527) (lf 140200551866527)) (lf 1892547) (lf 3309873)) (node (node (lf 123708011454617) (lf 8855247895680004816936) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 882795697656070180) (lf 128106595131529) (lf 128106595131529)) (lf 16846282987) (lf 3162479))) (node (node (node (lf 9740205152083657170950) (lf 13087801408) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819194023) (lf 139654083887216) (lf 12819194023) (lf 12819194023)) (node (lf 134705007206549) (lf 6789203553321033809962) (lf 134705007206549) (lf 134705007206549)) (lf 134706483601589)) (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 13154017348) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1099005860212703312) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 6789122479188201341064) (lf 1144024264971190300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 614467) (lf 8707691942095406694412) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3506497)) (node (node (lf 1026919682362613922) (lf 9371846801737359360040) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1679437) (lf 12349341752) (lf 1679437) (lf 1679437)) (lf 131957302051044) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 7600959377255090946100) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 1071986464424575084) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114734831)) (node (node (lf 9597722763) (lf 1008913531397734458) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357093109794) (lf 8855446078252865290324) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 2023641) (lf 13153894448) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 83418980840616371454885892) (lf 8855337958876459368472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276699) (lf 738678308946083848) (lf 105015911276699) (lf 105015911276699)) (lf 14832804045) (lf 3408153)) (node (node (lf 1279072873654468628) (lf 102265185058846) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 1098966279941685268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3391829))) (node (node (node (lf 13221601413) (lf 116559171977244) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 116560715481146) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 9002812838871671652388) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695761)) (node (node (lf 112159649513604) (lf 900803493189877784) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412517) (lf 1310803) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 104465953177656) (lf 6510288969) (lf 6510288969)) (lf 1711434936395595868)) (node (node (lf 2080563219) (lf 927833887449874460) (lf 2080563219) (lf 2080563219)) (node (lf 69823216705567) (lf 107761266884616) (lf 69823216705567) (lf 69823216705567)) (lf 1013431976714764448) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 7822284265248361283614) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 97866467393556) (lf 57729796874309) (lf 57729796874309)) (lf 1080992019110461640) (lf 3514795))) (node (node (node (lf 11208417415) (lf 918841537642201128) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 116561923440716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728707) (lf 11140464678) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 1695887) (lf 7527028270378879615000) (lf 1695887) (lf 1695887)) (node (lf 828761849185206420) (lf 93464058789930) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679963) (lf 127556503011396) (lf 679963) (lf 679963)) (lf 17047617728)) (node (node (lf 88520954929301) (lf 17046683676) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356228145) (lf 747674507178983436) (lf 35738356228145) (lf 35738356228145)) (lf 1925283) (lf 3309875)) (node (node (lf 319523) (lf 112161460944936) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 91270202916902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610) (lf 3408241))) (node (node (node (lf 13490004103) (lf 13691805772) (lf 13490004103) (lf 13490004103)) (node (lf 16040583339) (lf 9371864829330008408128) (lf 16040583339) (lf 16040583339)) (node (lf 9003002018649834406036) (lf 104465013653546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706416484532)) (node (node (lf 12013707411) (lf 113259898847256) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 1826896) (lf 106115288703145) (lf 106115288703145)) (lf 1663131) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 1008922871206674460) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 9395896332) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3195205)) (node (node (lf 1368103) (lf 9371873823335123632168) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 12751994942) (lf 44535388872717) (lf 44535388872717)) (lf 131957302001868) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p28237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1628c81111c4e37cc0ac4e83867e1e5e29287969ce313247384e819c9e1a626e9c5251ba539fe3508e789cbf115c0898e5e9cfb39ec17186770cf2159a73dc12d024a008273cc6711c9139de0c38e269ceb0fac2814e738c3e1b9a71ac5210a161a8471a479f8a221e7a738c1591b261a62737c11b0a2619cc6d94e6d8ffe1faa735c7310f7e200a3cfc6a10d12115c25d866f0f3d39a63538e678ce21aea3cbc79703593996267817a9cc713bc278832e9cc3115c72fc66f08d9397606b80f09cb71464264866f1bd13966344833b1ba5395e2d485e918313956084819e9ca7133c7044dfd818237f2728c0911a611e7e236879f0f4a1ffc3df87eb1016200c34a86c70c661ada727cd2d0fd53936043807b0041392e3448dbc9c931484260850b1b611d9e3ff87669c8f1fac34c4e459bb21fa2721c3a30f5320243d484969c831a2c34685668ef31dec3bc47958fc61e5271fc1130cde36e271ec11302b138ee18081769c7319c434c4e378982143429b4e358d92376c29b4e338b5217a46754d0d8a5e0d5c686447f825611fa718c4c51c5f16a434d4533897e11342994e2d88c2140a715cd01004138a624883cc9c4f04440cf4db58af607da6d0c19f1b4236d2712c52f069234326f5c50d1ba91cd63b8877710121efc39a87bd1bd606b26c3c45d1b0d1cfe6ea813b0f8206b43bd873e9c47147429f4e218a1a130c6ea81591c3f1ee470ec7ef0e41386e3ff87fd0d7938663b8877710121efc39a87bd035a136c29b4da79b4e06b270bc52f06a6343270ac3531b3d384e35686ab0acd384601d812f1c1f005c05f4e0d88c21aac3314e0b8a5a1abc1ab86d29c13117428f847e9c0f117423f4e05871211ea701c5750bed380605981a09bff06846fec0b301d537ee22e847a9bf31efc3de4df7830e067a6fac19f1be71cac38f4df18276372a6f7c3ad096537b639a88090ee20d926b8c5910aea35c26f5c4870a6d189631286290acd37a60898db388ae36ca6f3c6a70d75379630886170acd378e2928de29b6b14946da4de38a6e1ed44048db58e6a201c6da4db78a3236da6f0c191019e06f26dcc4bd08ae36e26efc3631bbb1ef43df87769b7736ec3cf4ddb8f6a376640488069baf09742b34db7867a36da6eac4c30a6d374e3648807101237463b883629b9f0ea41f04dcd8ffe1ff26e5c527067206340d64dc990021e842364dc78f6e34126e2c7a50f7e200c35d4dc38d7637066918d048f431fbc3d04dbf9a5e34126dec5250d42368c36487fd1b771ffc4054db988da05643cf87ff0e3d36de29286a11b461ff43ff8737101636d60d684950d9136ce23687a10fde1cb40cf4db18d7614dc691cd230ff936be33286ba8e7b1efc39e4dad9a4a067a395c7ff0e5536ae34c8da98f7a1efc3f94da786c6369639a88090ee1368e35086ba9b4320243944d9f828a34322ffc5290bfd367628f838908f9366e17c84c902b536661f98d169b2f01cc3a3c7470fee1bfa2cec59f0b3a12ca6b7c1e50b3e35ba6cac03b017d364e3f98d918f7e1c926c6c1e71b19363e2ea8d8d8146097a6c5c0ad0a050ac60f482b09b13160c33e42b181fe0b541584d878a3611fa6c2c5031a02103c05f47838f661e0a6c1c0bf1b03104420c85029aff0eac1f04d7d81fe35ee01d812e9af30eb40104d778672265267ec1e919f935d626684b29ae715d42e04d718c9a170a6b7c061041d34d60218d349adb173c2fb4d6b832e06540104d69868e0caa374c6e90009359e0ca832e8dd71bac0024d658b0217da6b1c03d082e02fa6a8cd5105350e7e1bc8417073d3586209840d0a05357e38a87598fee1d62393c15b0dfb1bf43934d5d89fa10826adc379073d356603084b29aaf078c01e81f49aab1fdc3a347cb83c601142c381fa8e9316442e046ef8dde1d2237dc5470df61f2a6a9c5d10ba6140a6a8c7470fee1d4a3aec1e30cba16140fe800b055d1bce379875c9a9f0de4022858707351c661bc80450b0e0e72101c1df04051bde08e84258dee1c6220fc42509da107a6a6c4d507c11c2638487818fce1e02158c65d0561352e0f180450b0e07e23a0c7e70e8135262ee80af04bd1f1637787c50a8d17fe28d84cb0a7d17ee2fd854b0bfd351e40487349a8b16442df4d438af216fa6a0c65d05a61a0269fc2f705f2235a69ec2fb11f10f8e02683e2938b02bc28140ab8156140a2e4c5c9131a16ac4e24d1b8fc61e224c8c52909a214fa2e4c5ad0b5226422e3c5c90a92171a596c21f04262cb268cc5291a3533462958d1899333264322864319a1326664b863f193134ee19986b38d661ac42b34d399a26071469bc19100410f8e2c5820487bb0f8c24e83dc9a6b0de423c8583073d34ce26a817c9a6313540bf4d2f8f6e34b63ff879e9a5706440584d29833a349e3d087ef0e5934963958d238ffe1eda690c3e7080d347e181812b02f9123e24a848f0d91347629583a91a370fac2194d19875210da68bc3a90a5210ca68ac73510121c723cbc6c90e7a1efc4074181830e0c5a0bbc181094205da196c77f0ff21e5a195c32d0a020caa689c149031e0712688c5770b7d343e17783629a1b064c0df4d0b86e6113422583829a1318e431a8cea9a0f05e40bd808f060d341629084b70a0e14da681c4c30a65340605080a50a0533fe2af854b008207f267ec0ff055d) (ReplayFast.packedGroup 6 0x14da791cd2d0f6e14da790c5010da53c7e3c787a29e3b05240104f1b8d123c6635086c69e2f0d5c3714f159d361aea789c5830735391e72784688d0b0fac218467f8d0a153433f4db9897a19bc288846d1b7234b424a8e469e2305240834f0f8906353c1744f0d8dea1eaa75cce1d0f62132475c8e3c9dff14646f34ef1814602fa710ce210d293bae3d88de91c320dfc33284828e2b1ba438a4edf8bb2097a71bc0450b0e07f2713cda90a75388624883c69c3316a434e4de98ef61ec42d483c709221a6a6e1c3e703dd1f1e39587c69a7b101427086bc9a73010c1cd4d1f8bc21082596c3a907b120260848e088fff00d401c847c8ff3042424047f7808212023f7c5e10d791fb62918efe8fcf133c77847e38a163b7a3edc50b1b851f662908e208faf148470c47d58a2637a239ac5210e691f362978d388f93135477547c78a32389a3e1c5211c6d1efe17b8d3c8f67087459643e3844a0f8a364c4cf1a3d06be29381ae8403077c100453b8a4214ea150c1e105410a7e0f0829e87070dcc1c1438586e60e121c3c373070d10be291842e88db115c236446988ae11a229cc5210a711b1e29286c88357149c0d541b18a4e06c2216c5250d8d07be291842c83bb07740f744e78f7e139a398c7bf0e611bb63f386ec8e071f9c381478b8ff21e2a375c7f90dd51dfe3fc877e8f1f1f8c3c744978fde125a3d8c7ef0fd91be63ff86f881f31ffc07c478d8ffe1e32389c8090e251d9640487648edf1dbc3ed47af8ede1f523cdc76f0f351e163b787848e1f1ecc38747058f661c123b6c7d90ed91d8e3ec87628e2f1f6438b46e98fee1ba23d6c7f70fad1c2e3fb870a8b1f1f342c745478f8e151a3d5c7c90a8d1e2e3e1854689cf1ec427347138f5a139a37cc7af09cd125e3d5849687d31e2c1f440f98e2603e2002c6f900091bc637880048ddb1bb40024f0b8d123a0e354818d1d053c262c5820583be0812299c5210a653c1e2bb867c835b149c0d645358a4214d2081c2cf0cba040c1574e05899a147c7024f05828a06fa768c4d51da135062c28d408ebb0b4c3ae41fd83c607f20fdc1e303f50e761bc839c8cc71184331410788c6041a0fbc1e303ed07e60f181f883eb078c0fa420f83ca083a29fc5290a7d120e22e848288fb117423e448188ba12021fac37d07e90e661bc839887370de41cd44338a5610ca1dac37b0769097e0f3825e886b14ac21a44318a5610c221bc52b086d10e629584388da714b436942b383d20aca157c1e9055d0aae0f482aa855b07a415641c38a5e070a0dec52f037906fe29781be838314bc0e04f0389a2388a706c68b1c19363e0f38d8e9a93079c6a44d138a5e344a780c14302f1071629781c49dff06ac271842e9a07130c290815b1c3e340a77ec3eb08411c9e39387c09df715542e04ef98a161a843448ede80db16b40364ef78b26171277ac2c705923102779c7670e6d3bc60bd817f024639326f0c52f1bc13bbe2f0841e8e4319d43904e238a52388a3c4c5e90f1137ae28c87bc9bab14646fb4dc990061e463df87908e43115c28c87209b631e4c40147bd830a067a3c4c6010c8d1c9635085190d751c8e2908db08e431aec08d8dc888f714846ea87bd0f721efc3f787f30e423b4a0aac5211bd501b622e806d09920bec0aa84950922056c39187250fc61efc3c487f307961a741bf866508f5033e06780d500413bb630f8e0a9cbf132428c8e5e9da7132417d806d0b5a3b4a755c5191d5534360a28d0c8a6f148429b4eeb812205e425783e09dbf130476f47f18d4e39220aac45d09920bec2d68d930d36124c3f887f30fc61efc3c48725079605541bf810908f9364e26482fb00da16b40ad8d930d353ba60e5817a9dcf147420d4d9f8a52072c6cf4ee58d121a8428c86711dbd3b8e34486a10a323b8625d866f1dbf1a643f587fd8ffe1ff435d4edd8fd61a5276dc527027606b276cc513022637da759c5ad08823aca6dac1e31b693b5e0848e069a4f04240bd47878b5a1a6a3bdc7ef0f0d11ae22b81131bee349c23547338ef61cca76ac513022605546f98df69da73ae40ad4ed1828a071c04881789d9f036c0784e598a4a1aa472c48079012149440386c88eb71f9c3ad4ecd9b521a6a765c50d0d52061c19f8de39bc6121c24287969d93071c763c1450a5e036c07881bd00f6021c0c78d369d8b051429784f101b606f2761c52f09e20d640df4ec1817a008275fc45708d53af60a281c71d7714bc19b80db03853ae624a869a9d6f1cac3b94eb58a263a32759c3a307993ac60ea89909b67144c6d94eaf83c60b82756c11b033d3a7e1708e9f05c53aae08d8db28deb00143d986f49d5314340c2873f8a4e1cfa753c13b02b13a9619e83629d4702440784ea1816603b274fc04103f13a7626a809101e603c404f80bf007e00ec1ed8d17895e05e23d2c0df1a2d1e4e3df87a482bb20243c9415582ba121c0aa4e158a52072c70a4e9b89ca13640cf4e998582067a74bc4570976046c339851308d9381622e8e049b3b11746ce4ddd8a4238dc6ee8d0e8fc31f8c3f04e958212060c0cf4e3d897a38f2749c1450a5e071c0de817f02f6033c0908e4c9d231ef43df877706cd3a3e03283e09d1b044c0cf4da78a4e369a23fc45d08fd3a2e6d18e898d3239b673687fc9b4b0ce409d83631b4a372a743cdcd0ee5)) (q (ReplayFast.packedGroup 6 0x68a0cdc19b09b606921bac30505fe0dd44724e278086008226bc4d70a69386628485349bd30d448184d9d83ca078c12847898082120a216c041008a11f2202c551001a158c097867d1c0d0dd61ba8789084a0bfc4358867132a0d448044375a09641142618789084a119417f82eb10ca21a44358867132a251c50b81cd02aa1a243da87b70f7237643c687b11c3a1a6434d86650ad640bc25081390fb204247048481141a1a8471a8667085a0cdc2c49031080a0e3c50541b187123fc20c4c0271db606c426f8185031606240258497023e0dd438a4789a09641142608425060a0bfc175836920a223946ce8a0b089a16a4713853b0d0e1a243dc87bb142e1ec46f48fdf0fc238641bf81090cca120c277851f0da61e245064d9d85fe069c18288e5201e41441b6904b208a130421282eb1b3a28342848f2f1c5d36762668d9d02121f644a34e2f834e403c284844b1a06069c8078947030a06ac060806501e1389e260844d1c4e38ba828c36d2096411426082ff142a1b5c50b850b0d4214dc3db872b1b9a251c0c281a10d7a413e1388beaa0970db4825504d89920562825c5ff08491e467818a0a88130f9c30184090f2210b2820c4cb0a3640fc32e8cfd2081412632e90478afa19f281ecdfb207a381a822c2ff1425410e28f8482a08319f42c1847ca07f381c6fd80ff207b010c097503b89de13c41985009839a4022722c6991c8a10b2804d009206140e61f98020a06f10dc21a84af09fe071280fc4cd1b39189e31381dca0130d3406d90090382407c25084f1206b00ec01f847ca063408c8185033840e0a22818c0cf1a6f408c0e181c1029634da80fd0232012036c0a581c101d6064404480209fb3034406b80208f57022403e802089bb38dc1284425884a40c480f82ff05d636e40898946884b0bfc80f8a10880f130c29b4405888e142c26185211a06056401383bd00d20f0c3d484dd08b6101c20285e50f5610947ec503185fe407c18288e4a05f0734804502d89fa106a815c19303813f3e09d8fcea0530ec406c8432a04f002c1574ff181263fc2812cbf5173a0af45ea4ef39de60c5a811c18f029206fa791c5071e453c460c78f10a0431a6473686c0a03f0bfc1b6867f203b19c4605501b8b5e01cc3e9c7050fa540663db8154a02f063c2814e718cca39c27acc4bb1eb1405625d8e6ea0270ee42345011832a0aba807c13b132940360898b9c9e3b052c78e500b81b6070248ec4bb098a2472804c34d200f036c0e1500589a20f82721c5231c853a063378e80a007061476d50018bd23ffe35386bc9d033a042344ffd8ab617e27fdc6710fe13fe627388029fef097c1408ff58d5a1b4a7f9c5ef0d793fc62de83dc9df319c477c4fed9fda3fcc7f88c749fe709841368b669fe3099c5b54fed98623fb46164fef84c209bc643426984d232927f6c26316b53fae0208fe98b0a07f22cac4c10b2924a626c85368b2b12ec26489288b2716542c984b29fb73f6c6054fe78b0207f27f2cdb11b453f8e3448a709fc31a244834fdf89921ec470e869b092a05627eec5ef19e534861c08d209fb72fd415f8bd49ed312ec33785111ed13f6608f80b50de93f5e0c3851903413f562608f9a8f7b14343de4fbd8a1a3ef43e14fd382221f627e8c1870341371e6fa81569a5f34bc74b41378e56371a099c137001604ca7e7c1130fb13f3633786989f97144c7de8d049f9319bc35d4fc7815200827e2c08500410fa63e283e88f17038421c43418f161da41a04fc38baa35926d6c1130a2636b27e0cdd51f7f34940aa4fbd8f6e1cac3de4dad9b5a05527ddc65d0d01188e31184309f730df42814fb78cde39227dac61d08613ece25881c49f6316047d7c03d03f93eb634486988b7716d42dd85669f57081c1264fa98f561e0c1c147458bb2159a313c7850e89188e31386230acd3e9e2bf839a9f4b06140d64f1f876a12ca690c50f1a423c7c23447918f22203a727c4691c9e1a527d1c5771a223e862aa867c9f3f16f41f04f9d897619bc6d94f9b9a4a14da7ccc65b0cf93e5e3d886989f2b1abc3694f93872211f27c8c4ad07c13e3e1d484309f1b1edc78ac72b1b9a3c527c5c51f1c1211f4332837f1c413e2627084089f0f200c6fc85389f0b0f9c3894f83893e12c40bc4f81896205ea7bfc4ff08413c8e791846c9efb033c0e24f2d87d63cb27bdc621086d3de604781769eef023c0bf4f758a5e12b425186d3036a140a7b9c13903553dc62c38d5a9edf05140bf4f6d8b9e17e27b5c37f0cca37ea7b4ce8108d93d9e01f839a9ecb36c435b4f478c3e1b4a1e7c4c70cca120c1bf83cf1e8e0f227b1c78f0e5d3d6e3448f5a9ec3004c0974def80b637ba7afc2f302b23d7624a86989eb7180c2164f599d2e19cc7404f5789ca1b1a7aac25b06613d4e4058dcd1dfd3d462648f509b8b1a8428c866f1b8a397a7a8c2f31dc93d3e350868908593d360c981c49e9715dc6888f498aaa19ea7a3c4930d26056a7a2c6a91e871a243634ed78cca3b5a7a0c3ef08393cfe3448e349e7b15f42fb4f3b87da140a79cc0930b7a03cc07883dd007e3cde04f80be9b33034c6cc4f3581be10d2694c519022634a472f4f3381be03c2798c13b030a06aa797cd470f6a14da796c62108693cae283866f1a0a3ca669784689e4f143429b81850f6a351c0d54f259bb6) (ReplayFast.packedGroup 6 0x3d0a85dc2a51c1938fe28c8e3ea17312ec3904fcb82363f2a6f1c6a1067a378a81cc437086a0ec481c50b7839238926bac45d1ae907be22083a303dd42d66a385270d4e372c0c6848b0e253a2e25784a11f3d0ed63448e8a80b301641e883b48e4339bc2728720a167071c0a2817f1bc23932857ccc716ea100c6604b6586f20dec2ab854f099a2d9284dccc719e60b146285091868e0dba847c5570a9e2bb42e2504d811e170a7dac80b1b9a1ada204c43f08113b9e19b836e9a17132c28d8dfa97530df41bd80df08652dde1bc837d1dcd2da61bc837b0aae153c2688b6587b20f6c04985c096770de42b0854f099e11f46fd812b0cf92cd66d886b8964f1ad42814aa38cde2a8a584cba1178a0adc5d44acd8b5220923d9cb27159a1ecc615822916690f7e1bc837b09aa0f7a581c33f15f71b1c577c49503590c8e191850295db0de41bd8aeb812213541ed4ad596d22ddc1328b64959f0df41bd8fb4959b2c9c59d8c35042e318255ec26f19252ae617c904c81a7034c1f98432954714447b2846c9543146c23e47d588f20e72360c4bd0fa91ae635c84d90d8119262f5864893fb1364272873e8f07194436e474385d215f416f865d0cf5193684384f509e613a424d90a121522aa46c78aa5065e0a94326854f06f21d0c16a847d0cf51d0e3268379001e42a48508aa91b1e13cc27a9087154a0cbc1518aa309d2126c1748dfb151e04c2326caa92142028c854864d1546421c552836f2122423c13d82071b1e13cc27a832f054a0a8c2ea81e7216a42ba326d0a915420ad43268ab913ce17ec56790a9214214ac29483f7082e2bfc5758573006207743a187831a160e0c22189fc95732a8485490a115522a8c32685d5014612a424d865315da2bbc55c841707b22af45754ab98bfa15f46ca82e88c9b42848548aa90baa19343298aff159a2c0c254849b07b22af457d464da152279c55c8b090c9a2c0c3228afe959b15fc84d4abd877e277255cc9e70c7a2bfa554cae915aa2b8a552c3471b1d2a8e843836d15812a868438aa1159a2aa45524aa1a166421c551836d15722a8455e50b3a10e42cc554c36d155142d627a84f30066038c14780a30042097c151832ea167091457950b18aee17121cfc03f0afe0e7a857c257049a165c1038567004215dc01d82e89f5701f47d54b0d8c3618542b34adb8a5a14bc1ad8ada956f2adc586846715f50f8e168832e83bf077c1f1509b882e17f2550c22915412aa65548abc95572aac84d50ad83ce097c2ae802095ab098456a50ab801a02fa854cb0715d209bc56a50a7807a4022852c57b15eb00f40fc4adb95b62bd2851c18d1db5427e2bd909ea1432abc56a826d15d1427e1259097806e07e2849c655048b091484b4ae5811e076a56bc07315a31c143a145f98aa617e2555cad1155608a456b4ad18456424a563c597154d2aee2cd820e9553084455c821304562aec84b8ac6954f194c6b94aa395522a8c567822d154d2a8e119822715452aa65728ad104522aa284ec16903b508362ab820d0041426e5678aa704622bba84cc597041d42260c38e5a937326fc1c089b895b74224296852f15b32684529833f146d2b365668ae5159e085456c4acda1322b341138adaa133086c1098ad0a12f165c84ac057041d424e11b8aa2954b2a9456c8aa7042e2b3a552caa5042608745514aa5954a08a45664adda1264254566822b15b9425610f821315ad424e5678aef04322b62848c27901ce0932847c24f0c9a0a42846c209049d4226297908921170cf419d899ea11314b42978a45067226ba843c52d0a521b8283ec04d20f9080e6aa8202a10b18ec2c485aea107013c83e4201809e0802840c33d13d541fe6aa82008c9b1644295852d0b9e1934317507d8b1a0812784c04f1e1141ee0c2850d033941e63818754a0eb08142d787af0e9d2bce83a8af315ca08ac56850778586315283ad07515de08bc5675075844e08d456b470985c211e416f40b9805e0e0c38480b8a0e716042fe50719a9e0e6c01c8256a0df1e143834a97869a2a5a836c4d303aa388a805c3a3088210ba454c8ab1152008254bc1cd20152a3e0e9836e8c3318645458441152d2a1e2258a86951310fc2218a88950f11142268a868c3310f42238a8e875f18641d78430a0d7147c1f585f30722106a1e9c4af07a605e2834c4bf088214d2833c0fd014e0082832c4bf0a7533362678087025205e264ac50d1bbe14da60fcb6b186209cc6524c1b999e32543208ccc97e7307c5f986411835210e01e80be907b210c2d4883ca0c703a420e4e458d12391261fc0e5051125d64ba85ab12752cc64a185a91275275e4eb85a913a12c9e598822b043e08dc5934b31987e08c410c8b30987f30fc5945061990a313c1308ca2a0bf313c5c0826d1945417601a8096a0b70ba407f82b2a0b3002400b8130a0af001c0098130a0ab21c44398e40a0a7086410f8c30a0a3006c00780bea0973274624826f19ad411601b90098b0207e2797c1c9037d3b364e685ab142932e62c281f6996f31345bf826d19410c2e212830a98770dd41854b6f84c209941318c3b196e3ec45b740818102008261fc22518492f0626085ab1d9a14da5dec01702692e865de8bc1187e0b1c5d04bc1858a0b0c5e04bbd99722ef41648c3a9c6b16040fb4e2f807604d20d2c517016e))) (q (q (ReplayFast.packedGroup 6 0x2dc0d051bd86ba1b9a69ec5151a7946c673581a0a2fb46c41ae917d237714c4370517da2f646c472785ff22f946c633882ef0a2a0d748d88531098246de29b87b90f623e5c34c51b18ce20bbc28a835d2326256c0c291b121c2240c24f84b1236e1ccc4029116a373030414751b7833e042468351938bfe393a8bdc67105de45ec8c98362a36b0d7487051b1830a04ec2648e84a3271dd42439192a03b1a1c3634e4f9c9e19fc80e8a10a34b0cdc3634e4f9c9e19fc3378f2b0a12130429b87b71b9a4692287c4490a1d44264a9910912b93aae25d86731d5544366fa8ab8a147044c4724e4fa36228448d8867f05de19c47278a6d236629bc851910d0c8a305a8d9c6d514e146c633791af8cfe302a755c1851d5546b634f86c6a3570bbc17c88e4a3530ce41b151a78c9e3e528d2cc1707fa1ae28d1c2f12335468619c8a0693e316a44f847a38702467a287c50f070216a43d1519f8976143c234519d85ee27923d1c4c50f453e5e34390e087970f2c03281769c9f0cf434490fb06c6121c7cb87749c4314547f94d0f85de063419c8d0f090e369a687c339031a0bbc6878da723261dd268dc4bb1c9d1e8e23487a31a5a346c3f58e20a33716ac34b51998672379c743836287eb17741fa51978d66140a851c2ef2145465619e8f1aa3271ec47ae519186fe0f1a3e2c5a70f8937263378fb4881737242055187a30e102a32fc65f0da5361e2658d869af30dec6bc518f8bc21ae28c6c2f314113a3e0ad85a31d1d462e265903522bd3dae3d8877b0d3a3dac1e34edb85f21324344833d1db5441688287eaa147428c87b51898c4219528c3c37f230b199468551838b7a19528c0c5750b7d45fe30f828ca2471454891517d867a29d2881c1df009a365a70dc33914811fa688183628e3b14542f783631b4e1dcc2728e1a8d8f39cc369418999fa0cca0acc2f9027613242938689067a1a843638f43101a203c3f4871d0e7a1a646cd81590cde06221d9c3b30b4145ee28a91069e87351c6ec8f42a0ff41fc37f517987ce057438984891b8545de2a891758ac619f27d0c5491f4145ce17c8da4a2e3310465a82bd178545be2a785610cf945b62ce820e8bf315242fc516b8aae15843478b30964f15842ae837d164d45a62a785570b7d459e04880f29ee301147b851658a96154c2e041fb808207ea76dc6990fd2351c6ec8f571db5458e0208fe6a0b7416c17051618cb219f42a4868ea2bf132c6c38f1315410eb61d68d74a2bb175412f515b84ae16ec8a9515994820cfc53a515781ae081c14651558906454e12b824d0b2e34428a8c90105f6278a4f8c5ab13e1453e14e82e0a29b18c42d589d6a29703fc16682aea29303fc1975147897639828a2c65b0d69450e1038250a283152c2ad867c9ffb3ff48234fb58d423ed289fc54b0ab619ea89ecffd22613ed67da8f1aa277126c28146ad8a5a352405185030d5a097a89cc57d0afe120a89bc49f0da53ff62a68ffca26b0eb41f051338ce24472898c57d0cf5422e344908aa25f188479a512d8b5a143c1c08e46a25702a414851299a46379a893c66f0ce22842892c7650631448e3538ff29e8b0cfc7a2512185fe0dba88fc68914ed447626085370f721ec470e8f5ea237224444a8020a2330ea406943f99b9a34b428a84bb0cde11a41fc90dc9e53111c1c08f290a693fd62c2867c9edb15f47b68ff50be9271629686af138a0cc288bc5ef0d7130862f78c20945f19bc3388a2e9e1f3c3c70343f987f21ada787c4cd1e1d44560f182dea227168c1f0511183e60ba2887cea71c3e101a886c67121ee442e7368696a21319bc86d508b82763a0a64cc339148926de8458c99136d441e1b18da70ee61394882cdcd1ccd440e74386b8a2033a1c1b250ff8d3e1b4a87ec4d11b9d428e74383669ba30cf46e88d471bb2428a87dc33d1b4e13946e950f98d7a3e2626c8f889ba30be46e84fc589a20ea41ec83e100723f1287bc67121eb17a435c50a3867a3d0e7a184e51db5345619c813b214634546cd50f39a8e37640d784e51e8543c626482f90d3543be3448a52943719c43378a1a96630dec22f84b292eb25d42d68b309e03133c0918f009c8f12ec72350ed9ae615d42fc50eb8546439a874c54b0aa61712873c143020d3e0624f8f80a1cb194c7d88256a1c7327c6548467176d345e24e8d16a11f0cf419d899687bf024484783de99330ce464c50e186aa39cc7ca50df89aa05e40bd8095060d437622b850f0df120e641f8841004101e641c8835004101de09590d8800301dc00080788d2f1a5c242869ca1b7143c25d85a90702391e723869c954712ec55150d986063de286bc2e905be1974159484d9092213401050d5828e020c0bc50d3812a0c0c0bb502b86a640aa868c689067a36f2668c62119a1433e28a83811d0143360e181c1094213c429f50cb8676257a864d0c7093a14fa863c0df0c5a10da862c53f093a128421984ff0379430e2d585a911b9326619d89ae9837326460d50c18a2a40027fbc0a91fed1f6e33a87da841b07941064619950e1862544c445151142fe2ea9072a0ef0b1c83b43d3893a0f4a134c26104d13cae25b8f2a81f3116c07c4db7830a36da3eac5830fa93cbe0a28f2e9087028c421491d899224723cfc5250f3d42de0a290b69543132c5504feb85ba3faa85ec6a90676) (ReplayFast.packedGroup 6 0x145452f47f58e66201439587730e521d9428c81850f930ce4353831906ca099435e43d387a61f2436a895e8f931e942698e2307a617ec4aa895d0bd2301a1e9c7a509a6388c0ac87a509a6242c25d866f030a36cc08485110fea1b5453290d913d20bdc8968a5d0f9202442d183d307b627e61bf8e468feb19bc25d8db3021211942fd90d90fea05dc0488087073219bc5fd8a6313be0bdc4fc4bfb8bde2fec60782f7070227723fad0d90cde144423284d305d61fd40488d1707b640141bf85a31c8d305e2f780b716b11fd62e38c17183a1fd42fd8c20982f171c89e8c07180a304e2f787f492171e942698e23121524766038b5704e62f52485c5ff236617fc3d284d314be29bc2f4853f0fbe13b4224843f1216295a3f4c6f70ebd1e963d28dd10f4a4654407873d10161cac19e891d0bfe23140c285190fd12476288866f21a11e963d285ff0daa38fc3d287f38daa241a3eec72b1b9a068435c80b31ddd1e963d2835d0dbe1f7478185ff123a22ec4ae813b1e062564288866f12a60be42d48e470d3a1fcc6c88d9b0782304a3eec5ff030a1f7460b82f91b4a396c51f4f4b802606623eec5ff182e0be40c2813b1b4e0cdc72d851d1e061f74711849f1f2a18045378a570b5243245338443052e192a60bc5ff1e064004480890511f623fc33785a90886304e60b8f4b1825400628e90c89de70ce488e47a58f4a17fc4838e3f92be0be409d8e3f14e1357e1ae86de8fcb17ac35c47a58f4a1f944aa47a58daa1f946af85ff12ba17a4779899109da1e943ef843f12ad3bce17c910912b13b6e3b98ded852e0d9a6e1c38f0ffe40d421680469abf22ec3f2c1850bfe1f946af8e5b14bd357e3f288fc9a1f37b40d647e58daa1f923f4c1af0342030405980ee8fcb1fa42f487e505f217fc28c8185120219bc35c88030e621e4c0d0919f07fe1f7a3f4c7e505f224123f2c5ff0fd21b540c28e5b14de17a43f289910fbe13b421f890b8f4a299a3f2c7df0892295a3efc5fb18291f7609d85190fba1f7c3f28d470e563644484cd9b00ca441a3f4c6d50fd1236608e8d5f05411fa62ff8519120a17a43f48d0f121619bc86d84bb0d72408448487fb1006200424a8d470e621ec4883869d012616ac46c4d0fa3523a1c80047e9920a17a42ff8519030a240425d866f0fd21ae481083370ff6200c343849102ba1cc43c98f950c5a06848cf860111fe0ffc6e14abf9de6372a518c6251f2925967538df31bd51e463da8d0f0f2d056655f879102b246544078df9142625362608bd282b31e4455f896502b2134c7118a0c90db14448a34159957e17fc0ac866f1b6e3b6c45c415990da056447747918f222afc5188a330a1647044a65107830a06846fecdfd035528c63c88965157e28a483685ff11ea28c417c813b1c7e253255fc79106ba2afc3704e6d8b5a1a5a545c38901220f7252ac389099a35e403f83da93f329542d485eb0d2e39b435c49ed8a22379a3fac7f5151616b44fc47f58b5616a44f647918fea441c3c8917d140e1a9c50991271c9145f68d08a07031a45cc4728a13099e13042858bd30e6a1ed43db91a91a8e1cac1758d27128d45ee0848fbca23b1a9c88086ba9a4f06140d6819f0272349a883c6af0fea25941ae8791223a1994506912710d6219c28f90e1093e1a2c3468dfb072218942b391070dcd44763c887f506ba284c260850b17a643843db87b90d0e1cac3d8869905d60be44728e491f021394084819f128d1e463c885ff224d3e8e6b58502880b00742024bf98722342a3c8c7f512ca1e441db8a0d0a3a1b5450a85a917f20be44728bfd89a614fa5fcc6d506ba2fe4836830897f32ff47d18bf88f231fd44b287911419441e2f890df87da09742ef4d0f89b614da3facabf05de0d743388f5d1a1e0cdc3fa8dab21be2902783c67f09fa13bc7cc83911e0d36ae3438a41098236ac5e950dfa35a39227b4c4fd09de38141c48f991e0f15f420d48798d3e39223facabf06ba1fd431886e68feb0bbc55f867106ba21e426287f5236a127c25886870d321fac3f9872b1bf22f4c68381091bd6256a5e9c50b0a6d1fd643c84c505de2afc338835d06122ff48da86870d161a6433e87f50afa16143bc8bfb17a609bc1b3487992ca0bbc55f86711a1e45ec1ae8879220e438426a84b1095a1a1c34590df02123da4783867f14de2ff4183816b1f3d3c1e70283891e0d441e8838a5890f325941778abf0ce2343c8bd835d06122ff48b7867f228221e4266838921c212b43458f079e0e0f6243cc51f0ce2296447d887921c2142c88e849f1c8204247c9517b94760d7453091078982142c8db501d8d720d9c32086969ebb19c417783630eea1ec4727910709b6369a727c4871eb9192614b8648957f19c42ff91ae92cb464c4b28515157e252c26085370f6e3734891901c957f14542938185157e4074353917b098214dc3da87b70e56373472781a0a2f7464c4b28a12a03b45f44b28a069c9f145438983fb0d7925964b2835d1c9e17fc3704965a2fa464c8e182ef06ba1454338917b1a1e0cdc4b284c10a6e39243dc869f0f62407434c4d8988fa362470351c3a32645f428b81850ce245ec70d84c10a6e1edc3958dcd03421ae42008c02a38306145098de3142d45f68e0917d128d47068be85151c9e06142ff8a13098214dc3db872b237f)) (q (ReplayFast.packedGroup 6 0x48c1ed84a91af234041f78d268d3b2f4c287c7b70e561ef21fcc0f514921a7407a8fbf07f23ca433789f921b6143c52849f98cde134c28a809114a217a47308d17222627e2730c4bb0cde39824fccd1702ee0f6c17589f8a1b703d45234e6182122cd47304f299e5203d452650cf81a203c268dd1a30fd6373487b43f98d3a3efc28a8f2901ea1b548778a4d0cde12ec1fc8a470702433c68d82eb0b4616b44ed808f04aa03c4079809f050e436c8728654a1b71ce405f43f9897619bc877852712a2061486d87eb07f21a8452950db81221a6434a82eb0b4639442579004a1a70bc47724f298bfe1a7607a8a4f0d3a03d47df8a49098225445e98f290f6e34b428584c109aa434c0848e6114993ca6260850b149a19bc7948a469bfb01741074ac59e0200823e4c57f0afa37ea34ecf9d01ea1a7456282eb149e06ae0c281ab01ea13045e987b50f6e1ee46a3872b0f6223e43e484cf011e3de40bf8109027237f483d4f7382121ef2562c69d1f3a03d452781ab01ea13045e987b50f6e1ee46a3872b0f6223e43e4808f141214640c286710342393c6fe47c98a32061418387c9012239447b98dfe8f93282433889db1cda291a34ec0f5149e1b847ce869d05d62b147df812b0f913efe0d58fbe958b03d45628a488d3b3e7407a8a4f09822f4c3dc877b0f6206ac07a88f91492133c03b812b13b6434c52384470b5a1a7434d86650922464424050d38f6e1cac3da8d470a3206140488dff02f23dce0608f72a1a300ec09850c9a30215d477741ab9f3a061472d80f5149a17fc0d550018afe17da0d5c1ab01ea293a7b1ce6b07723d8c7c44e6b8a3239aa7e6d01f05b63812735c5ef077239ac35e41ab9f3a061428681550f6e1cac700813b0f6a351c0d580c101dd2b162608bd30f6e06142938a370d4e2b127dfc0f511f13e7607a89509f2f3efc7eb4eef8aa617da766cecd0d2d3ade04780f29cdb0bc47364dbb9e3636ec4364e81900637e44a64e479fb203aa71fc55f0bed31ce2d4869695ab178456a826b04e231ca6f5c393083936ae33787f09a4f0e2420e4c21811203aa3fec7fd10151cfe285873e982f142c8874c0f89763f325f6c66f0a1d24262698e228feb1b0c3d2c35d0dc11cf60ca90ea8e73023409381768def3adc1dcc517237d0e5e19c8c9481eb0d741dc80f50d861b820acc5110cde379a07ac3b90e7a29d439e8739077205643d2818501ea042409583179f3a29b207ac7a50e7a1ce41dc8159056a0d7407a890902b20ad41dc87390e7a1e9407a8185062e29b41cb835d1f2d0e5e33784bb0a323a0434c902106fe1fac2f0872b034202cc201841f14c10c5e0ac82b507721ce439e87a501ea2234445835d099e0c5c0ac835d0cf243841aa8f811c820b3c12e832a862f381c8708355072e40ea07ac14d1c36290407a82eb05ee05dc04789e481eb061435387f51bd603d428c81a1005a0c5c8cc875f0cde1bda3d2c73d0772256a39ec73907720d7437083b906ba1cf43d28fbd0212242428587a5030a13045e987b70e5606840598fbd02121cf40ac87c10ef21ee43d883b906ba0d9c5f690e10d0e3e0434c869b060619bc4f185ad22ce295a5f6c109098205641ae84cf21c21a1c7c08699060619942408d4b12cb09b45ea47e981ee1fa23d2c15909822f4c3db8d2d0a161e94084812b228e25623d2c73d07720d743d2890985d61f267c090e08f4b1cf42608bd30f821de41dc815906ba0d9c8708f8106060a4c49c473d82b21f241dc894f1f7a042439e8a3f0cde1e9417b90d913b11e962608bd30f6e373428586bb0d3e1f043bc835d06c636ac8d2473d82b21f2439e82f700ee276239ec7c9129e3ef4084850b09822f4c3db87c10ef21ee43d88dcd07720d741b183370e7a19946d591ad0d751cf62678e0709de1b1c3438f83011e1a6c04889d90b5a28e22d3c5a71e191ce61dc815906ba1e9439e81851212240c53a82f9027613246d28e5b12ca369c5208a6d02120cdc8708687093e187c28c8185072e1ce48dc81aa8e731cdc39c872b0f62068434c80b70cca38245304397893e2234445825b04ba390433c8e09090229841cb857f017e305a484c73d0a3206141dc84c117a63ef43e487b50f6e1ee40848d470e561ec40d0890911ee241c6078d3f0166061407980ef0126030447d81af06be2fb406f844111fd303e1ae90e1093e1a1c34c86650cde24047048bfb816e23f2484c51909822f4c3db872b0f7238743da8d470276242239ec3b912b622ec39e87a512be13045e987b90276387417c815b1d4e04241dc84c117a61f043bc87b90f621edc6e6878d06ba438424f86870d321a6c332866f12b23824240837f06ce08dc49c89550bde34f42238f3912a51cf639e88ba958b14643958dcd03421af41fd8401158a1be255fc679101f0e44241480d8cee198a3e4c4c117a61f043bc87b71b9a1ed43b2850b031a1f2218bc1850d4e1fd46f580f50a3246a48cc87710cce1d94150831681eb03d407b8abe8f4b0ee48de473d85f236944a743d382123f7a1dcc1590a4e1e9426983d30d124654405880d101e1cac69687b10e7a303c5fd845709761444337914708d21a5434c810905d60bdc0bd8139092e24e41dc90d312a52fee2698689232a202c395880f0e7a2fec607c6a1067a146469382eb1ba52fee2ff89589217) (ReplayFast.packedGroup 6 0xa32715c1431c55342619e81850d42374c24a8da6985b30b46848ce50c66339a616cce919da18fc6784269985a3fbc1348c74985b30c46288265185936c63378eff1b6221b2911c1910379488600582b2a43f0d241594ef59dea2f0a7c7cf8f05760b1461e4f8f98820afc65a4ef59dea332a309c6131f1d487603d809102ca3c7a756c5131d5934360e38d0ca2fb14648be51f1a3e20ee27abc36d17d51a6e26081850a1a14dc3db87b90e561ec434d4e198bde2e0a691cd231c313cfe0888fc083031a9c0c04f3b89823cfa792c6650e4934c679d856680a7072c26991dd00a606fa247c4c11e4a42f2242c771091e1cd46ec84851ead020e0a380831a61486e34482f91ba53ece7d986d2a4330be472c52178e560ee290acdf90f85484e6e691caa42317cc2b3520f8ffe3c4a8afc51b0ffe457a284c43d1c3214243da4fa981b607121b9c3731f512a2e5ff8a8b17ed48361a3825ea41744e42418e07082e13347b35209973a302c1638bf6a40f15e41ce520587fa0f041c1444f8c6a109c227520397fe0c4c5f351fd9ade083c02f84b287af0f5c8fe4cbd97aa2fac1098be085930b245d28c55058230f2164c2c9177e0afc5e442c985920af465e46578cae0a82900c3590c5a038481b51ff83a63a728fec5790b8947ee0c781bc9f3b024426a851f0712407c7ce83db024635e405d8f408b07160c7b351f985aa33f286ac007002604d486a51f781fa06628facb69111947ce0f181e5060a09328f8c4e50d79346e3388d1a8a1f130428751ef89823c9a71dc1d3012238ea4c8c1cf132136be6d78d86a29b15b41e1800120de0e0a692cd251ba936a626085a90a6636a434a405382fe05ec029803520cd288e231845d0269275e8a689d70b5a288a8f6c145205d07ee16e81fa97af012c012c02500e509ce1398bd6a25744ac12f4151898e124c0a883cc88ff133c23f4dc3899a370a8f5c5db04bd47a665e8c55056e332a687c1ed17a91f5e350833d030a343c1b284950fad479e26482f90d31479628c872b1b9a375471e8de6a3c71ca43fd8dd51dfe38f60848e3ca3c334146918efea3ab17542e88330983f015c11e809697bb30bc621821f184d2e8e5d182c1188d09ce1398c1f04da2e0a139c27304de2daa5ebcc5123aa307a5cdcbdd1736119c5eb50c58b3a3c7a284c5230a123e1261dc0fd025d1be661d83088853122421486f881bb037486281cf09da13c421984af0379477e31091aca3bb05140e581c29d273a4c0c790b2a3b7143429b51d982120f3e0a983cea32f063419c81ae8a73142c29c4c998a164642185c30b061126de64c89b6a18b073c8625129896e465a86ac4d521a93e2e2628f8a9ebf13247af4de38a16378a800d00108392c0e285912917a51aa60c68dd91a8e1aa458151d7867a29c2494c653083d10be3da842f02ba1fb2403c3551f29192622286488faf201c3b847778b0a1a0a247c33d0ee21ddc3eb8dd91bf224a424751d584e22d6a8e9c6750fc947462bd91cf808207f270fce1f02ad47362ea85f6901f3fa440781fca3971a8435e51c988c6118415751c78c5a46b2058c25b0161444617f9110982f130c60b51c580ca03b28e1cfd901d947062bc8654a31b1dd46f64f43a31a23e24fec2ef05f223d23c8c9fd027613043448f430f2146e68748654812b0c0c04a4f0d8186181c78645998b321a3a8dbd099052146d61f780b09f73117c7dc519b85ee466a8d7ccf319160994654511583d244528d6c0df1dd546a609d8ab8a34b0be447b51a38d4e142c5e9919f9a461af28ccc3391eb9465e2838468a327118c23082b2a3231a9c8bec5eb0d7938e61778e389a6743843704095812a34ca77cc2f31df13bae1f584349ceb117429583eb075e45f2738c52b1ce91f461c9847c8a77407c70281091ce10f4e26085a90a7611343dc83d31dd51e562d783830efe1f4239dc66f0d29135e1f58f8e885f1cec6a387950f6a135c217517da0d6465a716c5670d6638b21e5c3a9079516c62d883dca2eb0bec4ef450f8a1a143c29a4f9b8a1a3e6c83d473986061ce2715c4a7028e38aa697cd2f1a0937967068de49eab35ac7aa80208d371a6c34a82c7033d451e08987bca27b003400e812ea25b340405f4d5b9c0e120c2668d4e939f0e4c24148db8afe356a178c9cf11b60bc447349cf85e60bec4e7511d85f2240a3eac0430fa9444e14b8364a21f1cd41b2453b889a14ea884c76f0e9d420619c90809e2711f47898e06a20f194414850eb8d0e1b4a872c04103e9436e17782f705f2235239ec1210e793efe19e895e9f3b13540948dc29ef739547034f2985de284a64cc33d193138f63328d869c03087483e4df58a2638f40898df495170d7c5f549f98752431a3eec1e903ce0caa1fcc2f91b4a28e21e5c0df1ef506ae7ce83f91f7e41b40d580f50796293a248c10921b10f2e0c2866f0a22341479587b706fe1f720d5c0f51f7e29341fc906d01ea293c1e580f507f227e47ce8a47098a14640c28bd303561edc183872b011e380407943cb81ea0fe483689f9148e147c26780770256381c23e837f149e199426280f517a61ee41e585ad13b50f2e3bd87b1098a1a5c34a82eb09220f2a4fcd01f025204ac7028a8b13f215dc8ba4e618a560fac83583af0d66140c68bd0291ad527e6267851f08ba407c1c480911ed2)))) (q (q (q (ReplayFast.packedGroup 6 0x14640248a6f022612f406c8a7317a61edc3958d2d1b9a3a6c0cd8ebf0d7a02cc1bf85e10806107c531413d809604f40ab41ef8cde3c8a06cc95d039224140248a6f022619bc72f87a71a5a1bf43f58ab914a21b640248a6f12ba07244828e5f0f4220043378de281a7036c81890350ffe03aa024c1c9120a132402484cb12ba224444a80d314c6388c0ec81cf14a226b436f82f91b4a04ec0c28a431d0a2854357818502760be46d383370992036439687b11c3a46a40848aa11b0e0e4433286770c4a43ac8f340d98a3614640d0819f016604245508d870722199433b86250da61a1c720902107da347a069c95d009214641fb85ef016e17ec06980d58e5e1ccc3c788050d7a1ae4270918681a7257405b83f70a360ee40cd8185021226b45508d87039e26442c18b588093257428c81c9120a29cc26180490a3e298c5e987b70e5637342f791f0816b0ee42728e208093012453181c9120a29cc2618bd30f6e1e346e680b514860354069895d0a32169a069c95d039224141e48a15024a04b42618bd30f6a37645318891112a111c21e8a5b14d613341d480d31cf601fc81480d907b6373c1f890391a6a0e3430085911e9e159c85d8a7681ab25740e4890514e60f2450a804914c6130c5e987b91c3a1ec40f78e0708fa199433b867901aa111c21e8a5b14d60ea42dd89e705f61a5c7278e8e8b770ea444888950126373c2d185bb0d2a0fc4311911e81ab0dfc0e4890514e6130c5e987b71b9a1e3406a45a78bde02dc87c41ef8392241453984c317a6133452d804914c6111c3db8dcd0f1a07bc332911687931464088913283df120c1bf80d594c617bc69e40b5839224144ae84c317a61ee43bd87b71b9a1cac3da85210a32224c44781870d4e37547eb8eff0d7a0424085810f016a1994333866d07f6100420185e51c0e1c4c266848914b60f1c1e480690b4d01260e4890514e625740248a1502223aec0e4890502aa2572024c04907d629ac1f683ef09fe13f41f281c9120a29cc261895d112222545e987b50f6e057439580d5135a3aa419b8ec3203e1b7452d81ef0c021b4c24f8f931c813b0e7b9895c81ab0724482895d14e6130c5e987b70e56224444a8ec3021203546ea8a4306923c5a761c1c9120a29cc2618bd30f6a057480f86dd0dce296c1a881cd201603040e040d5825a39ec78e80d5038928c62808fa880930724482895d14e6130c5e987b91c3a1ec43db872b1d860ad422e85191462139434f8e9b0d421a9c0d081090216043c53b8a43203e14b43738a5b0a063b4c1ae8193032a065c4f389ad06ea04ec7938ea90132012488d839303e202248aa40499126223c02486ed0ed60d0a518c1c9120a257453984c317a61edc6e6872b1d86146435d86bd0cca178485b81091c0e120c36e86e7093e0e445188a431f023f5a518c891112a0d2c85d8a30a16f257428c81c9120a29cc2618bd30f6e373435e85e10e56066c7c0c0b308413b0e0e4890514e6130c4ae8a1502222f4c75dc7b70e563a6c73c4ab985f2393c55c4ead825a370a6f1c72514ed357e084819a833b144c089819c9a0f06146f141c98392357c6834e93830a0cf40d087291a8e37647d284951e313486262866f1a41341e34d8a7320da298c0e48a7714a21a846838e6b12b90236046817c9d23395480f4d0792ba06140c389ad216e290a52ac5310db91a6e29886dd03931a6c0a28d0714a2072485b83510db206fc5218a7309e23a0452a4d0d8f860bdc7484d079a0e290c686869a9a0f25747618a730a1a1a6c0a2818709821f0c3db872b1bee042468384cf14de3ab450a81c721b2279c17b8ebb1929341e4ae8ec314e614343e187b70e5637dc08484c10d36224444a835d028a071c6838e9302f20bac0438c95066e40c2761c69b028a134c0e58ec30a7d29564ae85191dfe39a4332866f1f022852273c6a708ae19bc273880313d91a6e4d6869b14e62954528917b83aa03d252ac69b0db229ca34dc9ad0d3629543c34eb38272393c175817a94ab25740c28891069e13044a687b50f6e05746e68eb3142a39bc3388ffb1cf229bc35c8a4309c23e54300862d14d607bc52d8f9d14a93ace4ae834f129a1edc6e6850d1d661b4c277869f0d7619943378f8188fe29ba759c301247625343dc877b098218b453581d31c7643640bb8a5b13ce019475947158e2a04723c3c5310dcd1a6e4d6923714de25748bd849f09621a1c3c38a5103a625747c0817906020c140488a1513ce296c2d6869a8f0f13044ae81850f861edc3dc872b0f621e1c91c86990cca48ec7049234a47745ec4ae523985d60bbc0be812b142948de26086870962127c337894d1e461ee408487b1181e0bac7c0817d03a61e1c52852358772298a3c3c091011e296c4f382f70f0d48ce047817ca057036c8154d278bc2177a52ac5ef14c50e2e1c584ff09e2407c6938f9d01fa30ec05d8a551cf50e2e27f84f1071602f420e4053828a014a0fdc58503f548c61ac80e10da613f42808439095e0712917c5110cde392a916d1c919fa198428140cf819e09f4811522b9a9637ea914cd490baa362c12f522784ae09540f882071ea9377e6ef81549ddf04246c3499b8ce2266a5f2c1e903ce0cd2038c7850e0e01c24cdc66f1335099e1338bd096ab1524777426797ca099c5aa5225a27e3cf27f7c1e503ce) (ReplayFast.packedGroup 6 0xc56446850901b20c54188800f003e006c00a879f105a20e436c851b099614a422f801f00362c9c0cc81d10a7d20b63cf837911122a84685881382121994428479f862a220442686a70cde1e7c4098eff0ff637647ad86d910591e7e23285610a9e19ec33786a70976142418a88810aba155c844879f0db218bc42286031c8a053c7858c2303a220ba3cfc79f0db22112426c51108ca15842a783150cf61424440884d0db219bc0eb88810aba155c31788450c06308a426c66f0d4e158426984570a520c442ae81871dfe37cc3fd8dd91eb61b6435a88af22d614740a28b50905317dc20d450990a6213418a88811f26217c286818709820de46d587f1129a20a433287b70e5614240cf88270212410a42fc1550f6e14344528acd10bd2296395818706f20684059841f0bc237347ff485f8a1a1edc3958e771b9a1ed426083110a460de42ae801b0d4e1fc46d58fd71baa199435e88ab0166042424084cd114a0e8c23d885f06ea097c1388ad504d62b7c348814f0f512b3628687b70e56061c8df45099b9a1cac28681870d4e3f5c28486bd08062bda426cf9310a60c5436b8acd113a003c00f801b002a3b2c4264acda3da0c52429c853111922a61a88f2e90a71b6c18a482b8cde22ca1efc4ef0da50c5618a887707be22a44158f93030e1f0c28687b70e56067c0848acd15da214a566c379090227b633287f09057003c00f801b002a01e44468aed105522b633782be90571b5441548a989aa1344266888d10a7003c00f801b002a01e43e187b70e56208476c88889057214c45b92191055214e1bc837b09a20f6c6de806505f2486476a8d15116a214c28d899087bf0c5443b800f003e006c00a88a900f21304007801f003600540c387c30a1a1ed43db8d470e56067c08488ad1cde3b64410886b07be3b4404a884d0272372a456c50d030e1f0c3db872b033e04246e680d91112407c860887e915347d418a4841838e051442043e787ce22b2428c5191baa1ccc4028de6909f16a443d484186b2401a313c1c7200d0c5631383150dcd20f633788888c4f0c548b4887711020de4007801f01b2311c42084651542342c09782dd05b60ad4313883d10260be466246278c4e0be48b98cc317ee110c0e7884e8c4f061c1bc8acd189e331466f8b010a3200c42b982f71be6189c1c3484181b245a42b0854f0cf621044288825159a20a422188a890a321442d48db9114d21468b98db910a2073c6024841907a204c42082f90cde442c4f64c478ac2153c623867b1e2d37ce353852307ce37ca78bc87b088616a444488a98cde33da235c52920150c5643b8881062a21ec7c9800f003e006c00a86d508d63c5c6de906d188e22bc454833b245d36f628c8dbc9e2f1584188855d0d6a14a41bc814d1fd214745bb8b510ca6073c273cc01180a0efc601446b8daa139c263846b243245cc2ff81cf10a5139e36a851707ce1a9c0c385231b7a0754269888f188e14fc2788f1709ce22d278bc3e70a4642f440590dd1bae21426dec379105a0cec3448f171b7a4614414446ba43222d428b838108d53fa65329219104d0c5618a887a972b061c1dc431591022234220831106f2157400d825f0d4e142c5ca8c831fd21b8418a835919a5405e1ac80db051d2e562918cdd15fa328464186e104c6099430f8b7f19ce1af467486530ff6339438983c308562d040718b949677147c59d500b828a3fe6269916a9fe702cc7eb4edd839e17fa5d1caa11fd6342a5d0c53103b50afe35d8dcd1db90af615e8ba105760afc5d14f8f9f1e47a27f4c18d030e20ba450c1d911413ee6007801f003600544264f93801e007c00d801500f13e360ed80f49f03133c23e4f778a5e064c7dc41ef898204240f74e17898207ba623c51b16752c262678e16857b2e8458482b9057a311a307c4b91cdd1836376876a8a8b18342a2860e8e9b1324179874c9ee7485c3db4f539aa6380a5e0c50d178212543ec43e982aa04447c643a587460e941f4473b897216a439d4f179e3619bc7a94e658256399274fceaf1d3d3b0e2628ee49d7f2cac10e8c289d770d342cdc1cd0a5e036c8158a97205e3aec27d8191094212c48fe85530b36097c1474ebb839a036c8158a9705120a440c88ede9d1f079c0f280db069a0a22742c1cf2055085610a8c969ceb04ec87d4e2789fe106a70bc12b0901383e0a281c71c2d37ce7fc90c09bc73c0c74e4dd7828a036c0de4dcf8076383c0984db985f21e3a6d2c42d1fd136160f281e3049d35666ac90c48d8306143604d3588c6405a68fc65d23f131966f9815698bb375c14740838122394404181770286389a5e7c1d31eed2d66632822b18b92d4e28f8e7496a3006c00f81991f7129de2aa85c48c4732e431181f48e9b061409d8e848e1f031c387874c94e71c0c0374a6f807e3612535c5791ecd01d60a9802700e9298e0ba916c80e3012c0158571078201c49024a5b899e37ea528c54d19f9290e5f3826517d5285628f862293cf15ec7d749ad8432162c02790748d07156c341495d91262faa482d1410bf9225644a8b5304c22d4244ac26d04c62f3a449cb5704c62f9a448c55b0bf9223e0ea81aa8f1f044c6dc47899a961202397c0c10dfb02cc8e24623808a1e222f2c08f01d516ee28c8ff28b4f044c75f458383b606aa270c1cd205503660e4890512ba)) (q (ReplayFast.packedGroup 6 0x3b5c35d4aed8d5e0ce434f8aed15df39e45204aed89de3ac256fc6af06721d344a74acf8d9e2ffa564c6cf197d2ae680085fa938b1dcc1b248b7894214fa45acaef1e3122ce1a98f7c916322c431b8643162122c6589863d161d22ae230845d0cf5229e2ba85d50ca617da451c5d50bf922861388b0488bf079c230845f0baa16042b3489f843e3c2244ac5cf1e7922060db81da90ff3554700487b894612641f04877809601ca439c4992275113e1fe844e90df1634841886ba212182a42fc65310be09cc84f80ec90bf09f4427c84f10be2e0c1328b6690bf213c1388263190d213e6528b6b04d631d23ccc2f713110c96175817c858b3bd483b8ba5058a2f22191c3250645113e30983c10f021e64227483d81fe04c2133c89504cd20e66ed8f4e8f4719bc3d1448d87860e12242c33d090910a62468428905707346f4482980564532413c4b7164d17960e985e48b4f12f42d348258996457a309c57124090e1e2b9838687e30fc43094811806e307a1facba9001d02be05783f4901f2b3c00747f98c0a3c323f6c4c51ed51f4629191788f1f147c4074735832e271238bc0931f3d1bc603e8e5c85e3436c17846838a36462a1c3c031070d191e0c6850b221d18ce0a28ccd2061183602082d703e9089e28f87d0842b089c10a8bdd0436088c61a42278c1a2d64113822f18c118366138c25046a30aa10ac213043208522fac52f0a06129c0df45578a961a0a0fbc1f703ea152c004825e8a1f2d2c5a782bb169111ae5f9846b0c6e18ec60c446b97e218cc5f743e78cde26fa1e6c54d1df507264ac890114220c2c09981111785047608e81550f6a351c6f881c913510dc63169230823b24040c3850d1106221c1b889a906721cd41b187c30f6a1edc6a3872b1b96465c6fb81a1027e050404c802d0de21c5c177811c86e30dc44208a7086e3143424741c98d4e0dc40e489010c4e0d648dd41c98d4e0dc4526850b09862f4c3db872b12b2061c0e481a086e3036c4428889069a073454b859b12b240c40c1808901d639ac05e8a5e862b0d6431680e124621b2c7d941c982aa14343db87c10ef2373435386bd05f209c41b340699d5226a2024c1cf2199005673c8a10801f3e4c00a800f009206143e187b70e5614340d080b300d237340e483b910fd07261bc8b3b083e22242f088ae82bb0a4c686406b860648ca034c1a7174206aa024c00f10ee3e4c0248069166220843c7888880d300547c98519001e0124034818506f22a8468581090cca067c39687b11c3a2ae44104069834e3e344514049911a0054447800f802a3e4c440800f009201a40ae818503a607248b7886b0f861edc39583791a5e39e43508e9b00d622d20e4d16f0a4622dc43785190d4242e433888b11b462b2459d87fb07ce1c4a0aec049060201a4007888d113a3cec0e98ee680d3012441c834b105e012436b8f9300d20054440916f06f221ac0e48d2f088a2224287806b899e1fe2034c00f1119012644080151f26003c0248821111a04ec264889d0f861edc3da8dd923de14340c285230d121a847a78429084e2bf43d440499f26003c034806b0dae0122034c00f1f2601a4035c83d0b2a20844448b27111901a631885570a9e01a45b285be80d301a42668b7680d3220400a8f93001e213c23586c306ba0c542fa888d088a1f0c3dc877b0f6a13040c2864702ba351c291837110f6208440883a3079a04ec39f87a90fda01ac034834308b6030c30646478f861ee470e87b51a8e14342608371092a1a448f78fa5068620844088d031d4e0314061876b004e042c37645f588d617d4440800f109e22342228cf68beb220441c8f93001e213c44686650696130422287c30f721eec3d887e10d2a1a1c7ca86010bd6191a235c00f0c621b72007c83906f215842a7800f03b20d1c439400f801e1b6c5b4400f86f2342c4448f931102003c33781d71815003e1bc8d0b001e007c098846b104a2bb4453811303b22e7a235c3791a1617d423586db0cde22ac2aec55d0a9e217a235c37906ba0df42ae854f08d6209c28e86db1051209e00783791a16007c0988827022622845cf446b86f2342c36d88b322d216a423545f586f2342c2fa888906f20e040ec8c108beb0fdc2ae854f03b21b6c2fa882b22d2395a439c67b0cfa2d44550464b8cde1a5a235c44319ed01e62d582950c95005618a8873002a227a00dcaa105b6342a00acfb908d640ac56f80150d5e308a00ac821113a0be42648379001e007c00d801500f236e439291851111308e29e8f7696630be44104adf83a221da235cfb90a5e05142358ff9113f2b7c446446b9f7211ac56f83571b3e2232235cfb9028a2b7c29783150aba153c44f84d3166241542354adf9f722b7c270883885bb37ec16e847c979f0b44169848296ef0de41bd83d896a30b6c1b74b2986f2003c00f812f22de1202593c1131e452b7e56f8fb88c4f05143134adf90722b7c8dd4b018d423eda576c66f114d2b7e2988ad586ae064c8708acd89623ea2457c66f0d7122961828bce8e4b1a24744872490bf17dc5bb4853855e398a426c20f052106be0c281ae908b08d41178b2890730c5443947c78f8e1eda417c301151d1e7e2338bc6862b0c547c945098a1a3a3218ac881062a1e7c284482d85f62f023cfc4450a1a130429a87b71b9a4642284c50901b1) (ReplayFast.packedGroup 6 0x37f22a1cb5f0515150638687110e821dbc0ee85410a86182a60ccc8304c23282608cbd517ff2f9c1308bea97e70dec1be8431001d2fc612490a497d3324c5ba8271198d2f761518d6697b745644d54bad81462eb25e1c0a901dd2ef6051920c9777310463d826119252ed662d826118bd2db61bd8433001d2d8e377876a96bf18840078b0c963700648554b1799522e1c1318c8a962b2c5410f821d16352c5658a823716c52ba658b8b5f044a2db2571c59705212abe5748ae304c62aba5d9c017001602fa09ac00d003a04d25d4cba9014624725d8c0a321592eae00790308b37166c06d8c209753290c5d58ba917e12eb601980be9757290c5f44ba984c22f6a5d0c0e1001d2e7e1318bb317760aec5da4b77806e08f40fa4b6996d22eb463e82c118ed2da65b48bb1057231e25b4c2c705762eaa5b2cda51bf52d3e2868b4e96b3002c0828d8296a316742c98214969f3f540d04b4b80122ef25a4c0a31b292cc601a812e964f16147d74a7b806e07d24eec37504ad26d62a48f48932f0b6465c468d869617043a4868d1f2924ce2bd85c08c5318a43468806922f04ac0bb48ef83a6021c0bb4663854a198a116c8ef045a08cc61a48ef992e08a462146478c8e2622454c50b2182112c7c34647834e24e44f289d9030a22a4353894d0fe236ac3da87b713c61d943958fd71baa23bc06c891713b60ce4323831984c60c6248bcecb0dae27a2477c94d0f7238743bd8665098226d44ef8e050a3e277423f8b1311ad22a647788a913c923be4e689d91272262428c8e690ff637647a289e90db246644ed48a9939a13043388b0313b120660ec85fe902b146488647478a221a8417c86891dc11aee18182e28d5704cc41e82e08bc70bdc49c45339a023652046c3030119124e28c8f148913342c69c8d86884734fc4ed43cf80de1d1c83e43c7854e198a1d2c04d03be0f140138d96813b19e47034015874a027435586bb12661a7c00a89971e7e1d344d540158a022a5c00a43a58db2005204ec6ab11ca24cc35d80150d5602741d2811314210e961d286d91f822c9a1d2cdb111dd027648b8a7b0d561aec1e788f3098226d4475809d1ed223a204ec6ab0d7624cc53d88f3098226d44758819102a14840c385190a0213f434f84ef0a6616a422687b50f6e1ee43958dcd0ef6379c35e866d0cce17842f18ff308460dfc1e3849309120e8c38988ed074a0c5404e91ef11950f3e53d89330d76036428c81550f6e37340c3872b1baa04246f387b91c3a1dec45484cd09de0f3c5054b2791e2422451643cf889a0f3c1e94b13889a47641e94b11830e14648d88efe95df132c81e4acfa4062fd2564c1e503ce0a2a53dc6d70029265e73c890290f3001c7b046ab92661aec00a8a7b10f213bc36c86ab1592265c1f44ac994da046c6d8487990f229ee49986bb122e061c28c86ab0d3e13bc724894d0f6e1cac0cf810907d2449a4dac44b1a46430248bc9170029265e28c8109136a375248bc6d9142522a65879018802b24cc35d80151152282428c86ab09de39a485c88030e62375408483e9149922a649986bb030e146400a869f122e265c454819f136b1ccc4028e68932f245c49986bb002a1aac27785191cd242e440187311cee375448a81090fb5245e00a8a089153044473c891682d305a47c746bb802a1aec3578a368d771aec3578a068d7724cc28c86ab0d5e140434f84ef10f2265c45486d9136a19c40c286bb10061cc43c98e9714f639541f4499790f21464357869f0ce21aec40188011b221ec44cb81111ebd265e36c890c82d305a416449339266256c36c801512a124ce4a388798ce221e208bc2f3022e19cc5e247e98af215dc6fd450994362f220b9c61f01b1005628080150a121b3c0e38f04802b1abc00a86570d9e142400a87e91266265434f8185142639243e1912702e61eda499c015128d1fa600a86cd19b21a7c36a8cd3128e146406c86350c7a440435e45098fd21abc00a8501140e284c4a388e502aa061c3da87b71a8e1cac6f88509132a28441ac8fa909422c3a3f4c6af002a0d748d58309159246844ca81cf0391195e6bb91a1132d183e07b802d0fd2195a0b9c4cf161d005649980150d561a7c27782ef1eba19c41b187731b9a399c288851915922b3c0b481731b12183a567c35d002a0bbc1848ac892ff39340bc4933802a2b3a428c6711cce200c4008d910f623d7a3edc4cb1b11183e49981cb1c9225fa1f4c4cf1b11005619b86ab0a021a7c277860f07d200540e48f05125a19c472490b910a226ac4d4810909a636220e4c35d061246ac5fb401586ba1aac1f4869f03920054588830923562bba00ac7db0ce2005408d8850802b00545364b118d5613bc2678d8902d20bbc577c671199619f47fa857d157b310455e8cc6839307540e44aed8daa03620e4c6ab07d2183c27781c909963624084867110a2073c49641c9a3560d74184867f039219d466547db92b61f6c4ac4adf82723f4a1f4c6af066e183c4cf86af129e2b7c47b851915da199457783e914812bbe56f86af11ee0bb41ae8309039e2fda576c6af06ba2b7c47b82ed061219c46654adf8d5e140434f8145037e072c577460f8d5e0ce44a781850d5613bc56f88f715da28e43078a3f099e36240c285190d3e04240cf8733100a399a587c5190d3e13bc3958dcd033e))) (q (q (ReplayFast.packedGroup 6 0x344c0a58d0900421ffc2154d0983ca079c1444c159aa617da5efc06714d92f062698ec50a7d1ce686c81210606023c39c8a5717573ccc0788b9d801e3f62291c5231f092b7e56f8a3e8f173f2c50346fb96be0df43c5800e8c0f19948c746058c0a181c37d4a9f8ca246da548c11b214505fe0a3807b02fd19d608d867494af07940f1824c88db3f942364a3f83260d4c7d446758cea124a4d9c49f096201aa093c6a71fa209c435e408d824e02324c7c51d1df9247e007802086e30d7456a41c386b22eac1ac837101c212c40e14901973a30042338c0a86af0d5c7054885847e218e1ac829090c30d64147435786ae12c47a642e597be2fbc1128b20803b004c0a18f1e801b07a4006801d03c604c417248518c5a003c31247df8882247a397c29d0dd709ac18d43bd87ca18b479a406986c201a436a89010ece0ef417c8c14877b01a474283bd0ecd189e28c811110a10ef654f890080d324043b389b30c4e29b4034859506c21f7c1a981931f52128409c84af0f861ee43d88fe321e238746cd87b70e561ed429083b902ba137c4f187a9077a1c5c52b462793661a3c56a811c86c3036439786eb06c2189c70a89a88c4f1a3c44743618dd61d9c397868f111e2f0451f81d509a621844d481451082036c31383f51fc606f419b84f1031e3ac41b082eb110a42ca1b0c3610ee21dd46ec87b1217a38c4548486183aa0a644c7886310c23b1a5e0c68f111e26a404781d509a6051406d8d391ede06f40758303031e38ba375c72f17821a3c375811c97832f040c28a6d1ee61f0a37bc6f71bd926ce34781db0d1e06ac4d4472f920203643b3868f13661cbc36f4c1594e234244d44a9f947e48645384a6786aa18b486384ad1f291cbe5338e85135204ec0c2851905f237b43b887730eea351c3958e1d1e6206843978d9a94cf28fc8b989a9145b073c1ac80db219926ce34786e68fbf1a3c08eca3f023a29b23b3c68f1499183e39587670c1d1e5e28c91911d0e37b2347c9590f2e297c3ef868f23fe295c2238c5d20c91a3e4d9868e94030c044f8c347151d1a3e3ef879714be28b434784250602280421287df06021f7c3cb8de301b2171c33f8a5f0bd227c42fd912719f51a3e3ef868f212228b60eb8a6c94032a7c5168d1b1401284609388ee93671b6c536468f8d1e47b43ef468f8f2e26cc52f868f147d1f7e50886db14221e5c3ef81d901b2305453380df19a603bc05f8d9914ad30560ec8a5f087e17ec2f78c148fbf28440ec879701b2297c22485e90fbd26ce0c2818713652846508895898bb23643db4a11920229b40aa87b70f2e236452f47d982121f6227ec4fd09fe0cba46ccdcd0e5602d245bc2eb1f591e5e3cb8c5d1ad2236428e89a9116e38923cbcc5d1ad214745fe8959120231746b48a110db23f8c09d8f0314ae364c53881850d421e5c4f183372241236646c8a3e9b7b03047984d918c72328a6c1c4d303ae388a6bbc6db01b12846480874d1421236662e851d11b2134c0eb853e91b3317446c86d914e1236662e8d691c46128481788d9120135a60ec8c5c9a0f0dac64e4c5d87ee2f060348a6c91b3422c4d4406992b2019e03380690239222627784fd083920be14080ec80d3019c03486d70ed34854401882e80d3019c03491ed0ed1221e048904c80d301a408e806680d3019c0348901110705543db8dcd105f14348c880d880d31b5c0338a5f120201a43b491df001e3a3c0e6903101b6334a3b4c9a91d9629c2034c337069a01a2307cdcd0301047608e8a4c80cf25640338a3e8683181c302866d0cce0d02058c0bb07de065c06880b080cf019c30786eb9c1e26a2371c5f124211a6e17783668c1f019c3078531149a1a6c870849f09621a1c26087c30f723ef43d881091c722844035815d13c51a6e6838a708c93444c06c460f8c1e019a21cc439001d183e3078a710f861edc6e686d70d3629c41a5882f224e1f92307c6a11e7639e419b882f14210c5619b860f033d019e52f88d91202019c51f853112b229340aa87bb0fc21bac0c983531f5212c43b480d90dc60c547058a670c0219223b4c4b11dda1b82375ca4d0a62076c07a89a88857036c07680c381763b02033ca3f120213842618bd30f7238743d887b71b9a1cac4ac888906ba26a409d8ea91e4e03042158a7106861b5c3b480d900ce17ac3de86b90212199462e40678276130c79380c11106221c4f191511da62f040ad8a57021e042c0338d1d0dd6030c533442b935204ec26189591e4e03040c28bd30f6e37343da8dd90a1614843508d6901b23cb45338f4f084e10ac57e87129ad31a848be895898bb18a468a8347217644443128c5c9ab3073489048d992b224041e48a108c1f060c7d44181830e060428c8eff1baa3f5c74c860e81ef03dc46c468f8d4e39aa2cecd590b3a1a3a69fc07d228512262658ffd0f92122269cc4d3039605140bc4d238a3a39c268ac1e703d235a2681c1e303ce09a266cc1e903c60b22669c0f1006603ba64bcb6d0f5603c263ec621206d31e662a8ca904da2e1a63bc45d206a44b260ccc19189931d632c868e98c305d490e4a778a9a29da623c1d3060a3de2621c28304a930d685382ff1f6130ae10f8c22984f001c00880be984b01342c5901a984735447844c21893a127c2d04b6d86fa2db260fc26319091d0611f860b8b2e) (ReplayFast.packedGroup 6 0x1fe2202ca5722b5035628a80d486f31f747aa408386f2020a1fcc5191d250ef62558e2a875b15bc4d643878afa2412198c43b1a41033e0f380ce861f07646f140fb81f617fa178c2f9119903ee71280fa83f719741f440fb891603ec0fd81cf05e2368490c899e85e329148b989ae83f703ec0fd83bd11ed07ee245890681f703ec245833103f6073c17884c905f21c943328d0b06fe1a846d08519061e102c4d2430f89920be439286651b0e04b46858379024a36844248fd90d42486c19b851b099602c47028d99134601b44c487ab040e470c14880b30c02357c4058f4e85e307ec1788a65135e06142f78e0e85e30be428d84cb0a5211746de8e4523be003c44c89af030a04ec1788815066e04245508d87203e19dc52e8b0d00da27a41968d31061e08245878db705210cb60ca8d6b1fb2081c148430f8a5234c46b085b30ca90bc60c2851906c6369c3b98775090e125439587b11b5e1a620fdc1cf120e368446640fb891603ec0e7832d03f6189c17886890d42423c6e942f1943245cc4ce41fb865a07ec33885c504a6368472c88ce84a7243c19c88d283f70c3c47a40fb839e0eb408480fb0ce2239480783f9102903ee24581cf065a0eb40848253066e0d74184833101f60e1c24982f10fd61a5c2d18ccb0612132c294845d1f4211e48b08ff107ba07ec8fe80e701d2085414888df0c9e42ba1d6d0410916073c19683310a36132c2028b290a52361c3ed866522c21ac42e28337070e0bc46e1832f032e06546b58d791fb20eb403f900500be441a1c3c4c90c4e1c9450b42f191f61314392890681c30d4c07040fb8916073c07d82f0865b0bbc17c89fd061f368446542f186ba0c248d5835b136e32fa07dc35d0662132c594851b080a164c1fb86310a62119407d83b7203e0e2470281b105e20c3c0fd8c411986330422a832d070d164e5a985011a4503ee0e780fa844f109c43740fba3560cc4245835d044e0424129833701f5094e28c83630b8a1dc43b986711bb21cac78d819f030a267207dd0410612146c2658405165214a422e86251a162bbc5fc8043032a03ec19786b10d6616745af8593052207f40738f8f16a2094c4e646258a36132c23c8f07065e13fc61d90350839089e1ae91ab0916361c33285c5066e361c7839041044e0cba2e2c3630ee21dcc3ba8d471bb2124c3d88f1b1c9e3e9440442278996089c28d8405165235ac6c391611f422a841c884cb044e4104184852908ba1e3c7d59171139a47f42dfc5c5042915760cb83ef1c59122e36a8330887f0bbc4ca433183aa0cc21fcc18513290ef671790bc86630d7436f80d9039e10fc1fc85190662061c35391e3119a23f424590b5077a23fa198c33111ed10fe1fc81cf05f20cc428c855d0b7e061c353917323c647943b98367134a4304400843f0b52191431d89a30fa227e44d345bf8a32132417c851b0996267c0c2813b1b4e20544388a3b066e04242f48d87013a199433b90f520422004343843f1eda168c4288c2c8abb189c2ae9173132915763138a0687f303640e7833107f223dc466829713890fe62ae85bf07f2268a2dfc2f90b5210fc8c6455d85f2407c70281090cca124c76d443f8f623f7c71e869686630d7436f81cf087e157406c86af06aa299c19881830b7e333c47e45bf86aa1abc533833109fe060c007851901b2146c26582f9099216fc09d88150212361c04e86650cee189437b887c8c4b18a435786251bae159c343825d1a4e40822dfc0d9039e34e44d2455d9c8a157406c86af0c520d545338d1f0b7e1d3435783551a3e299c3f688ff11f616a4221829719591fb60c282f9027620540848d870cca31f46f6474d8a36132c46689a713460be42d4844307461fb48c6443f9caa282c06c835d061246ac0c2874d11ca23f4684810914ce361c47f8ffd087d1d3606c81850e9a04ec50688150212361c5338ffd087e283a684c67105de14640cf84930e661dcc3f588052039282e72a84cb0a36101459486af1a460d7406c91ab0612282c47f8d0919860e2c22188fa941706143a6813b141e2054084901f1986110c5054e578d2e190435c4e55839e2654466862785f219c4313811109ca124c40a87eb1c9d0cc628d845d0a52140c05783309c8b19e45fc4e2f9bb2478a684d0411c29034e06d8d0901a538960ea85fe999f17a4707443f8bd210fc6674d1fa03e381468f87dd07160cba70ac6af06aa0cba6dec12d044d31f63b98dcd0fc903860708c7c9b6f1cdc6de4da18a32061419e8db70d4219946c381091b41383e28c80b701aa0ee26d7c6651dde067a4e2c33923ca2712691c51b08ba0fac6919029032a030c6f58d6a9abf14643958dcd1abe36ba6f0cf1112fd148e0e381451bc21f9c267812b08fe25fc1678f108917351c291848b1b95203e30f835515921a2c314880f0d5e147c37190df0caa1fa4720497f828a071c6f0897e8df7153c2b086fa9c17187c80b4df39c261b4a6f8c49f0962366c7d4480991a604444ce44e38cca2022205c5ef016e39ac2dd84e3081537a609482269bcf0cac80883309bb742ec6ebc851100d375670688509a631acc698438f871e12026cdc4f103063dea6ccce09016239ea6b4c1c71bad34e646c8eda8fef38dc3fb438d871a1202409d01f1026381268dca451e7e285a0a5c51f01b602c41a98b6d1e9a)) (q (ReplayFast.packedGroup 6 0x1edc6e6885510b222bc38a4299899e04ac28f8e091366027433b848b1f29007e0ac87c30f6a007c3db8dcd0e561d943fa8299140e195c0c04299803e05643e187c10ef21ee43d887b71b9a13043fa82ef1bba1a6c19b89b7002a38e430786871e8e036200fc29902b21f0c3db872b0f6a14340a5801f030a0684059843f067a43cc0608697811e03b2307c6711cad10fe0ac87c30f6e1cac286801f030a06840598fbd02120a643dc87b11b9a13040a580fb06ba10fc50b90e1093e1a1c047860f05d61a6433291271c1202d4506443f803e05643e187c10ef21a6c3db872b0a1a06140d08dcd0ce209c435c401f82b213043fa843f003e3b944ca401f82b21f0c3e087790fea10fc1b183370f721ec43db872b0a1a130407d835d135e0054870849f0d0e1a2c34c86651336366c70a8be5055e33f42408e09003e1a2c3148015176638dc6f3825d0ace15fc1394299853205643fa8697067a150e0ae8988863305744f4429982b21f0c2a187b90f62130407d835d0632036414c89e9139a2074870431982b20d7418c80fb0f8606ac34b83370f6e1cac2868185034202cc7de8109060e13040a586e121c218a430f849f0c1e039c03d884c8d2f1f0c3e087791bba0d8c17b89cc8c1f05f409c8f270c130304076431982b21f0c3e087790fea10fc1b1833706ba0c1c3dc87b10f6e1cac28684c1029603ec37090e10c522fdc24f84b10d0e1a2c36886990cca266c6cd8e15055e33f4009817d041e039c148415982b20fe4438431781ca0a3411f865482b31a5c43887750c1203ec0c2814b062e290419c86a70ee60d8c8ce808f0c1e29b4337831902b1183e19c814b08ca1b2409c8dcb0c1e1cda18bc0fb06ba4384258831711291dd607d8871030a1a5c0a58a750eea290419c83650ee71dc43b987650e5637340c0477581f60d7487084b10eea0c5e04789b30d92042418b477586ba03ec8708687233a0d9c3b987750e5637343d88c0f14da1b9c24f80fb101e02d4530418182b2060234bc6090d2e21c443e88ab0fa121f607d8e1b10f922ae07d835d1e52438424f84ad0d0e14645098eab0ce229b44078a61112a1c5c52c84c50bde408244ac29313c91a5e07d835d1e52052c4388a1310fa3aac338833914da0d9c52084cf0eea43843d884ad0d0e1a5c71c85a3098a296404883e090fb3d74509487181f61fd44d5486f81ea26aa3fac86f01f61fd2437c14b10de21043e187b70e560574286887113d2071c6b48e9521b121c650b8ebd1bb921be0a588410c11207e0c988b2903b1a1c71c47a581f61e9240ac0fb1481182607d8a74840b01342c6820522121822404c5ad15251fe66668ac48faf09841318bd51f622d5a37dc693194504763e187b70e5614346fb81091b9a03ec1ae81590fe204743328e528d4b147c23f45438f861f043bc8d0d0d36273228bce091a9d052e1ae80fb0296076c352414b8a2e052c37d80fb0296243428b911d1cb1052e28b86890d86149407d835d147e128409c84af0a8613043e1815d0f6e1ee439588d702961b9226fc6a122f9052e38b88fb01c223fc1d1849708ae137c03483b9029623f228bc5170fae150c3e187b70f8237343bc8ded1932469228bc1a70fae150c3e1815d0f6a1edc48387650e56036c1ac8d1301b2207c41088d711ee187c0c38b951c16145c43188fd04b21a9c3f8820708560c6c3328241047a453a3ebc0fb06ba2b5448347d181f646f237dc50d091e23da352c1ab119907260ed81c88b4b0d740d38f8c8ad304b428f89ce8a8703ec481451781f60d748d58309119a00543738903098214343e187b70f721f0439587b10ef20d8c19b80db0c3e344c7d986d30556060c3438cb5033e1a6416088e484a7144c28b8a5e80a747745d0805281f7094c1fc80fa8923072c48442f18412150a07dc25305e21bec0ea851901f63b8c19d8799092210fa07dc0fb13510cee25d866f08d90bc612980fb00d23b8c6dc922f06760bc474288f686e7430c470425386ba1f4444783730fa21f5c129866f1b72144c47b80d9052e3bca129c6d5030a19bc0d38db90a26243c12986a702b23bcc18ccb110ff61d9418c43738fa245ec3e881850a4e1f5c3fc8a670daa12ec3378db3023236e4289845701f614a440e80d911fe17ac35c87fb10061cc43c981a108d202cc5fd837f07ee147420e841f09ee0f9427f83ed244a3d4c2fb87130ad21a943518297195e32c422185a506e51f463eb880910de1f4483681d50daa210440a486f90121f5c6dc8a2d1199202640486fb135d205633789a501b2265487a880310021e4c3d8886d2336042486c898890131f5c3fccdb9120d1f5e3eb80fb0daa0d823ebc0fb14e11f463e883f901f61f4475591b306c11f463eb87d08fdb19cc08d813317911f5e17780fb0d123d6403486fb13511f4607d87d10ce20ad433f87d70396302a3ebc0fb21720d8436a89c88fa30bbc15a80fb06ba04cc034811b0ce619fc1848bc48c67071c319474d97e640e2392c6251d911bee0e38bc0889f00ac227448d8ada123237bc2eb1f1d198e13e8ff68c4b0dec37d461d8602284230bc6b10cc5184e2be88aa8b8b193c44a45a78a26169a2cec02b0c25164e347896e892b133c6f4448b8c2e184430e800f0acd0fe63508519067a3c6c4058dcd0d7a0fe413887d6890f295c9134455818a) (ReplayFast.packedGroup 6 0x49c0e481af1206046c34783151116063c53080a5151e0bac0e98ee5098a3a7452c40a5899e074c052825309de13c419d8e371f5e2c9c421854d0312120219dce191d6e38d2052c369099e074c74e83631766029427784f106760c740518f8f2282483219dc26906760cca052cc2720a2117481a8f13017e35ac05280a315522eec134912d245a1f247cc86f686c72d6c5ba82b71fda0c745b8433b855e0ce62a68890831f06bc0e481271206222c08d868f1f3a063c1758ec314b1063e08d868f1676222c0e98299031d0c560d781c9024e240c059818f83a6459c75b818e85df050c3f3418f94b2063c4f24253899e38dc6d28a5a83af072448141d187d6345c7384127824e07260d782ef03a20c540eb8d8310321a3c129830f0db6072218ac8e510320c520ebc1851032405434741d183a2075c6c1833906761a3c33f86310bf60d162f5866f19e50cee33f86db0bf628bc7ee8a268673075c18ac11b0d1d074640c81d0857f17ac2f7892283a31a3c28981d1062a1b6c08d88171036232c47588f30bd61a84344866f097601b405b8bed057e102419b88e90b4616ac476902322323f1446a43158d1e074428986db1e060c5447988e90d421a2433784bb0b520afa18ac68f0cfe1fb20e8c1d12172232a177c31505dd0c6662882b719750c56447811885df0464712801f143619fc605801f0396266485c89be853302ec3f38143028e030a0d7c299146623d400f81af14390a6653a804705321a3c36d80d923a6200c3c98e968533206402341d783ae17fa0fdcd0717d507be26781fb1c0d07263508689067612ec3378109057e311c4eb41afa0da206418786db14521a3c5128bed146906b62d48f8a831f1314869415d911e23e20acc01f14110506338811109261fac38f8f5e827f007c51b411b8a32046c19d4127803e293a08ec67100d9046600f88f881f70da4649406d8a32392a023ca53003f011c07d801f029a1692023c06d003e0be43e187c10ef20d9c3db8dcd0e5614340238119024e267a08cc01f05f21f0c3e087791bda03643d2835d01f64384343849f0f861edc023801f05f223640d7880f134901b607d89ab008f046409f801f05f203ec0238ddf066e1e948de861f15921f0c3dc87b1003e0be46ef8337099205346dc806902820472023c01f05f2053407d815d06b2052c023888b111a061c6dc87970d4e01a406c8e6b01b6187c530886302b2147c4098a5900da2794103842b018620440c0c24102fb2dd4649826d188105661ac849f094228c4369413f86ba03ec51f84b11a65046600f814d01f60d740ac87a5039205f408c813f140d05f607d837082bb007c07d8815243229d20acc0fb1426189c00f413f803e14343e187b70e5637dc084814d1db201a426482f9192a3cfc90c83111a3627b409f414b8292063c7d4411d803e0be46ef83370f861edc395850d01f60d7408e8df10d8d050633286770cf21a6472488510d0e43fa023c35d14822b54023411d89de140408e8fa8827f03ec1ae86571ce60d6409f8fa9094212c41ef8e06827f13c428091371c0d047600f82f9094204e43ec8e0682331f0c3db872b0a1a007c17c8fd31bba044409c8314808f0d740ed886e803f052c08c808f02b21f0c3db872b0a1a007c7e880b30f6a351c0238609232d011e0ac801f008e1f0c3db8dcd0fea052c08e9123134904660ac801f0f861edc6e6872b0f6a1d940d68339030102d645480d8803f052c09f808f016a007c181804702b21f0c3db8dcd0e56143407d8119030a3ef40d08109016626cc8de80ed0282198c34f87ef109d050630f80ed0da6217c621413f808e05640ae89d882331fd4023899e816b056409f87c30f6a351c08c919701821edc395850d1fa202cc0a58697016904fe02381590a1a1fd409f848f133d04fe3fa89ae816b02d41fc80b5008e04fc17b908102b21f0c3da87b71b9a1cac3b2818113d504fe0ac80b509820e5c08cc04702b21fd44db8f3b148902d602381590a1a1fd408c82f7016904664c9848f131502d63fa804702b21f0c3e08779136e0d8a023c0fb0296007c0a0815906ba04647de8109008e26cc870404782b21f0c3db872b0a1a052c00f813f028204640c281a101663ef4084833d0e7a373444e8899016a299404791c303e2011c24a837f1e56475a08cc14101f6052c3fa801f027e0c440ac87c30f721ec43db8dcd0e561434260835d0f4a1b0c870868702fa212c4238345135202d43b58e17115e3f24795866f0f0204642b885e70d461a543e28382835f1f0c3dc87b10f6e373439580b5181e019a0bec12b136505063e8813f0296007c39e81590f861edc6e6872b01f60d740d6833d063243840d7849f09623ef417582f7021205f442d8857016a05044ef41af82b21f0c0d6813f067a0c640c287c10ef21edc6e6872b0a1a03ec1ae83670342438424f815d077209c44ef88af101e278a0d6c1590fea150a09fc13f02b21f0c3e087790c9104fe09f81590f861edc39587b51a8e14340a581ad030a06bc0d080c101661a5a0d6c1590f86007c09f87b71b9a1cac3fa814b01f60d744248f3b016a26bc4d2835521c20a644d981ef135105060588e4c827f05643e187c10ef21edc39587b51a8e14343fa836306ca1e640c281ad035e3ef40d0813f028200b404c827105ee007c15a81590f86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20626786c9011a020229ac43d0a69138635084e090831c643ea82e08233246c00f887502321c9408c853112362104372493583d23aba493c30106dd246e8f68118919736ac34748579ff6285a3efc34d20611a2e24f868b1b1118161b6825689c31f0c42b87b688b7116c22287de88b7249c226891a82b3036422288fe8233136422d801f0232056479f8a370aca2b7a08cc4d90231056622d815909b307341a680db1d1e136222dc93509c214c456a84e1126a181430f88cb02aa1ed43b284c301b6382c4318259027e061c3918b030d4e0c6c22d81090cca0a74186823b05cd24d627091ba9197138408c46058a621384373455d8cda199c30244e189c21572397cd4b179d157646589610aba25343db8d2d1cbe24d222dc50d0d4e05543db8dcd0d7a1ed43b284c30e4604247cb845b0cca061c39782e292c323dc465855d1b5624d634780d3839a0d3481780d3152d248e104827b1be524361038e7a921719e409682e8919729541a88d591d75227628c889c9133142c4654799899e226237bd11d149d189618286f6822f0fbc08b4565a3563d0a1b1c3630f310e5e11b839686e3105c1b8455d8aca1892196cac90659006600c855c8b370d342cd44898a361222484c01716b10076231801c844b08946124905962a2ba23edcbb518510e9611283a48bc7146c3ed43bb803e178a0a8c1550f7238743bd87b10f6e34b43da84c30a4211342d48e3102a20eea47acfed22ba09ca26ccb6d09b123ce089882d13d10eee22b81130b4e1ea41dd8156890b0cf424246bf8d7e293a476c935003e270a3b8c41514dd136e107821489b3334c69b44858ee212146a38dd909b6136457d478d8e56451a391cd2517a51afe00f895a88b32ee465584671965019e2f584590d723704033445b8a161c8a069c4f10942034a22cc5eb016e112c7b1437786ee116444e411f88b6047a2ddc5ef0a2a1afa29ac5ef016e146429a87b70f1a37347c485ba8b07069c2c146a58cca19bc3524137821204ac3de81370d1d1a96352868e91c3147c34745698cca19bc2b4868e871f13341c748df8bd60362465d19f129922ce62e894c871b13341c648af8a3e2afa456cb1302a638a46d448ab9d0232621c0c3810876303244ec6a7030e1c4a44cc167241d06360c68960912b26dc56c44bd830a04ec25e48918a22242a447c057012d2236917895890fb048487348718b52254a426c66f109912f625e8eb50226319202cc05902c1072600f894e829f115c28883b50cde11b43e281c9029e1fec40187a90f26404a437caa30d4e259a006c5510ac619ec006486b830a26c218ac3150f89216e13c87b290b32c845f7823117a1215e6e687c490ab0cfc4a7415d82ba2342426cb351cbd207609d81851be9206e00f8952902f007c4a347d1803e1f4240ac01f1f7d20461bf878d1b9a34f2407c01f12a91fde52989a112a21fd60c286a11cd629223f7c6a10d12441471c47ed81ea1fae00f892c8fb33734710446d897619bc288846c8fa7007c4af47bf803e22ea211c7bf0845102e28c840a8fa30cf4496459380d2164a3e2c5111f911f0621b8435093a13b429f43b58a2219bc25d83b48ef304ec2618f2685870b0c3bc47a58a92154c2fe448d805612323ccc61915262a6421d8a9c8f2f32045d7846719151e0682382c88ef333945a083c319b90d8e54383628eeb098c5bf4149829247ea3b9d14b1cc51d261a982908e3f2b4c573826d15591c565a68b7d08ce2e1a247c21b043e33120b8c171091e317a37bc05702ca298a284c5091946324c11c8b388927124c6188b390462328a363c1db180d1a8e6a88e008d3f0e246a1469b81d2301a34bd0e71c99198e2788e2682e3123c0b88c30804b0134012465792021a3a110cb6116ea088458c456189de35721bec4f11efd0dee2b0837d10a20dea324d05b05590b0e1618cdf078a2cfa161c3bf07822d0a15bd14b02f1085e10b8c3d05722e9210bc2b705862efa0b8c217167105860b881610965189e2bd87488c1f3c740e24609884a0bfc3c745a586521984159458d8cde1a3a2b8c5cd044d150e5858af908ce2ad2284c509168608cc6624509846e08d459e44dd84de33aa249c493165608dc6274493845608a45a1448f9d7e08a41098b3288732f541378c0686f70dec21c448b876e0e6a1cbc3c3072d11262c6886b20f910fe0f386b323d510ae02580c8881318f406c43f980ae08f455d43df8c8a308a1cbc02b0ada21dc3e99084817302641df83ff0ada02e21b8c57f1ecd0d9e0498ff10b7a13721b2c9512196253a1b1ca89151a112454a433b8cde164a18ac66f22150c2e2f489ba84a715342ad85f683af176c35a41c98d121a8445641af937226ea0d1c51310da1e9c3d087331002068c2728fc8831f134c0a28ee8825f04bc61d9148824f290c603411787da352490684fc814b2fac4b28b56808f02940238a1302820292023c14d008e076440c8133201a1a3a088c5d50f9217da023c159029a011c09981110d1e19fc18581168223053402381330222007c33f8508808f20647a88046823b007c4ed40a5814a0724509411b94f607d40208176814b075c0528127039206bc4458689023a0bac1828f5913ca1a3c0f684cf03120da408d8bdb189104760e9836f066e04720c4ccb90fee07d208dc4cf0a5e05148b58632814b) (ReplayFast.packedGroup 6 0xb41a3806681f30614286815680cf019c016853101f2056c28682eb00ca0564298836d0dba04dc8e3845b1805056e03f808b0dba003e3ee86af001e2f741bc4159898604ec393840681f3019c17f80f90b8e05647ab836d1646301411b837282b3061428684070ef21edc060872b02af0db46ff40f9801a00b40338a5501f20db47e681378bf60afc60340f98fba003c357852d001a0bac3bc8c170182042407c836d01d503e680f8bdd099a309c63b83791cc60b3c1c740c5898604ec70f8406811b0b4428b848080cf00b40068531068e345436e8067011a02d633b90ba811b34540078629068e023412d825d0ace19e40f9837b2221023600786af17ba18a422e903b0e6a1eac243808d051609340f98850811b081c11f8e7b00420ba46e18d1080cf14c436e800f0d5e02d412e80c51cc6019c7ca880d10a219e417182e10212352c09b82dc80cf127c72086790119003e00780df00cd031629886dd016a0a9412e825b0c52159c33c80f905d20424062851f072237ec09bc4b50d3903e6152862904ba159c33c81850a1a0b447e18051115e0e3424f84b51f2a2f4c31687b70c321cac65081a104e2339a062c5fb1b2a09ca05ac5310dba1abc5ee862908ba40ec1958735054a1cbc05a82890516035c06f88511216247a05ac5310dba14b422e8dfd051e1b4442891fd0cf212d417481091f3602cc7f6408da4560b82028c2d10f1100b607c808d005a25343db872b1fae14843da86a7113201441fd840115fa2272046c08d1d9602d40168ffb10ae283445486d701b102360468137016a00b408c894d0f6a1edc3dc872b0f6203143de81090ce214c48ff8a391cda311c323408d816a023209bc0b5005a28ec503894d0f6e373487b80d8816b02d44a687b51a8e0c0400681d31cca04e40ab40b5805a04dc07c86d7110602d447e4137805a03e43538ecb113217bc53240f9916600b451d40f7889617a429c87b70e5637343de86b90cca03da046c08d030a04da07bc10910221202028c119134900b607c80f7005a014426091db0f6a05640628e7f0dae2912028c0f901ee00b426091db0f721dec3d887b70e560034267815900a21ef406c8a39021211340d6415983a613048ed87b90f621ed46a3800d099e1a940958eb302af3e9419b892681f3023407bc00d005a133c03cc4c102b1014670291771f3900b6028802d00f2055a062c0f90dae286203cc08d0dae1f0c3da8d471e6206143db8dcd0e5637642868a451e9e477c51e842702a1014608c802d02ae233c36b8078805b03dc0aa87b91c3a1ed43b28d471bf23cfc0c381570c62130428685210d4e1fc47cb872306ee22643368667005a042c1e98ecb02763cc4135809906360784150875f0ec21bcc37a876f018a012c028804f0a8a179c0ad85470d221a4c2c743d3801a130407b872302121fc4332850d10263cfc08c8531096e0a744d1847b0c8e0dd4171899481ef130400684650d4e476c7fd87f10e4622643db86670e5603dc7eb415789c613843b487c30f7238743bd87b70e56003428f850d02ae28e41e980d882af1f0c3da8d471e62030409d87b91c3a1edc39584c1001a407c084907b0dfa055a271c76911ed138608c8769133d0f4e1e987bc81ef00b435387b50eca061c13580f706350f4e22685a907a6130445644b7830e14343e187b70e5606843da87650d4e1bac44c437b9f5639ea0accb0309c61c8a0a8c1a1239604f61388ca0826f281c47b87c702a903e63548a0680f3243c76588f6801b1a3c03c8fcb01f21a3c00684e10dae285a07cc0790d1e3f2c34780791a0a1edc39587bd01f21a3c68287b90f6200340848c47026e0bac3378ecc826f04240e981770122074c33f8109188e19bc2e389d7183903e63478079001a34143db878d11c901e6347800d1a5e04644ca400d801a04dc36b8a010d1e04f415a831100f203e209ec6d70d1e12dc08c850d140214dc3db8d2d00f2397c469407989c21a3a033c54f06f5003609b8a01026e1a3c3348d050f721ec400682eb05fe3f3c06c88d70b56192a006c0d9026e04f403c86690d1e34143db8d2d056a0c440a88e5f0d5e00343478d050f6e1cac410806682a334143dc8907112e226c0a84067830a1ef403381090b4d01e606c868f0cd61a3c68287b71a5a397c1a5868f1a0a1eec3f087b90f6212dc46b85ab0cde1a543438f950c0218b40ac80788cd723cc483466994021a3c08c88cd0226385a2d3c66503390a7e01b803505d106761a382e322220ba415282a303e20de47ec807d040e121c14882890b221d1209ec6c314a903e668287b91c3a1edc696872b0f6a351c0c284b7003e225c44d890702263aa409d88271e6206742d3813d068619ac01780990ed61d6c07c86ec826f0a7c36b8136853f19a4046878b0cd21a3c0468d050f6a37646a38185053e0c040e9836f066e22d4522429f9a0a1edc6968fb70d42397c48741378d1e19a409b8d2f140d04de33486e9011a03640e981190a6204dc6238e3b0c8e171c2d58c0482a3054414f46e9919619a434781851b5a23da334c68f0cde478214fcd050f7238743db8d2d0e561ed46a38185096e044c413813b1e6206742d3882d053d05462d4882702a21a4475c429f8cd2055c09e809917ae00bc37f87590dd203e614f80f89197232c046478b8f161a3a046c119133d)) (q (ReplayFast.packedGroup 6 0x3ec0ba83010422171c18780910dba13541e6834b03da1dcc0bb41ed87ea05d400e821103a603ec1808db50b8e0c3c04886dd0d1a15dc2bc86af069609cc26a83cd026a1fa434790d503da35ac1de82b7065d07b6139803b01b20a542f5845882eb05b407d8301003a08440e9817521ca29ec0fb81f51c6a3e0c01e876f068e03ac48282811f2a1b7418781ed194609c467541ed8422275c1c782a882eb0fd40b680fb060204d400e82110756028c0ba90a907a6024472684630c4a11f44eb81ed20a630a223ecc4f09ba328a1e9c1d304d50eae0b680fb060200740e9905f096e08440488d0f13ad0aa6108897482eb0fd40b680fb060204d40e98d8f01460f4c03d80871c9a35ac231869706520aa40ba8add121105d6048837102ea05ac180821107564254274854908fa1a0455b868e87a71ecc13c80f082db03ec180801d04221d7c5548fed04d2088c0b6849307570fd41808135003a084403d8625212a118c06185f882db084407d83010ebe00747f6826902da088e6b990ed0b8e0eac20b8aea82db084407d83010ebe1f6c829906081f708440e9836f07a6046c30e81f90a9616042bd84db02da2ef42478ca318be088c07d448f891e1664638823518cd16661328c5a89c702a490644db87a608440e9811b0c3a07e42a4857b212a14221e9c1d306de00741e9826904e6028c906854b0aa6028c0f3821104ee08542e188871ca2020c3c643d3803a17ec83682e583a6138c1b7422f850a19520b6c22f109d007600e81d3124e0c04108816d0c3a07e42bd85810caa09fc2c28d4b16121a3c33791ae803b00740e982e509b63fb413483690ca6193c14780e304d50b9600e82110ebd007610881d305ca074c00e83d301dd00760e985bf09b61b5c00e82791d461f5c2cc83f503a6028c13c827b026a03c40b582451c9a0b2432a846306522b0448447d7842219fc7d08c75216211742679095155647f22ccc4db0872074c75186d706e203c40b5817509020dec4a3401d8b7e136c1a386d7026a00743298438803b0fd405187b315ba05d403d8091010e038c7268d6b0d2e0aa414885990c42186c00e469787ea05ac34b40118a92152c12f8011041d16fe10885bf03ee1d7a2dfc4db0db6084436b83691d7616fc82587c797b600b419fc33f129d16fe0e985bf1b1e2f0c8ae45bf8c9e194c26d83691fda0a3c071849289b708440e9811b06de05b60e982ad09b602440b685510ab207942df44db83a6136c13481d30f7709f407844db8ca6085415ec28301e10ab67f682730baa08be5e1920c82db0fd4048807b03a6136c00b846302861f9c0b68269241a17648dc416d81c60dc43278653154a418410a8af31776306411782351ade083c8b68c3318722e2c21b85490aaa26d41a3816d077e109c3ac82ad057a287a26dc3f500f6393406180a304d2194c3d284da8f1b12bc25083da89570ad4023438f856a0e3a253c5ef015726ec00f893080b70fd425584a700b635ac0558020823b047449c478b8afa3eea160cb6905821dea3c4c0150db91dae28f904709050b0616382c10ed51dee5cf850e8edf2ddc13c80ea8ed72dbc646461983ce078c7f6413583ce078c7f682690aa2157c2fe841710ce158c8238cd9227a186409a476989de40b23b0c3f503ce3f1a3afce3503ea00f44274179801a251a0bbc17902ee050c1b488528eb709548e8824c8eb3416c74f922103f11d165fb82bb18151cfe5218c0717ce1f5c5f5472787da354c20d45a98c0e03aa242c4851d490bce17986710fc5141e35086730a0e1ff225fc34d224112ce0ea8738885f16a42218ce487470e8c22084bf027610bc83243d584ca3214645869318f50f461e883d509651bf642e801f10611bd685090a915520c746c746f3a3ee3602172ca7b03ea38d46da803d05c910e61b6843885cb213c075827905ca24141388c068ddb1edc90989668dd7193c374c607051d1aa622e851f017a3e8a21cc4391ead1a463508898811b0b4c04646879a960b72336c57b1a8919ae71b8b648cd3130c25f88be8c97011c4a5433f867e257a30cc51f14b5181e06f8b9c857f36ec15f886e8bcf019c46645a7805a251a2c7cba51896119c62a454f8c7e328a2a3c0852269041e09181068a730ba407f82e08a2f0d3432344e3869e1b72270c945127a250c448866f0bd23ed225bc85b01d5116e60186451809101e2898e5f0cde1a9c7b243d384f232f21c7c6d906ed0e3618289e486f7003402343778a62011a19fc33f125909ae42c826b163e08dc5ec437385ae356a15fc9790bd22612150c8390f8500d601a812e84d721641158229164907864f2800d127106b61b68be082a340fc6b3903c826f0abc7c740f980ce2804016405185d2014417140c58af61a32033c067018a003436b8907030a14343508e6b11fa253472491df0f6e199447f872b1b9a38140a8844111f50316062850d080e1edc39582eb02b201943bc80c101f1031601681850e7e0cdc3ee87790182019c006850d06de2db409b806501d2031408481ad02ae186c3278273109e07cc12d843f17ba1eaa0d6c50d00ca03140848159080e1edc6e688d922ea22bc84b82e90c0e09ca09bc779018206142868407026e1eda0adc2a516bd055e3ee8291051e0824103825b04ba39f415282a30b4a159c33c819c826f1cac75081a080cf) (ReplayFast.packedGroup 6 0xaf6028895a80cf019c07c42b787ea1aa2156c3f50fbd06761fa819c81030fd404042a987ea248a14cc3f5087d088e1fa860e80330fd400c41f787ea0cb20f7c3f50a45030e1fa80c283db0fd46f241d387ea1b8a0e8c3f5103d06961fa87aa83170fd41c5418987ea121a0bfc3f51e39033e1fa80ce82ef0fd41de417587ea0de20b2c3f5105505661fa91c282af0fd4716412987ea1012091c3f520cd047e1fa8d6a82370fd4818411587ea39ea087c3f51c8104361fa8e1282170fd4359410787ea1f32081c3f50acd00861fa802081f30144023894b00a212ac4ad4005800a040c00580d302321a2445d80f9128d040e0028067839a12fc75d400581a6002c0028e7f11ca179c03340c187ea147c22e8e6080cf002c45d800580ee040c06986a1000a251c0aa82a1113239243db85eb0bda199c39580d9132a219443487790f7a477c087810b08aa283a002c07701a600141fa850b0d420d7449688491096211c016800d0622117428f8f3b0542226472486010bc217ac332856901b238144d1865508f626242d985b90d6607441a089a6800b01dc28580d30d42002c26086890a4a04ec033894d106620dc3da87b70f7237643d88f4f0c0246b44ab80c10d1e115c3378e171e56125c7218695022a04342b6838308520e9c3c2818b00090306005806701a625343da8dd91e9e18048d689570f721ec441b88330276142c08184c10d1211940608699182e056429d855d004e254c38d811f1c8503061fa80d30016019c3c8894d0f6a37647a78601235a255c30180d910aa02c441a833705d60bec49c81b112a60e8c0608157121a0a42081cef901a503e635082f281a7034c0288a7481a7002c48380d312be04644d740d381a6257c1e48a1681a703e44af407780a2002c03b8925153625e41e48119145203e44e3407780ee0144530407780ee1a2435082f30016041c08189311602034c347410380161a2435082f3020e040c006410792aa019c5064103934a034e1fa80d280ef002c47e405180a201dc4af405180a22064347800b00ee041c08d81030226241a081c66f10da1e9c3d087331002040c532411b903210940ec8f030db6171c06c82950b56328a083c819084a0bac34781d90016238c089881d132603744ff866f1cbe1e9c3d087331002040c4fd8f030db627dc2e3842f1409040e0d284e50b7501de40c8051020e1a3a028c8190d1e0764298800b06de1b6c0288103008e046c03b80d913d20a543378ca8823744fc912811b024616140fc8af500124834427412383da09ca08dd0591fd6483413440518206206434780510db603642f58513001612ec337884d0fca3f8440188010f261ec4234873b0d2a0dfc49085a301260f72028c6db01b2206434781d900a20dba081c1d906de1b6c40c868f12be01de06c8051866e17ac00ec5111b91002e1fa81d30016311c04791f30212014400e86db0dae046c325861d00ee4484090868f066e391c08180b30345046e005830513e201442d381d30e72002a081cdbb13050076005830503a600741b78337188e04241a7810320da206434782bf0016040c26988a502860c140e9808f0a620dbc1a791f3008e18745d5410380160c14172405180160c140478c47056a1d6c0e982bd06dd0076005830513e1002e00580d90206007402883011272273433887e5242a200a081c0510602040c40c867f0d1e002c83685fb061e171c00e811b13a2274c71980d88237171c3398cf3182633ba081c051003a0e32028ca8f068e040c83680508207007428b40518016206411182a880171b5c36d801d00a21a3c081800b020f0bac1da400b83a63b9c005801d0db60144081868f1e360dec4a08507126d002e00e86db00a2040c34785110016074c49383370d4a392a081c945001a280a028c05103d2078c09a830102560b7a028c3f5001612540e98051053202ec0818f011755040e1fa83010016147c36d801d02d6059472681ef020e3c440ca864680a30fd4005851f092a133c22e86db003a074c0798051060205ac0c48e0903de45847838fa11bc2191c0e890a118c101460e9800b01e601ec077849500a2099c1fa80a905de1d82005c00b0db600740f0400b8016040c0918051899e074c08d861d0256014433c81f88247074c5d4891d055a365447741038016074c74e84cf0db6007408188ef02f63e9c0a28647090228041c34103867204ac67e83f50016133c0958135024642cc09487a503a605fc36d801d0c8e35ac08183f5066634ec27787c882073bc40ba400b87ea074c74e84cf0db6007418081350206002c7d38369067218cc82386470902296c0b58123229613bc27883351de216a2005c3f50206133c18081350db600740e9800b010e04a44bf8647099e0ce40bb83e882070fd42678301031204d436d81d304d209cc0518bad184e2ecc05f8d950ff225fc01f903503ee12048a08103177a398a156cba9017e2472154c1d306de0cdc00e868f05521b6427042a9803a47b44f886468447074c1b78337003a0c3c83688190db21a3c337806d140a27ec5f689f683ef007432341ed85d21d0c89f8bbd04d105d60e9836f055a3f9c67f811b109e138c2f2416d8aa238fa07dc5ab1011007600e821103a605d42e3809101f6088c07940fb82da03ec180821102ea36d413980a3003a459412f81d3003a))) (q (q (ReplayFast.packedGroup 6 0x6bc0ae814d029e164c76e89a0829f1b6c15e81af02ba053c7428dc5125d053e15e851d0db606bc0ae814f132224bc84489b0829f37140a78968857b1b5436d8a53035f1b543e9815d05f21a240d78e750fd506be76e81cf02ba007c0a681af0e8e20fc06d838282bb41b436d87bf0daa14c40ae84911232208c0e78edd00aa22f47118915008e1284337846d076a01b408482eb066e1d0c0df82bd06f90576836815c87432b84573826516090dde6a59009083d0bc62aa854905e1053e34486a10a4a131c0a7420384061f3a17ac25b00410a4e1689162835f007c49c835d05260bd41868c9283531b541bb40e18f96355c71a841e81ab2b4c582826f15cd02ae31080df086a17741f980e101aa1fac36a862101be33443e08eeb086e0ec421a84ed07e61b6c1fa80d501560f941d081d5035e007c20288bf119206a446241af803e101446040ab83ce1e644128115003e06bc4608405015506be00f85150fd606bc20288be835f007c3f584c5080a23243f788b881ab1b6c06a89508353131434486a10a4a145422b87a30f3a376438987a903523c6a06ac62101be10d41f985dd01c2188406f87c11dd610d41fa80e90db617742768437093a334436a80d511da26ec35080b7094e102c5c1834f035d03560c286d50c42037c77586db19a21fd45328a7d016e0ee42f7872d01aa1e843d18a8287eb1b5431080df1dd610dc21a87c10db603b466883b107e607540e787f70fd6007c0f38405118222fc4648515098a46543f7880b117234b43d183f51189101609d82f91ba2299440a871c87eb045434140e181c2097a1f7cb45167209bc59543e9820a0b8a1eac09f00ba00821e9c02b06f50f360268d971c010cce08f833281a7164406943c9848e29ea1dec2f90f7d0ebe527811912a10eae14080ee874f043c8d342318cc21ad2116c22d074e08c461743a7846e08b21c7c10f100d0e3632780d88447007c4ab42079aa615fc2fe41bd99ae31fc1328c9c836b32cc657863f196105fe28e817e832316046b6417f883e10742c083ed0bed01560f18055039a0d3415682bd0b3502c6058897b088625ca058c44d088a25c202ac6df0093036c0f18049039a052407780f100aa06f2024c38d0162046406d817f04fe012435f417f8162078c08c80db071a0e8c0c8817f036a1afa0dec0db0746078c1c181bd1a96402433141b581b6073c76e8f030a3a06f432787191c4d02c6058838d01b60e8c0f1827b032205fc1428223020e13c427f82071a96402420d4191817606448da40b181b602c41c681b5071e02ec0c891b504fe0d945bd8c9d0c9e09c466b438f83c60e3430a80b101b60e8c0da817f04be0a2419b838f01de0e0c0de90a71a96198a1c7c1cf12b63cec4af40b181b60e8c0f1819306a602c4111405580aa030a1c6c0db0746078c1c78383039a0e341d380ed047a1d221d3c0db03c60e8c1c78383039a0e3405d817f147d0e0e07780bb07050e360f180db07460e3c0da838d01760e0c0e786e0871b036c1d1838f071a06d407680ef213e024c04781cf0caa17844ad86690a162f4c8d186ec874700f401b80ec871b046400f80db036a0e341f780bb1a5603b40778259213e08f40e78655150a29e42f085f10d4214640c386bd22561fec19b9124871f40240fc857b0ca90e360f180db0706073c08c86be8707052464b41b581b60e340da861f0caa221485241b5817a02ec20c84110c9e078c2c085f1021e40240bf80db071e06d436780db03c60e0c009807d00c63dd464b41b581b6078c297823d01e206d436783830a06082c23081d2871f3c84111438d81b603b401b909f0c3e218c32a823d20110e2e71b841a870f32745bd826318fd0e0e2978d3503c60084061804508390dee2b683bf0b121e521bcc56d078608921a7c7c90bf90d2e0778ae501d90ade6df91288183147c83583eb20520ebc295810b01820adc6f543418c0e0a32177c48105dd0cd69118020865b2b84573826115a50c3e871879704ca1e7c67042dd85ba19aa0d6c249048e08ec17f84251c6e0db4602836d16460db42328c01091a1df46aa81df03590a5606c829513990c162cb8932857f0afc8d783d50603331c3498cea85e72c5c871871504c62ebc2338c8085df06c434742bfa35e1bec64942bd817a046a155c105064e435c15541b1a1c61c541388bc719c2119c679407199ce31341378ca080cf09a413980a300162eb46ca80bf004600fc0d080e50362019c6268b8d16562e94625836d00e1019e0d0827304d2028c05f803f00462eb40598067186e315c5978b8f18b2012c1e082bd00e61c143ab82bf188a054c47888eb11aa23a422589dd0b7a036215fc35d06ea274c4ea844b05350af661b823306da31120d8c1a103620af20eecad703b90af65a28bc71732339c6528ce106da08a402583c10ae62af40ee8ad100e906c61378b91176e327c59c8ca11eae01c60388153157906866038bd504de2faa07cc87920b9034e2ec810280cf2d747088ba6800b01dc002805100ce26ac15e80d30d4203e4028800b030a0afc481888b2116396c520868f0dba477c0d88a6914b20b943fd8f2503410b9609d84c90d12351c6ec8e431e623d3c2138afc83430bfc28c87290ff6067c0d086bd021202cc2f0856103390afe48181850d1204ec72d89e50d1e0bec6c9853b14b1) (ReplayFast.packedGroup 6 0x10de2518499047e08f41f043a18582352c13185b508bd098e22e8ae107420e7c13143ff8582352c022858703c61184231849907420ffc55880a30042151c2de80d311620362218caad07ff2284573439b847e42921bdcae104c72ab41318ae68583128c24c83db213e0f62145c81711cd075e22e92290dae075a017c02f0ca6193c14584b7190a0dec644428b805e098c25b8ca706f6328a133c2b5086e10945ba81d9858e2d320ddc2c116d21dec0dd826319220ae464d41bb85820a2c5bc41ad8a0e099c2f081bb09c606b419c85fb1fda16042fe85d103b2002c1b6843106d63fb425b83ff062601141cd83f10a1e13244ad843d2346145c4b1450f918e10f44614507835a17ec05b84318dae01da189cc9f04c632020d6c5fb0c9e06b2145c2c10a1e0ae45b941ad84ce0dac27181bb0a2a141c14581ad0bf617841c386d70862194c19c85fd0ba2145c2918b67170a2dc41898a4514821b1444c452397022dd43ae8693162d145e195903b1bce1d741688f0f0d1e3dc4179428b84ce138c283851503f21e94003820f06d60a2a28ac5810a0f138c0dd8fec89c742fc2fd85d504ce06ec32985fd0afa137663c905f0d260db40be44bf8c7633a2255c2190a7203fc7c7840a84cf06ec13385d50bfa1604052437b87fe0dea133c4ab04ce06b42c09097037603ca25bcc830eea3282255c36f066e06ec0fdc89303f507f60fe82ff03f1099e0dd826687d30bcc3474123823e029c09183e9033106ee2fd81bb01c62eb432784ab214e08f414644ab837603a458d8033175a0ab407d41bb837641cc2e7803d017e3cdc42190cf094f0dac14741bb8bf62c6c25587a5067206ec2ea8ef1020600ec2be8218837712ac5d98aa9065a03ec0e690cf06de03c46ca83490376086486b84a6895712ac61a836d182112ae2fd87a5184e12ac10783b1067230d458d85d50dae040c2ba87b300ee24e445989e489570ce461a800b17660bfc1ba8e11055e1e02218c6db0bf50c8617382c9081503ee13483210dae03ec21884e90f4911be0958f80847308e442240fb84d20c8436b80fb09d211b2218c3210dae13a41348aa9065a03ec19086db0862002c36b857d0cca17842fe8d530a0a01dc23784ab1f6a24ac4c189cb11b21cdc80144ab866e47545ed446f84d203ec19086d715523fb41968431094e15f42fe80771766354c239846f08ee141433285e1098212ac3508fb50d6e0cdc40091d50f6222dc86b44ab898209a41908c19087a111c28286530dae14dc3db88d912ee2cb44be44a78afa411c7cc8d81067110c613483211832194c36b80fb0afa17147f68aa9094e17f48a080770956111c21e82b50142140427f84f1017e309c63b80331d5a12744ee8431041e1ecc4f744ab84d203ec190857d0bfa450415a8fed0142194c36d80bf184e00cc4ee820f0f662792253c32107071b5c274432184d203ec2be832d1fda2aa40b685fb16aa0c7c1908d1103164892190c26901f630642e2906109c2036218fc4db182909ae7f690d10955086617482c5081503ee7f6826901f6137407d8fed04d2086420c84b6843309a43299061097e03ec17484a706ea0db41b482e707623fb43d28339184e2ecc159820f20761f6c905839f03c21a3c10c8b9a81f712fc1968fed155209a407d836905c209ac36b831f06720d1c82d431f817617c418f84e284d712fc07d836905c23fb41968aa904d217ec135831f86420c7c6c0426b81f60da413484bf04a6416a07dcfed007612fc1d8832d155209a407d836f22420b34195838309b617ec05d91f716aa191c7a9906117d609ac115821f212a2f321c1c2690dae193c1c184e987ee00121c1cfed16362ecc37440fb9fda00ec25f826906da0e0c29c86eb01f5138e11886f289c318e43228ca681f73fb4005803b06da1aac074810904d23fb426d84a7076202cc2fd8b55082e38146fd9181096a277483085c909c203ec4f244e19f3625d225fc4a70762002c134840b097e09a47f684a70816137625b84db883217ea25fc32d1fda2aa47088d7b01fa1e246c044b79fda482c255cfed0d1e0e7c871879704c2163a253c00b1fda0ad424b836d0e7d125e15a8f8f1afa0b121e9c63907a5124608282b2891f118c07e8d6087eb336c1fa8cbe889b2b0c5598467159511162228443089a28aa222ca21088a287a246c25f0a96156c3ac4487a3d6140a23dc49d0942018a020c581008207e2236c3392261115640b894888971754906443f94a2473a21bc75f1fd9102e40b8a090dae251c023800b11ca05543db88d90009101613d826887eb1a4c66a437b8c720dea007c355001d0f7e10f83de85e31564178437980560de21f9c0d720650f96343866a87ab1cbc31143b583ca0f52069c1e701a50ec636c8050870724d409a42e5a22a04d215ec1e90cba040a0c4cbdd031106be2318908829f053c35081af05ca17fc0e587d105790b960d782e50706007c44643838d86007c1ae83371b3e0d92172c7d10d42053c15ecf1b0fb2202a0d7c7bf035e1a8490d41af835e0cf476e87ea835f007c45d874712b105762a881e30abe17f4134414f803e2554060c15d029e04ec15e86890db606bc74189510a3206146e28a4d10ea28dc0608a4b070619946d187fb10060b943988e91148d0e0e0c285191b0e38140848a47033e0b94394414f8db6)) (q (ReplayFast.packedGroup 6 0x2f546018c01214e30d4108836f02ca2c8c125823d180a2f842b683bf0c8a162c10185ae82cb0844601802b078205945f0804d00e741fc0394165842208fc60283d3050a3022094c105014a25742c080f301de00dc84b80a91fce112c8904105980e2fac1388b56812f3dc4781871880cf194c32783b303a5015604b810500ae00bc01e81e9014214040d6806705263ec48538c3500aa06740cc405582ca015204bc02f00ae06b403382930832482c20b85810d1e150c094831f0dae1b6c04b41298a5214b404bc057035a019c01782930832482c347809701ca04a204bc057035a019c01780971f62429c61a829303d2363c194819c812f1b743278096825306b420b8900812f00bc02b81ad00ce0a4c20c920b082e129c32b402f812e0dac11681ad082600bc0948461054a19840eb8ac1245104a604b812903af0dac19b81fa82530c740eb409780ae08b46a58045035a104c0f480971aca094c7e185d1155e0dec29b810505660fcc08f409780ae00bc11681ad0826019c36b86530db6193c2f88097041608c48c98129155e14dc053c0a7051d04a68c982cb245214bc094420b80ae00bc11686d70ca6193c04b81ad03d20a940e98d4b04b60bc204bc1ad0be20b2c1b78d4b008a07a404b82a50546074c010820b034a095204bc1ad046245748c98aaf1ac2041404b8198845b00bc02b82d1035a019c0e0868f05e60e0c7e141d78566005c8ae41c18a3e2f3a094c7c707e900be02b81ad00ce38dc8b18e351fce084401b8a15084a04a42ad82530a8e102c12a802f02f309e41d1402f962e099c01783128253015c8138fe680cf3fac32e82d30eee38dc3b5405780ae019c7f682730baa06b41c18f3c80cf015c32e8067025205e41b786f5154a03ec1a88349243e13ac0d74179859e4122096c63f0c8a3292094c1a100cf015c1b68067035a2ecc13483b101d201c405183ef017e00fc09486d7025a05e423e865507ba0f14116860113e627dc150893a82f3015c1b5836d00ce06b46138bb301d204a409680e5153d04b6134865d03d2095c2d985b902f2040a094c067035a09a405180bf007e03a40728bb306da0dac02b865d038215dc069812d025205e612e82b2825b2b8c2e0406786d6015c32e806704d242a406a812d06520c9c3b880cf070607042bb80d302f1070623e807106da02cc1d8800b039a03a41f7860507ba0f1411689f5127627cc46e898d1836130c0a98f9a837f1b5c0024179857a165c0728290819f0fb4067412d80ce09a405180d521520db402b865d1a92363415891eb0556033e2a585030a3e19ea033c0570afa106420b80671b1e2aa419680cf1b02305439386d72289033e6c780fb0b8a0dac04bc1b3051d019e033847b032603ea033c0570afa0dac8ea82bd1f42184c32685671b1e0ca46c04057819e07340bc806701f6015c23d85d5035a147c22e8417081a428428183290cc2075c55c405780ce03ec0d681790a3e120c07f85a502f2019c0d6851f1bf6126c24180ff01f611ec00580cf06da0dac702845d03d236049148439037e04b40768035053e069404b8057052235c426e412d81fe07a4303812d19f906fe07f800b019e03ec1b68067035a05e470282a5166203b413c824d14ee1372067c067035a05e428f845d0016033c07d81c11bf606fc24d836f0a920c7433092288383105c05241bf8a3e120c07f82cd1af60292067c1ad0a3e09ac23d834d038206fc06784a1072637ea135c1ad0a3e07a47f6920b00760ab20bcc00b0762019c162844504d60dbc24b8aa501f615740bc82a721a20ba2135c067035a111420b841108320b14347800b04d603ec6c7832908f62b040d7850321a21132135c36900ce06b4222841108320b14005902304d611ec6c783290be9111605282c580160ec403381ad06da159c2ea8445058a0ba435580430a8e1372162c133058a05e60bc8a12888b11ec0d684190822105c24b8d8f065221cc05e80e90d560ba48e48d811ce212a457f83db088a08e22b3c1cd01f515761a486488a930dbc18e86488a8f24a4701447b8a0213d427d84f1064e48a221cc0a31e81019e21c8066868b1abc8f5406784d2151c18e836f064e0ca413980a301aa42a40f4806701fe00ec6ca8021001603a407283f70ee21aac28f8dfb093e11ec13d8f950009019e06a90a904e6019c2768a6f09061a3c16282e9068a08e2033c2e9058a0354854850306de14f45098947001a147c033454784d209cc6c6855b0c910eae1d586548a7713a45a4453984f203b229bcd61040d14ae0478a7a8a4b195406c452380560f0c881418d831a061c435418d831a24ba28bc10f0da50c1611f83048473102c06c422d847208b228ac1330146365428f803b1876288c00a86ad06aa04ba287c49f05b9141e2be810f0a5a3cf49148355234d13de2be8d8f0b8a0e3a275c5d10d69138e64982bb191d132632290e28957030c2fd44a586c22562251c21705be102a09bc307095604dc205449983ce09741c7445f893e12b41ed8ef6886f1abc37043ff9a96107a1d0c2e1081507f601e81fc842f085c8b842c18bb2173c1344085858202146a58247049221ea131c64301b102161608d4b094a0b0421b804508ba3dc40f184f708c2118c25184eb04c60e8412a80850042028c2108fc303a6193c2d043a18b7a0e8446f83ff15e1) (ReplayFast.packedGroup 6 0x33ac32a83c50ade089405240c38002020e34d82728003012406083f701fe2d140008d4b19c2107c852807519d6053441482371949000607f8b450092339c06083f704223294096805100ea0534070808319c20f04414800119d61bfc328823f1aaa33c47008c6e8107078c05e80bb02ce105404187190d92030c0bb41678b7a3a2c6a68095024235e2061c0c10d921b8435780c281070c0c0f190d9122e020c1688840825b03fc0608b05160e213c20f837d105e03b402285870caa460c05492070a3e032c24c80510dc103fe02480c101fe023c03a40ff806e1a6c1bb40e1829a0fdc71b852b01c2338420f8b45042220a407f40758d8e01460288cf1194a01d406c80c98c7a339a028c0510d8600d41b58cd704d6331c652835d019231bc10d812d02ce028c1408edf17320c441008b630685059e096803506d6032461f412d84d6331c01a836b19ae03246378ca50436014436686d90d860d745828b071706213c1408b9904021d2c6aa876d0ea60d0c14d83111a923b7c0568503001622ac4ad8903016e101c4708a60819301d406c807504f6339c134812d060a33aa028c05100ea1b72052c27b18dd01d60b38631006a32941358cc7014a07ac03a825901922e0c05b81be81930d7405980e501d209d45cc8b450ea2012c11987310536066c3aa802702a629ca03ac03504d6331c652863106ba321c42780e501d22e646738b450136012c119829b0eaa1d4c381870b0192109c678865119d60f1403a81fb857e3fac5e3416784d61b5c02b826904e614ec2514117807613a405f40a58dae257c3188d770d22256a02cc1fb19e5010e85f80c11f8500662be8feb013e18647f690a10e3e175479e85fd014a059c106822d022e0854191867f05b60dbc4da867b0ca6193c09a810b003219643ea8043091e135c6bc813100b23532116c2d50f15085604f80a5041a00be017803506d6398a106c167014a3fac04f88f5001641620b3cfeb013e3fb42ea857d0bfa029423c8477026b00bc08b841c814b3fac04f8fed0baa15f42fe8f3d01821c7c30c820d076e1f5444480a508ee0852052c20d076e1f547f5809f1fda175479e864f0ca615f42fe80c1026a23d482c82c302ce0292106cfeb013e3fb42ea8f3d0c9e194c2be85fd0e3e428430c820d11ea02a414a829320b20a7c277817d01823fb430c86e1021e1b4c13b824f045a0244076429f8baa15f49148163136a043214ac47908ee10e2149c2db0cfd085628386e0841b3fac04f8fed0baa3cf4327857d0bfa030409ac4990dc1027e04f8feb052617ec0b68f3d15520cb420b84190e4e04d407d86e6826b03f47f583b120da35ec86882db031617fc5dd80e922a6108a092c461065a079c2ea8102813f3fac1498aa9065a04d404f8124826b15f42ad85d10be214cc23b867a824b0a4c3298feb041a04d416d80fb024908367f58293041a03ee26c80fa841b0a4c7f5857d0bfa104419684191552040c32d85031a02196406086e121c2382c8fb412583ca361410a86fc813f1e9420c84170aaa154c32786531fd60a4c1968aa922623e84237812505b62eec846820d013e0a541478347084508362ac803b041a0d0214ac09f1a020a3c36786b4852715f40f385d502be17f427b81f5818213a437040ff93ce38dc66f8fb119d600f40fa821119ca03fc07280e9172e0b0c5a1802b0b3a41bc43b40ff807a07d41088e3713ce2c9c7d881e30e7e028c5f58c051802301c320823918061bc41fe802105260f24904874501fe2fd2149cc0301e22c8c14082790a460f4c5f1427d9f1e0e82135c36d0069099e2968d490922140a0bbc4cf206a05da09cc139064a393a126cca11b22329a0c4c49f1f21058e12f91451a92362a0afc57d2399051e12a820904ae07cc08581888187051c0af816305ca050c0618843007a071c005824d06b6187c18b424d837a225430f86e8846321c406c422d8776291a0aec1e702b9089e12390968197352424340038196000c066420b837e17bc1808cf283f732a41388b8683af16cc36e416b84d2213c57a90a50b0a0afa0b2c1650c86153a0b2cce50c823282094c1fd05ae22ba08ac23f057d03e65c08c1f1945019e1738134806b2fac094816503ce019c02a8aa50baa075c1b78035204a0dd407c820b05cd03e62058294806b05940948067035a2b040f3803b014600d4078860701fa118c6c083f7068a0012033c035025205940d0806701f2002c42182d7026635f428f81170715019e09481650342210c01e80670c1207f46a581f5132e22bc32b40f98f760dba033c16506de1eec01ac165025207ec0d08aa506de089c0b58d8f00ce15f416d8f990069019e094803302ca07ec0d08aa506de089c0b58d8f035a0fdc02b8fdb06ea03e40339057001e0012033c1fb034206b4113816502522a941b7816b00ae3f6c1ba80f90066028c0718d8f0832105c0f38e05022a37ec447849f0522185c0338d7108b6036207cc1331c0a03e2113c165025207ec0d08aa506de015c8128375044e0c841738294844f059409481e70baa082e0d684f709d107ee0b2812903ae07ec1b481fd07920b2c2a585871b1a13f473182038836210a0fdc0a306de48342a58af5047a084484f81d70bb211ac2e58c0917c209f45c482271805075e5528c3506dd05960948127035a105c1fb8beb17fe)))) (q (q (q (ReplayFast.packedGroup 6 0x26e0288d0704e22dea04cc291060a30b2041c0410132014402b826b0105026613482731b1a176c2ad80a32152035401a826b0076365400581cd23ee032c067851f0d55020e25188de80eb2fa402c84e3057609c45b84041808209ac02a807500e7085c00c8f8e808306b40398383008101d60208383035901060d6804100ea105c20c86dd1aca17440c8806f0da6143c9124075808203646b285d10b0247345aa819100de06b436e86d3244a127c28f82dd0d3e12dc126864501f1010602a826b010601d402080d880eb16048e68253035a0b8c71b876b07d101062c091cd010635942e881910082026c04c8035005a16048e6810906f62abc6b281911482061c03a81b31aa614140cf8733100a464204cc1910b0247346b28083162e0dec55781ad0132354c28f858c813701bc1c384b706f62abc01a81ad039a02646b0809b0d0a02c404986dd226e0f6a04dc4ad0da60cfa04cc06f014e47da041c581239a064401a80e500eb01bc147407381f6015413581ad0baa363c8ae80730a3e104c65b854720be01d400c84a31e7901d634782e104722d2c2644073a2ba02b46c790a10e3e35242ea805504d6140c039815f04a60b8400a84ea80e709ac36b816304f901be1b5803480cf076c6084061827e253a02fc119129d01760f48066809f0bdc17d88bc809b043437040299992318c0148b3c8097414c6518213189d00a62e68204804b0264027870f113d0006652800119e203240264001800200946378029060a33ac6738ca50c8a0132014c025080a31ba012cc0700960094000802901da09cc12586268053339c02e80e9168a31440148ca5043a012c2c880251732013c0008073076e0f046a18ce080bb32940748051009600945cc800113ce2fc42bd8cc7009a0a5c36f82b5194a2d1410e8d0304021d2c3b182fd02a62f1c7f582d11ba9013600080d8809700945cc8ca519d6227c2c5821f0e9e1ebc026884f04d2301c0748b4519ce0e941e28645178e012c2d7404d980e33ac0268b45194a00945cc80e919ce2e0c13983df003e02e46708587044e331c1af827f19ad013665280251732227c3a787af043e162c67383a50c8a0f145e383ad0b5e3144025c56b1fd633ca018c21d009a0f3a012cc0701ca213c6738ca500020a042048cf080270e3c12f4003843a0f32000cca500622d140008ce119ce0f0401580250006004c5cc80ed00ba2d140258ce119ce0f04015863119d60f7432a823710ee0a1413d861f0dfe335c64389f70e16026c03a833d018d017602586310ca233c421380e110ee1bfc38387050e161eb43cd8757019a10ac2a284530536026c242835f025a321a009c031004a01bc061400180622d14009802500060004583805d00c2017c0418c51014a09a2041cd4f1ee206246ba405d95761952009c02500064264041803f194a19446788ce700622d1401281e50006004c02e874d1732109c4f080e1846608a46638bf118a1030e29c884e806300c484980248063009413d869b109d00966378025168a1a6c0188ce10107000c6a58272806331bc0188ceb004a2d1465280831732038c07383ab109d020e10f856d0b1618c444f874f0f5e16bc1df8ce6806331bc0128b45000200c41348bad04e500c66378025213e2d12012c025043a3292012c003006200941db808319c2030c67583c519cd030e0008d4f14d609ca041c3c119cd00c6015802919c2352c6284025804a440c6754025994a0f34061400380020844652800318a209cc0128ceb0b7216f47b38ce719c215cc0188083168a0f0460380e51732012c43b81dd0dfe1c046aa877f070a1194070824318de380406140e1856a331c84d8fbb0631020e0018082804b000c139869b0b4600945cc800304e609a40518ca500022d14128827b19e20e5c6708027807e02fa012c00300de09ca001c0010c62009c5a2800319d6038411d80ff18dd000e0138b450006213c5c18ca5042200042de823f1a9e31bc6708ce701da0f04140802519e221fc37f40e1804e000c42785a30a720952013c003109e2e0c65280010c62024c11e824b1a9e31bc6758ce1004e30ac5cc82810ca9009e00f8c0701ce2e6405c8ce68007000c34d8b44800703846758631000633841bc819b18dd000e0bb80e1000218c46a783b70caa009c0018b98804f33ac6528211185631bc11d827b00ea009c0fd419b8056038467583c302ee329410886310caa01d41438b9882ef038465280010c6203fc637823b198e0d7c1178cd681ff0194675821103fe162c1bc81df04aa33843a78d4f1c6e1ebc1db82d90b5e15ac67940e1994a084400085bd213e08fc5358b4518de3384026802b0ca233c46738e010782365a061c65119e101d614d907910ed000e0008003109e09a401e8f368007329410880010c620a04678827918de1a8c5a28bad01ce09cc12583aa80030304673800118a2030c5a2802901c203fc03a814d194a09a411480a50ca2000c037c0e5180d000e67886311732012c213806f0dfe1c146aa870b0f5a1d5c84180030a8a0a6c637833d025b09dc66b40ff800209ca070c00104e6069c0008c5101862d140148ce707ee18c465282691d9e08a40728b99009602943288cf11dd6109c001870d0e221c2c2a086ef0e061e6c3a9908300de114414d8c6f05da046455e8243127d02960148ce70c62) (ReplayFast.packedGroup 6 0x2184370401b800a0ce415985fb1fda09f4190801b060e0c24205824102d2433c6ca401b800a3fb42fd833905660c8401d827d065a2b6c6ca801b0142081c23a88da803700147f6803b076a17ec3d28c27041e0904181813100361b8470581db01e1006600285fb0f4a3fb419680190afa44c482384a30bfa354c28d8c270dc2083c705830300cd01ce0728c1080df09cc6c6826880b3038c120828c80af00144a84055800a047201ac273006a213a028c0c10daa020c2008a65029e00ba01ac0f3213e0eaa017c005149100b600286be801b0014372400b800a076c4ae40078dce0016037800b07620034028802d065600147e18e6309fa10840034005876200b400383f7001a002c028832b09fa398c0f184210b0217541d38004800f0ec4006800b005e01440d6803500aa09ac0038e9f0af6082a003c00b076200b4006803500a20cac2c281f9000e01640bc805680b30ec40f04007806a00342c281f9076200b4005805109fa015489786d700ee398c21684b5000e24e44f2853513c1001e01a800d0b0a07e4003909704d6015c84c850880af00340058055006a161484b86d700ee09ac0d68083000210041104055801606b421883b1005a00d4006805109fa0cac731802f0dba0364357873517ba015414080c5185901561d881ad0016020c00681e301da0e8c010902900fe0d8a01ac00b0762003401782ff005a014419581e304ba00d40a380550d62016436b81ad014901561d8800d001600bc0f981e3005a040c31481d6806b0ec4016800d00160144195825b005e07cc89081ad03c608f40d280e701260a440418bdd0d620a645af862b06c5002e00683b1005a0d1c01a8faf0a9a002c4218bb3055e0caa005c00d006a38dc02b868f00aa01cc1d8802d068e00f40058769025e1e3a01ac0570d1e003402a8073076200b41a3803501d2078c03a81471a962bd404c88430cc61da41f188ae81330ec4016832b20760f5203ac0570d1e0ec40168347001a04a416588430655015e006805500e60ec4016834700ae01d40fe82cb0b0e398c19584fd040501d6006805503c60ec40168347006a03a402b814708ca031a02bc05700ea19cc11c407580aa00346ab83b1005a0d1c01a80e908ca109412a800b026638dc02b866500e60394318809904f60c3a02bc00d00aa01cc03a8b2700ad01d6006805500e6015c1d8802d068e00d407481e30b0a0b640a38af480e70ec40168347006a03a40f190a7186a051c7d84057876200b41a3805500ae0dfc232800d007a002c8d7884309d2198c3b486d7065e20f406c8075036a190c05c4057876200b41a3800b08ca1654006851108d21e8440087e501b21b5c27481ad10860cac3ae91ae80ab0ec40168347006a039400690a5047e0a4414485d90b221944421866d1a3a18bc2bd80d313ce02d434781e3054a37543328e6309fa057c20d837f056e042c19781830166002c4818d2912b500361d8805500e609a413980a3001a1b5c1358057022e128a006c07304e609a426c800d014600b4005826b00ae398c27e82df0076365420d870920ae003c36e407380e609ac02b84a3003209f2039c0fb09b200340af826b00ae0b82006c02d068e00b40058035019a1abc039840b001a252c47880b1000221340d682530d1e147c8238e052192137407d85152415003601a800b0df2015c07d8e6309fa0cbc0c18947001a09cc0598b4e801b003420581ad0baa473408883911c0644e425a90630212124c12b869d130d01ce039802c819b00b40668073801609ac02b8e6309fa01cc7c7821704e604cc23c841b1c210336325800b11ca08e44a38a1702aa1edc6e684de8193352c30689970361031e28481e08187429c09340b988b2191467d8cf508ce2f2a03ac1b519ee190467c4059805a078c01782ff00a20cbc0cb8bdd034a01643c1814680b300bc0f8802d00a207dc1974055868e00b2028c05900ea00bc165802d0dae0154427832905a60b440f1819d1a96070403b85ef00a101d602c8055005e0b440618d4b0b0e01141ce802d2306078c0ad40598dba01643688055005e0b4c16881e3005a376c316858705de030c0e084cd0191016636e802d00aa213c194806f005e0b4c16881e30da6127c12e838f0b0e0bba017c0b900b21a3c01680c700ea031c71b91631c6a109433f81ad037600bc09a40c79c6e350421f8055036102e602c868f081608e42f580511c6e458c7e18d650aae0bca02cc0cd00a2031c1358be90eba10fc067840b00b20b1c05c8271176d033e01680cd109e031c194806f1c6e1d7424182ef09da147c24e849f099a1b743698281010610cc1b140c7819a01d61358be900a2031c46f840b00ea0ae47f58bb704e22d32066ce37005a06b48b1851f09061d740378135065503261b1808281871a3c6a081b08173076402c40b18bd608e204dcd651f8617442e98aaf06f6140a041c001027a2dfa020c5eb000100b605c86d70082026c03781bd018600d404180410136213c07280b300de09ac0168a41162205ac14486650229026e041803500de010404d80e51b1a152c2ec80b115e9026e020809b0149031e5b88271191d030e06380348137010401a806f01361b5c061802d018f073419f40c3806a0104037809b0dae07345ed40b98082029605280d881630a4411f80a7985a1492052c5eb00a1)) (q (ReplayFast.packedGroup 6 0x41f780a300aa08a46268b8d18a6113c0a28c4a82c3056c072805501d2057c1348171014609ec0008ca116722e446538635089e036464f8145807e05120afd0a702e22b1c249415b80aa2fac0ad90a702b22b1c65e415b97d60154000815b1646300c32180d902be19546028159043e0fe45f0415fa14a06820adcbeb00aa01941148237043a2f546028be10e8203c20a2c009017d038e0a280e282570f04625408d9de209a203ac12b0119012e025807518d905665ea822b1809054e6508ca3077e327a0a5c6530585038e0a48334812f17fc04b408b87520262033c4d10131017e6408c8307820efc59b8c85213e194c134405380a60d6402f80d90daa00b202fc0d900be1abc0c9806680bf036402f8ffb0472038c04581c70982187c8d18b030bc2199432a8e0d0b7a16dc02d875881c7187c705814b0b4a197c159408b8232022c0f481e70fba2b3c41d408b8236022c76740ab9182007c065403592fa007c0714017815600d400b8268809f1954140884e800b00140274147800a063209fc005051504f60028454826f00144764135800a160a099c005112904be0028564825b0014440412b800a0c2a094c00506c9049e0028a1a823b00148704117800a43ba08ac00503b504460028308821f00145294105800a29fa081c00513750406002896c81c7001454040dd800a244a06ac0051379034e0028a4a8197001448840c7800a25aa056c0050dbd023600289c0810300144d0406f800a2662031c00511a1016e002830c809b00141ad4049800a293a01ac035002e462201ac3cb015618840f180df051a08fc063402996722cac1308b36802f194c00b401b8f66094402a4017803643f404c80c1006a00a400b40359a9e0b0a014c01b21fa02641b882c28037006c32780e301d21f0200dc0050182037432780170b0217f484b82270086174c1f89071086a2e8c073846d162e06ac3f583e6802f02ac7f6401381fa4342004c1f50012006c00b8d4b005209cc13480a10026154c308865507ae43a41c4913f000a01542ad825d026e12340b8830d21321c947a540138026187c8e040298036005c6a58009082e15fc2f880131fd9006e68184170c31005e00280090a0213fc27d84f10182005c2a5855b0be218442ef9183015a0134133802904e600fc1ce80d3033247dc00d81010cfa11c403580348053005c30885f10012140427f85df009a02b48c18e370e32001410886c303060304318804906fa19540cc80b317e2092c11f810100021b240148583077a1bdc5a7892e809b001400b85f10c22460c004850109fe177c056855b0a9613d427d84f10182064c1938323032a1b4c258804d1c6e1c6404081db020a19542c18bf115162682026c00504e600fc0d2839d003619f4364803583b6068200dc00504fa0c8484e81a0802f002400b85f30b0e15e41ca806f1a7e047a00bc61f0012004c00b841704d238dc050803f021e140432a9183049608fc2d98719020619dc40683c7011a008424e84a10c0e018a009c0ad0c3e004a00bc10f00121404060884f1fda194c32786d3002e006c12a8359000a0304141834a803713d427d801b00a606e41e8401b811e002a00bce37001213c416b822704760b2c16c8e0d03a6308402d8e070e31002600280c101aa002401a857f0be2193c30c80170196013437086cf05e21abc36786cb055244aa00bc00501aa00d430c864f0be215fc00480c1002e3fb4026801b0dc20824367912a8197001408890871ac1016e6108d7e806b001408a8e37210e044402281e3001203540608561009200d442781db0696023c05481670e32147c23f812b0d92032c3ae90e700b5045606a8272801303546a58009002f4284139871f1ac1002606a86190ac20454004801701a20564077864f000a352c30c85610afe13cc27c80c10dc2013436786cb0522167c0b0830d084605f208acd4b01aa030400d88f4821b001437040d5821a352c2c381e301aa030408a80050b66013208ac005021a161c0f180d5082e030432a861b0099043606a8417018209a4051801b23d5035620b810d01aa044622e80850e31043620784150a0603fe00290868123024404c40e185860f7404c405d8aa2078c2b1867b00b902960528f0300a502d62218c0280ff001403f40a5800a030436f4053800a014c4a880b501a6014c07080a5000a0d8484488f8814b029406980e106c202d435380991b6219bc3e281091002063c3d880d905d631ca07dc00511f1038676e80a480a7007c05280b50d4e03840e5883501a608c407d83590386014c24a82eb062a129207dc01f01b220d404c89550bd22fb400089590912146c0f740e1803e22ec05a86a7003e029417c80d304620c5476e895881a71b5405240cf972606dc5fb40a5800a001c06280a50d7d033600283bd075d031e8748a770b2e15ec08140c5800a0eba05cc005146d02d603080051d0a2b52030c00500c102c6002878680cf187c03340a58c3e02940e486af0326019a052c50b01321a9c052844120d21edc6e686bd0bc201c400f804922462552052d2010445026640d8005148d01fe0a786de80ef328459c83c1193d00de019803704e501d60258c5f045630a2033c359159a1b4a00dc005086d006600c8bb31fd9006600283391fda2b6c159801b0afa44c400c85fd0142173c0cc8edd01b6) (ReplayFast.packedGroup 6 0x32f2045c121028605ea038d09f00e102160388085048a03c2042c0710422182a038cbeb02b20214108808b011a429c2c0807104f2089c075408d81160844038827b014d022e5f58be1043e3012042cbeb17ee08d4602405f8116017a03fc3eb018201fc4c7406b80ce14fa01cc03900d502062fd800080ff173c55c40778c420362039c0c904e501c6061895c80df01fc086406b876e0e62031c3d90131017e1ed809880b3024c04c402f901e00ba028c7bf01f5013e06e801f118500f6082801f12f1003e0278051001e14c4086400f8a62007c0018135007a01ec043800e80a314c4011404f8c6202c201fc01f00de05040314023803e0314011403d821a08e47fd80b9129a1edc39582390a16015c33a81850ece067c084803d077200ba01ec51f0d16047201dc165000100c65be8c4b04da327a015c2730053427c00140278446034a00cc4d5013100367f6807305820a34006802701b1003600682c1051e0d54146855b0abe154c13481d30031009e60c84e120c20914001400d84d20b042af8fed004e00340149157095500a600680d9058200a460c84e120c100a600685531ae609a2006c2c10ab6157c2a98fed04d2074c613800d041e00a2006c2691552152c2a981250abe156c0e9800d0ba20b047f6810d0ca600ac55080e10cf6016410c402b873e00fc28d912c805301cc146402784d23fb4056855b0abe154c0e98bb2801b003407e802704d23fb40068419176500367f6803b0582157c2a9854b04d2181c374800d0a5a0d544308029082e106405d812503321c9a014c55f05823fb401d8607051a0034374835500330064134400d821a003429482c11fda00ec2af8607051a09a42e8855b0aa6152c0928c270a66006410783330a360abc2598dce801b3fb401d8269082e003404f8d0b20da04c2006c2690be20032013c2690ba2174c2a9854b024a2aa42814023925a007c040401b84e6004e00d801307dd006e0328002802703a40d0400b80122222001c0030016004c01f841706e20e7c22e84cd1636309c5d980bf1e6e02842fd801b219e12bc254812d14de146c2398475067205140118fb100d604540868359020d008e10c832105660abc0e883030229006e001800b00260dc41cf84cd0e2e0512009c01b000e006c00580030a52009c07085750bf647342fb816d017a02ec20c906d065a008c2e887270132062c00984d113220f6c6bc81af244a0b9c164813f102e049c09e806f0d82164a013c00b00362d54070801b0016009c2689180804f000c070839b0016160400d84db0a7e03947e18d6d0519008e03b8029183200ac1e082611895006e005814b013216c47f88aa701c1002e005801b0012038400181451fe200c200dc0030046006c32a85bd0289006e001801b04d2008c13d8171004e3fc402a40278146009a00dc023000600f4042804f1ee2352c71b8587099a08442de80ff0e2e006c32a8d7f095e08ec13d86c900a2133438b84af1e723cdc05f811501420a140e240519a061b5428d80bf1a020afc2eb810b2289013e0708ff12149008e0018023007e353c04640318046026400080770062098c5a040318002026403b826f006204ac03840318002008c018866d02b500c601180d8805732041e08c828047026400180010046030403b826f04ca017c015804f1086312a015c8431655008e318809900060514108800101c201dc328826f004600041378099042201441e0802b19d201c45f8823f198631ac35182f90061014604c821119ba338c62585cd047e31a422484410059013e00183c1108601c2011cb2b047e05840728b228017237c000400380060264027800b000202540418077078209c45be4003809e002c000809504e6213c1db80ed01c20a042bd80970b7a07e413c8023013601445b58b8500062d8204dc00b04e6013c070857b109e03b404b85bd0502117c05485b10532217c369810c812f002c076884f00020a040af404f812e002c1398d4b109e0004076828102b603642de804e812f002c139884f0002353c00480d901da0a040ad400b8016194c86480f90266104c04b800b0ca63fb46a58389049238dc02280f301da160430c8253013619ec0d980d7024504ce04b800b01f2194c7f6817f000d03e600586530bf5002e04b8fed0b0203e40708f711a9e13346a58e3707c212bc364837b155e03b40c48def0422011407985fb0bfa006c0058d530a36036c08a400b8c3206cc08f800b05061b540998386825b13bc2e8834e81f3038400480971fda03e425b819101b219141264097914e025c070857f2399025e45380e10012025a088c6531c05025659c82711631006e070801b012a03cc0768009012e3fb46a78f711a9638dc266825506060f840b1812d095e002c2788fa8812f03b4027857f114502560708009028a095412880e10c62353c7b884cd07c212bc04b8fb11ac60b5c04a90cf022a014c086409781c205141288d4f0b0e09546ce865506ce0b6416581ed0219006e06080e100aa006c12a80971ee2075429e811102c70b641b9416196662d1c5a085711639030e0618c1082bf03640adc15b0c8618d4653415b82c632820a2c14502b603a40af8d4b01c1057e852814580aa056c074815f000209a40b8827b02c2051406c864302c718dc674414580aa056c074816101ca057c134817104f6))) (q (q (ReplayFast.packedGroup 5 0x9a012c11500e1008e1dd801a8003000404640058002001200fc0010675007600081288037000402b40198002260200bc0011305005612684bf19c9003e0d38cc51926033c5ba802518c5000600b800f000206a401140018a32005c00780c101b217ac0008253003241b401f8185002a200c398819f02122a442f18360802b003c8368017018203642f5800104a6411c2988047002a147428c801f23221f94030812709960d540a84017801e005c0338033003a075400c800301d20164024851b07ca006c7f685d5069d005e0198017001e00740ea8019003e000c28c806501d200e408180ab006e061409d84c70996146c3ff8dc702122a8404e848a807302dc21d8b7e8067003c06080d9002e007400180e90bd60004019844300ce01640258054806732dc02184b6802f009c06f800f002e007400180e90046147403f8eea803b000c027801d0032018c059800f0bfe019401b80690346044c022800f0bfe00e45f6803300a3005c06c404f803a003c2ff80190006057407780d701a201242698bfd010e13c4010887d0e7a022c16588f48093000c032803700d202dc2f7866f000211b45c3404580b2021201bc01f020602ac25e8a5e8067007c0658381009d0076007851d0a7e127400e85ff01820d8406c806b20da02d43378019003e035436080dc803b037c68c4019801e073c0018019004617fc0ae80370bc2036c07790cd184e00cc19b80e300d2007442687f2806f05740018001006e17bc52f811b038619bc19b806d0079008e46f80808033003c0e780a4801f01d4039800f0cde12ec028805d0032144c22b801f0046012429381851a0a478470b8f2b0f6a1edc3dc806102120dfc3d88091008a017c09c8117021e034c3d486a108520a8203ad0b9001d01ce205800680bb00b4001800f0cde12e4390805108ca341470b8dab1c921edc084806109ca373402e8b4f0fca1ae403d808f010e02cc11c85e10e7a01cc17a816a80c7023c042400f801e01460318050808b1cf41aa86af000601ec0438174801f024c00f800f099e1d9a007c50d0232007c26087c30f6a1edc3b2872b1b9a003c030814716061c8c3538e691fae468c33281090166178404a80790902011406c807501ee00ba022c40b109e09cc12c80450b0e0c6c14e86bb03f102562f080b30a1a14845ef83f708060fec13987131ee22bda03cc00f00f20182031c093029a046408a8063001e0182031c1550f6e1cac2618fd7209e468a025c04b07fe09ca025d0451fda17540889045009635bc84a806300122d52049c01f00910236063843b0201021602a807180e22c8c0428be1043a2faa038c071010a) (ReplayFast.packedGroup 4 0x840478005048e00941c6884e804b001c30c90bf015e2fa4086812f0a5214f40f980288023001c008824b047a029c85f828c8023001c1398fed0baa17f400880370061001607380e9000a023c5768173022a218c066823d0301001602a800503aa05bc048800700360bdc661802f088e00b2002c055000a016c01281cf006500965768024807f09dc11e8fec8077001c25b8cb7217e020a019c03301b100e60a780d8805718c42fd401d86220072014c15700c1008608f8060802b185406c40138c360362008c5b901b1003632980d880170c440264009849609ca003c007018203640068003007600546b681910afe002c004862d0159002e06080d90a3a0164035805501d216ac82f400982a610bc14b80d2800f002c0018007001a0024008808509ce0162008c115011e00340018055022a03a4048808706ee16b482f400b81b6002c1a98f4d09620474086400b800e002400580610006016403e8089098a004420f85e1234600b2008c0db017603a40a48bb1004207948bf810c8017036c0068007021a187c430835906ae218c0538fef0baa00446c6800b0a2d003600980290aea194c2fb91cd0019004e0158029002500c665b8031077e417a01bc57f0af2029a00ac015049a191431e8cec8067009466180db2402187c5c98cc9084e)) (q (ReplayFast.packedGroup 3 0x3bc01a801901660cc400280848013000c00d803900590016000805901e1000e003802f0002000c07880711806015422380588007037c0138001087a300a000c003000a0004004800701d241147f685d50bfa15f42bf8c79021a342c00f866f00de0062004c00101d2008c5f4816f00b50006074800100160024053400b800a0004008808f01ce03a40068241052204340e7800a801b003c00e800c801f0ef400d400d997e0034005803f001d00060038059011e03a403b8013048e00ec00083bd071a2fa2009c0e90029004602c80e901ce00440098015871a09ca009c0e901ce016400880770026005403e86190112) (ReplayFast.packedGroup 1 0x3800100560102000c01b00021fb40298003005a001400d8001007203d406d8136800b001c0018001001200f400b80510bfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28237 : (runProg 6 (evenMask 217) (s28237,get4 s28237 0) p28237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h72 h78 h87 h88 h91 h94 h104 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z5403,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1959,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1959,Z1959⟩,Z2787⟩,⟨⟨Z175,(R (R Z4488 u27 27) u91 91),Z175,Z175⟩,⟨(R u87 Z1190 87),Z5773,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2205,(R (R Z7598 u30 30) u94 94),Z2205,Z2205⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z443 65),(R (R Z4996 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1451,(R (R Z6581 u30 30) u94 94),Z1451,Z1451⟩,(R u109 Z2327 109),Z3352⟩,⟨⟨Z617,(R Z5182 u78 78),Z617,Z617⟩,⟨Z1742,(R (R Z7004 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2555 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4076 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,Z5620,Z997,Z997⟩,⟨(R Z1993 u104 104),(R Z7393 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z225 65),Z4560,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1278 u27 27),(R Z5968 u16 16),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z488,Z5028,Z488,Z488⟩,⟨Z1505,(R (R Z6767 u16 16) u88 88),Z1505,Z1505⟩,(R u45 (R u43 Z2383 43) 45),Z3434⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5248 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,Z7191,Z1784,Z1784⟩,Z2626,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5658 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2054,(R (R Z7444 u30 30) u94 94),Z2054,Z2054⟩,Z2853⟩,⟨⟨Z300,(R Z4913 u78 78),Z300,Z300⟩,⟨Z1317,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1317,Z1317⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7734 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u43 Z530 43),(R Z5083 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R (R Z6850 u30 30) u94 94) u104 104),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨Z774,Z5273,Z774,Z774⟩,⟨Z1850,Z7246,Z1850,Z1850⟩,(R Z2676 u124 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4290,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1096 22),(R (R Z5682 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7507 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z346 87),Z4948,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1355 u94 94),(R (R Z6414 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7778 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z596,(R Z5138 u78 78),Z596,Z596⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6950 u30 30) u94 94),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2518 113),Z3561⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5356 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1888 u104 104),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2734,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z969 87),(R (R Z5588 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1967,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1967,Z1967⟩,(R Z2809 u23 23)⟩,⟨⟨(R u72 Z179 72),(R (R Z4492 u27 27) u91 91),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5791,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2216 43),(R (R Z7602 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z459,Z5003,Z459,Z459⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6592 u30 30) u94 94),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u45 Z2331 45),Z3375⟩,⟨⟨(R u45 Z631 45),(R (R Z5196 u27 27) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1768,Z1768⟩,(R u49 Z2576 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5631,Z1001,Z1001⟩,⟨Z2008,(R (R Z7402 u30 30) u94 94),Z2008,Z2008⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z232 65),Z4626,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1299,Z5992,Z1299,Z1299⟩,⟨(R u107 Z2235 107),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z500,Z5042,Z500,Z500⟩,⟨Z1510,(R Z6781 u88 88),Z1510,Z1510⟩,(R u109 (R u107 Z2409 107) 109),Z3451⟩,⟨⟨Z736,(R (R Z5252 u27 27) u91 91),Z736,Z736⟩,⟨(R u107 Z1815 107),Z7200,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 Z2645 60),Z3716⟩⟩,⟨⟨⟨Z88,(R (R Z4206 u27 27) u91 91),Z88,Z88⟩,⟨Z1030,(R (R Z5664 u27 27) u91 91),Z1030,Z1030⟩,⟨Z2061,(R (R Z7453 u30 30) u94 94),Z2061,Z2061⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4920 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1327,(R Z6285 u16 16),Z1327,Z1327⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7738 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z5117 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,Z6906,Z1601,Z1601⟩,(R u113 Z2506 113),Z3501⟩,⟨⟨Z809,Z5302,Z809,Z809⟩,⟨Z1859,(R (R Z7263 u30 30) u94 94),Z1859,Z1859⟩,(R Z2680 u124 124),Z3773⟩⟩,⟨⟨⟨Z150,(R (R Z4423 u27 27) u91 91),Z150,Z150⟩,⟨(R u22 Z1102 22),(R (R Z5688 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2176,(R (R Z7532 u30 30) u94 94),Z2176,Z2176⟩,(R u60 Z2949 60)⟩,⟨⟨(R u72 Z390 72),Z4982,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1359 u94 94),(R (R (R Z6460 u30 30) u88 88) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2313 109),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3317⟩,⟨⟨Z603,(R Z5148 u78 78),Z603,Z603⟩,⟨(R u128 Z1658 128),(R Z6972 u88 88),(R u128 Z1658 128),(R u128 Z1658 128)⟩,Z2522,Z3608⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5362 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1913,(R Z7328 u16 16),Z1913,Z1913⟩,(R u62 Z2748 62),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3926 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5592 u27 27) u91 91),Z989,Z989⟩,⟨Z1979,(R Z7381 u16 16),Z1979,Z1979⟩,Z2815⟩,⟨⟨(R u72 Z185 72),(R (R Z4498 u27 27) u91 91),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5806,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2222 43),(R Z7641 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z3056 60)⟩,⟨⟨Z471,Z5013,Z471,Z471⟩,⟨Z1466,(R Z6662 u104 104),Z1466,Z1466⟩,(R u62 (R u45 Z2335 45) 62),Z3390⟩,⟨⟨(R u109 Z659 109),Z5204,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R (R (R Z7109 u30 30) u88 88) u94 94),Z1774,Z1774⟩,(R u113 Z2602 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z5642,Z1005,Z1005⟩,⟨(R Z2043 u104 104),(R (R (R Z7425 u30 30) u88 88) u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2840⟩,⟨⟨Z244,Z4676,Z244,Z244⟩,⟨Z1305,Z6086,Z1305,Z1305⟩,⟨(R u107 Z2240 107),(R Z7680 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z507 u78 78),(R Z5065 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1516 u94 94),(R Z6794 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2435,Z3456⟩,⟨⟨(R Z749 u16 16),Z5258,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z7225,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2660,Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4232,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),(R (R Z5668 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2073 u8 8),(R (R Z7457 u30 30) u94 94),(R Z2073 u8 8),(R Z2073 u8 8)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4927,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1341,Z6312,Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z7759,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3242 128)⟩,⟨⟨Z573,(R (R (R Z5128 u27 27) u78 78) u91 91),Z573,Z573⟩,⟨Z1608,(R Z6917 u16 16),Z1608,Z1608⟩,(R u113 Z2510 113),Z3533⟩,⟨⟨Z813,Z5343,Z813,Z813⟩,⟨Z1867,(R (R Z7295 u16 16) u88 88),Z1867,Z1867⟩,(R u113 Z2712 113),Z3794⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4470 u27 27) u91 91),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u22 Z1111 22),(R (R Z5697 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2195,Z7557,Z2195,Z2195⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4986,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u60 Z1428 60),(R Z6478 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R (R Z7791 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩,⟨⟨Z609,(R Z5158 u78 78),Z609,Z609⟩,⟨Z1678,(R (R Z6983 u30 30) u94 94),Z1678,Z1678⟩,(R u49 Z2528 49),Z3614⟩,⟨⟨Z923,Z5384,Z923,Z923⟩,⟨(R u109 Z1930 109),(R (R Z7339 u16 16) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2763,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z5607,Z993,Z993⟩,⟨Z1989,(R Z7388 u16 16),Z1989,Z1989⟩,Z2819⟩,⟨⟨(R u1 Z195 1),(R (R Z4510 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,Z5828,Z1219,Z1219⟩,⟨(R u107 Z2226 107),(R Z7648 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z477,Z5020,Z477,Z477⟩,⟨(R Z1490 u30 30),(R (R Z6722 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u62 (R u45 Z2339 45) 62),Z3418⟩,⟨⟨(R Z665 u78 78),Z5237,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R Z7141 u30 30) u94 94),Z1779,Z1779⟩,(R u113 Z2612 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R (R Z5654 u27 27) u91 91),Z1009,Z1009⟩,⟨Z2048,(R Z7431 u88 88),Z2048,Z2048⟩,Z2846⟩,⟨⟨(R Z269 u8 8),(R Z4908 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,(R Z6236 u16 16),Z1310,Z1310⟩,⟨(R u43 Z2244 43),Z7695,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z512,(R (R (R Z5076 u27 27) u78 78) u91 91),Z512,Z512⟩,⟨Z1575,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1575,Z1575⟩,(R (R Z2459 u16 16) u64 64),Z3463⟩,⟨⟨Z762,Z5268,Z762,Z762⟩,⟨Z1840,(R Z7234 u88 88),Z1840,Z1840⟩,Z2667,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4267 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R (R Z5675 u27 27) u91 91),Z1042,Z1042⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7475 u104 104),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z333 72),Z4941,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1348,(R Z6356 u88 88),Z1348,Z1348⟩,⟨(R u45 Z2300 45),(R (R Z7773 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1618 87),(R Z6928 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2514 113),Z3553⟩,⟨⟨(R u72 Z823 72),(R (R Z5352 u27 27) u91 91),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1884 u104 104),(R Z7302 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2720 113),Z3823⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4478 u27 27) u91 91),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1186 87),Z5712,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2201,Z7586,Z2201,Z2201⟩,Z2992⟩,⟨⟨Z429,(R (R Z4992 u27 27) u91 91),Z429,Z429⟩,⟨(R u60 Z1432 60),(R (R Z6574 u30 30) u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R Z7838 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨Z613,(R Z5171 u78 78),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6999,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2551 113),Z3619⟩,⟨⟨(R Z932 u86 86),Z5393,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1949,(R Z7357 u16 16),Z1949,Z1949⟩,(R Z2783 u86 86),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z5411,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1962,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z1962,Z1962⟩,Z2795⟩,⟨⟨Z176,(R (R Z4489 u27 27) u91 91),Z176,Z176⟩,⟨(R u87 Z1191 87),Z5778,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2206,(R (R (R Z7599 u30 30) u94 94) u104 104),Z2206,Z2206⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4997 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1453,(R (R Z6584 u30 30) u94 94),Z1453,Z1453⟩,(R u109 Z2328 109),Z3353⟩,⟨⟨Z618,(R Z5186 u78 78),Z618,Z618⟩,⟨Z1754,(R (R Z7005 u30 30) u94 94),Z1754,Z1754⟩,(R u113 Z2556 113),Z3639⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨Z998,Z5621,Z998,Z998⟩,⟨Z1994,(R Z7395 u16 16),Z1994,Z1994⟩,Z2827⟩,⟨⟨(R u65 Z226 65),Z4572,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z5972,Z1286,Z1286⟩,⟨(R u107 Z2232 107),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z489,Z5032,Z489,Z489⟩,⟨Z1506,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1506,Z1506⟩,(R u45 (R u43 Z2393 43) 45),Z3436⟩,⟨⟨(R Z696 u30 30),(R (R Z5249 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),Z7192,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2628,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,(R (R Z5659 u27 27) u91 91),Z1024,Z1024⟩,⟨Z2055,Z7448,Z2055,Z2055⟩,Z2856⟩,⟨⟨Z315,(R Z4914 u78 78),Z315,Z315⟩,⟨Z1321,(R Z6266 u16 16),Z1321,Z1321⟩,⟨(R u43 Z2249 43),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3211⟩,⟨⟨(R u107 Z542 107),(R Z5084 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z6851 u30 30) u94 94),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u49 Z2491 49),Z3495⟩,⟨⟨Z775,Z5276,Z775,Z775⟩,⟨Z1853,(R (R Z7248 u30 30) u94 94),Z1853,Z1853⟩,Z2677,Z3767⟩⟩,⟨⟨⟨Z139,Z4292,Z139,Z139⟩,⟨(R u22 Z1098 22),(R (R Z5683 u27 27) u91 91),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7522 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u72 Z380 72),Z4951,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1356 u94 94),(R (R Z6416 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7779 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z597,(R Z5141 u78 78),Z597,Z597⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6954,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2519 113),Z3585⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5357 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1889 u104 104),(R Z7317 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u62 Z2736 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R (R Z5589 u27 27) u91 91),Z972,Z972⟩,⟨Z1968,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1968,Z1968⟩,(R Z2810 u23 23)⟩,⟨⟨(R u72 Z180 72),(R (R Z4494 u27 27) u91 91),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5792,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2218 43),(R (R Z7603 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z460,Z5006,Z460,Z460⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z6594 u30 30) u94 94),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u62 (R u45 Z2332 45) 62),Z3382⟩,⟨⟨(R u45 Z633 45),Z5197,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,(R Z7070 u88 88),Z1770,Z1770⟩,(R u49 Z2579 49),Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,Z5633,Z1002,Z1002⟩,⟨Z2012,Z7406,Z2012,Z2012⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z233 65),Z4628,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1301 u91 91),Z6012,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2237 107),(R Z7669 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z501,Z5050,Z501,Z501⟩,⟨(R Z1513 u94 94),(R (R Z6784 u30 30) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3452⟩,⟨⟨(R Z746 u16 16),(R (R Z5253 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z7216,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 Z2646 60),Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4207 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R (R Z5665 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2063,(R (R Z7454 u30 30) u94 94),Z2063,Z2063⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4924,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1335,(R Z6286 u16 16),Z1335,Z1335⟩,⟨(R u107 Z2269 107),(R (R Z7739 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u107 Z556 107),(R Z5122 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1602,Z6907,Z1602,Z1602⟩,(R u113 Z2507 113),Z3503⟩,⟨⟨Z810,Z5306,Z810,Z810⟩,⟨Z1861,Z7283,Z1861,Z1861⟩,Z2681,Z3774⟩⟩,⟨⟨⟨Z156,(R (R Z4424 u27 27) u91 91),Z156,Z156⟩,⟨(R u22 Z1105 22),(R (R Z5689 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2177,(R (R (R Z7533 u30 30) u94 94) u104 104),Z2177,Z2177⟩,(R u62 Z2952 62)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4983,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1413,(R Z6468 u88 88),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨Z605,(R Z5149 u78 78),Z605,Z605⟩,⟨(R u128 Z1661 128),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2524 49),Z3609⟩,⟨⟨Z883,Z5372,Z883,Z883⟩,⟨(R u109 Z1918 109),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u62 (R u22 Z2749 22) 62),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5593 u27 27) u91 91),Z990,Z990⟩,⟨Z1986,(R (R Z7383 u16 16) u104 104),Z1986,Z1986⟩,Z2816⟩,⟨⟨(R u72 Z186 72),(R (R Z4499 u27 27) u91 91),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u22 Z1212 22),Z5807,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2223 43),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3067 60)⟩,⟨⟨Z472,Z5014,Z472,Z472⟩,⟨Z1477,Z6690,Z1477,Z1477⟩,(R u45 Z2336 45),Z3403⟩,⟨⟨(R u109 Z660 109),Z5207,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R (R Z7128 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2603 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z5646,Z1006,Z1006⟩,⟨(R Z2044 u104 104),(R Z7427 u88 88),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2841⟩,⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R Z1306 u91 91),(R Z6170 u16 16),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2241 107),(R Z7683 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z508 u78 78),(R Z5067 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1517 u94 94),(R (R Z6797 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2456 u64 64),Z3458⟩,⟨⟨Z752,Z5262,Z752,Z752⟩,⟨(R u107 Z1830 107),(R Z7227 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2661,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,(R (R Z5671 u27 27) u91 91),Z1039,Z1039⟩,⟨(R Z2074 u8 8),(R (R Z7458 u30 30) u94 94),(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u72 Z330 72),Z4936,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1342,(R (R Z6314 u30 30) u94 94),Z1342,Z1342⟩,⟨(R u107 Z2275 107),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3263⟩,⟨⟨Z579,(R (R (R Z5129 u27 27) u78 78) u91 91),Z579,Z579⟩,⟨(R u87 Z1612 87),(R Z6919 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2511 113),Z3545⟩,⟨⟨(R u72 Z820 72),Z5344,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1873,(R Z7297 u16 16),Z1873,Z1873⟩,(R u113 Z2713 113),Z3799⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4472 u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1114 22),(R (R Z5698 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2198,(R Z7568 u88 88),Z2198,Z2198⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4987,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u60 Z1429 60),Z6552,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),(R (R Z7792 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3324⟩,⟨⟨Z610,(R Z5160 u78 78),Z610,Z610⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6990,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2532 49),Z3615⟩,⟨⟨Z924,Z5385,Z924,Z924⟩,⟨(R u109 Z1931 109),(R (R Z7340 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2772,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4072,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,Z5611,Z994,Z994⟩,⟨(R Z1990 u104 104),(R Z7389 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u1 Z206 1),(R (R Z4511 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5831,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R Z7650 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z478,Z5022,Z478,Z478⟩,⟨(R Z1491 u30 30),Z6726,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2356 109),Z3420⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5241,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R Z7173 u16 16),Z1780,Z1780⟩,(R u113 Z2614 113),Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,(R (R Z5655 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2050,Z7434,Z2050,Z2050⟩,Z2847⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1311,(R Z6240 u16 16),Z1311,Z1311⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7701 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R u43 Z519 43),(R Z5079 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1576,(R Z6824 u88 88),Z1576,Z1576⟩,(R (R Z2460 u16 16) u64 64),Z3464⟩,⟨⟨Z764,Z5269,Z764,Z764⟩,⟨Z1841,(R Z7236 u88 88),Z1841,Z1841⟩,Z2670,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4268 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1082 87),(R (R Z5676 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7492 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4942,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1349,Z6364,Z1349,Z1349⟩,⟨(R u45 Z2301 45),(R (R Z7774 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1621 u91 91),(R (R Z6937 u30 30) u94 94),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u113 Z2515 113),Z3557⟩,⟨⟨(R Z826 u78 78),(R (R Z5353 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1885 u104 104),(R Z7303 u16 16),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2725 113),Z3825⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4480 u27 27) u91 91),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1187 87),Z5738,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2202,(R (R Z7588 u30 30) u94 94),Z2202,Z2202⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4993 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),(R (R Z6576 u30 30) u94 94),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2324 109),Z7844,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨Z614,(R Z5173 u78 78),Z614,Z614⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7001 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2552 113),Z3620⟩,⟨⟨Z933,Z5396,Z933,Z933⟩,⟨Z1953,(R Z7358 u16 16),Z1953,Z1953⟩,(R (R Z2784 u86 86) u126 126),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u27 27),Z5414,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1964,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1964,Z1964⟩,Z2801⟩,⟨⟨Z177,(R (R Z4490 u27 27) u91 91),Z177,Z177⟩,⟨(R u87 Z1192 87),Z5782,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2213 43),(R (R Z7600 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z4998 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1456,(R (R Z6586 u30 30) u94 94),Z1456,Z1456⟩,Z2329,Z3357⟩,⟨⟨(R u45 Z622 45),(R Z5189 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R (R Z7006 u30 30) u94 94),Z1755,Z1755⟩,(R u113 Z2557 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5624,Z999,Z999⟩,⟨(R Z1995 u104 104),(R Z7399 u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z227 65),Z4592,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z5976,Z1287,Z1287⟩,⟨(R u107 Z2233 107),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z495,Z5035,Z495,Z495⟩,⟨Z1507,(R Z6774 u16 16),Z1507,Z1507⟩,(R u45 (R u43 Z2394 43) 45),Z3437⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5250 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R (R Z7193 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 Z2633 60),Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4188 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R (R Z5662 u27 27) u91 91),Z1025,Z1025⟩,⟨Z2057,Z7449,Z2057,Z2057⟩,Z2859⟩,⟨⟨Z318,(R Z4915 u78 78),Z318,Z318⟩,⟨Z1322,(R (R Z6269 u16 16) u104 104),Z1322,Z1322⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7736 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3226⟩,⟨⟨(R u107 Z545 107),(R Z5087 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z6852 u30 30) u94 94),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,(R u49 Z2495 49),Z3496⟩,⟨⟨Z776,Z5281,Z776,Z776⟩,⟨Z1856,Z7255,Z1856,Z1856⟩,(R Z2678 u124 124),Z3769⟩⟩,⟨⟨⟨Z141,(R (R Z4421 u27 27) u91 91),Z141,Z141⟩,⟨(R u22 Z1099 22),(R (R Z5686 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2155,Z7526,Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u72 Z381 72),(R (R Z4979 u27 27) u91 91),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1357,(R Z6456 u88 88),Z1357,Z1357⟩,⟨(R u45 Z2311 45),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z599,(R Z5143 u78 78),Z599,Z599⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6961,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2520 113),Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5358 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,(R (R Z7320 u16 16) u88 88),Z1890,Z1890⟩,(R u62 Z2742 62),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z981 87),(R (R Z5590 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1975,(R (R Z7377 u16 16) u104 104),Z1975,Z1975⟩,(R Z2811 u23 23)⟩,⟨⟨Z181,(R (R Z4496 u27 27) u91 91),Z181,Z181⟩,⟨(R (R u87 Z1197 87) u88 88),Z5797,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2219 43),(R Z7633 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z463,Z5007,Z463,Z463⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z6596 u30 30) u94 94),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u45 Z2333 45),Z3385⟩,⟨⟨(R u45 Z634 45),Z5199,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z7073 u30 30) u94 94),Z1771,Z1771⟩,(R u49 Z2588 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,Z5638,Z1003,Z1003⟩,⟨Z2017,(R (R Z7414 u30 30) u94 94),Z2017,Z2017⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z237 65),Z4632,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1302 u91 91),(R (R Z6066 u30 30) u94 94),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2238 107),(R (R Z7673 u88 88) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z505,(R (R (R Z5061 u27 27) u78 78) u91 91),Z505,Z505⟩,⟨(R Z1514 u94 94),Z6788,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3454⟩,⟨⟨(R Z747 u16 16),(R (R Z5254 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z7217,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2648 60),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4208 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R (R Z5666 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2066,(R (R (R Z7455 u30 30) u94 94) u104 104),Z2066,Z2066⟩,Z2867⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4925 u27 27) u91 91),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1336,Z6296,Z1336,Z1336⟩,⟨(R u107 Z2270 107),(R Z7754 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z565,(R Z5126 u78 78),Z565,Z565⟩,⟨(R u87 Z1606 87),(R (R Z6908 u30 30) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2508 113),Z3505⟩,⟨⟨(R u72 Z811 72),(R (R Z5340 u27 27) u91 91),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1862,(R Z7293 u16 16),Z1862,Z1862⟩,(R u49 Z2682 49),Z3791⟩⟩,⟨⟨⟨Z161,Z4445,Z161,Z161⟩,⟨(R u22 Z1107 22),(R (R Z5693 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2178,(R (R Z7534 u30 30) u94 94),Z2178,Z2178⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4984,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1425,(R (R Z6472 u88 88) u104 104),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R Z7788 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩,⟨⟨Z606,(R Z5150 u78 78),Z606,Z606⟩,⟨(R u128 Z1670 128),(R Z6977 u88 88),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u49 Z2525 49),Z3610⟩,⟨⟨(R u22 Z894 22),Z5382,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 Z1924 109),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u62 (R u22 Z2752 22) 62),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R (R Z5594 u27 27) u91 91),Z991,Z991⟩,⟨Z1987,(R (R Z7384 u16 16) u104 104),Z1987,Z1987⟩,(R u87 Z2817 87)⟩,⟨⟨Z187,(R (R Z4500 u27 27) u91 91),Z187,Z187⟩,⟨(R u22 Z1214 22),Z5818,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2224 43),(R (R Z7646 u88 88) u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z474,Z5015,Z474,Z474⟩,⟨Z1480,Z6717,Z1480,Z1480⟩,(R u62 (R u45 Z2337 45) 62),Z3412⟩,⟨⟨(R u109 Z663 109),(R (R Z5235 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1776,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1776,Z1776⟩,(R u113 Z2604 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1007,Z5649,Z1007,Z1007⟩,⟨(R Z2046 u104 104),(R Z7429 u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2843⟩,⟨⟨Z256,Z4692,Z256,Z256⟩,⟨Z1307,(R (R Z6198 u30 30) u94 94),Z1307,Z1307⟩,⟨Z2242,(R (R Z7688 u30 30) u94 94),Z2242,Z2242⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z510 u78 78),(R Z5072 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1518,Z6801,Z1518,Z1518⟩,(R Z2457 u16 16),Z3460⟩,⟨⟨Z753,Z5263,Z753,Z753⟩,⟨Z1833,(R Z7228 u88 88),Z1833,Z1833⟩,Z2664,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4265 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R (R Z5672 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2075 u8 8),(R (R Z7459 u30 30) u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u72 Z331 72),Z4939,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1343,(R (R Z6316 u30 30) u94 94),Z1343,Z1343⟩,⟨(R u107 Z2277 107),(R (R Z7771 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z6920 u16 16) u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2512 113),Z3547⟩,⟨⟨(R u72 Z821 72),Z5347,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1878,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1878,Z1878⟩,(R u113 Z2714 113),Z3800⟩⟩,⟨⟨⟨Z165,(R (R Z4474 u27 27) u91 91),Z165,Z165⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z5701 u27 27) u91 91),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2199,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2199,Z2199⟩,(R u62 Z2965 62)⟩,⟨⟨(R u1 Z408 1),Z4990,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1430,(R (R Z6572 u30 30) u94 94),Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z7823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨Z611,(R Z5161 u78 78),Z611,Z611⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6992 u30 30) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2549 113),Z3616⟩,⟨⟨(R Z930 u86 86),Z5386,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1939,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1939,Z1939⟩,(R Z2781 u126 126),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4073 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z5616,Z995,Z995⟩,⟨(R Z1991 u104 104),(R Z7390 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2821⟩,⟨⟨(R u1 Z207 1),(R (R Z4512 u27 27) u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,Z5843,Z1254,Z1254⟩,⟨(R u107 Z2228 107),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z483,Z5023,Z483,Z483⟩,⟨Z1503,(R (R Z6739 u30 30) u94 94),Z1503,Z1503⟩,(R u109 Z2357 109),Z3432⟩,⟨⟨(R Z693 u16 16),Z5246,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1781,Z1781⟩,(R u113 Z2616 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4156 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,(R (R Z5656 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2051,(R (R Z7435 u30 30) u94 94),Z2051,Z2051⟩,Z2850⟩,⟨⟨(R u72 Z286 72),(R Z4911 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1315,(R (R Z6248 u16 16) u88 88),Z1315,Z1315⟩,⟨(R u43 Z2246 43),(R (R Z7703 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u43 Z521 43),(R Z5080 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,(R (R Z6839 u30 30) u94 94),Z1582,Z1582⟩,(R u128 Z2477 128),Z3465⟩,⟨⟨Z772,Z5270,Z772,Z772⟩,⟨Z1847,Z7238,Z1847,Z1847⟩,Z2673,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1083 87),(R (R Z5679 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7502 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z335 72),Z4943,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1353,Z6384,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,Z6942,Z1625,Z1625⟩,(R u113 Z2516 113),Z3559⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5354 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1886 u104 104),(R Z7305 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2726 113),Z3826⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4482 u27 27) u91 91),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1188 87),Z5760,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2203,Z7595,Z2203,Z2203⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z437 65),(R (R Z4994 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1434 u27 27),(R (R (R Z6577 u30 30) u94 94) u104 104),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R u109 Z2325 109),Z3339⟩,⟨⟨Z615,(R Z5177 u78 78),Z615,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7002 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2553 113),Z3632⟩,⟨⟨(R Z934 u86 86),Z5398,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1955,(R Z7360 u16 16),Z1955,Z1955⟩,(R (R Z2785 u86 86) u126 126),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z968 87),(R (R Z5587 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1965,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1965,Z1965⟩,Z2804⟩,⟨⟨(R u72 Z178 72),(R (R Z4491 u27 27) u91 91),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1193 87),Z5789,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨Z455,(R (R Z5001 u27 27) u91 91),Z455,Z455⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6588 u30 30) u94 94),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u45 Z2330 45),Z3359⟩,⟨⟨(R u45 Z628 45),Z5195,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1756,(R (R Z7007 u30 30) u94 94),Z1756,Z1756⟩,(R u113 Z2558 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z5628,Z1000,Z1000⟩,⟨Z2006,Z7401,Z2006,Z2006⟩,Z2830⟩,⟨⟨(R u65 Z231 65),Z4600,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1290,(R Z5984 u88 88),Z1290,Z1290⟩,⟨(R u107 Z2234 107),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z499,Z5038,Z499,Z499⟩,⟨Z1509,Z6779,Z1509,Z1509⟩,(R u45 (R u43 Z2395 43) 45),Z3439⟩,⟨⟨Z724,(R (R Z5251 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1802 43),Z7198,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u60 Z2636 60),Z3715⟩⟩,⟨⟨⟨Z87,(R (R Z4205 u27 27) u91 91),Z87,Z87⟩,⟨Z1029,(R (R Z5663 u27 27) u91 91),Z1029,Z1029⟩,⟨Z2060,Z7451,Z2060,Z2060⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4916 u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1323,(R Z6276 u16 16),Z1323,Z1323⟩,⟨(R u43 Z2251 43),(R (R Z7737 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1600 87),(R (R Z6853 u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2505 49),Z3498⟩,⟨⟨(R u72 Z808 72),Z5291,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1858,(R (R Z7261 u30 30) u94 94),Z1858,Z1858⟩,(R Z2679 u124 124),Z3771⟩⟩,⟨⟨⟨Z149,(R (R Z4422 u27 27) u91 91),Z149,Z149⟩,⟨(R u22 Z1101 22),(R (R Z5687 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2175,Z7527,Z2175,Z2175⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u72 Z384 72),Z4981,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1358 u94 94),(R (R (R Z6458 u30 30) u88 88) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2312 45),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z602,(R Z5147 u78 78),Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6962 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5359 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u62 (R u22 Z2743 22) 62),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u91 91),(R (R Z5591 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1976,(R Z7379 u16 16),Z1976,Z1976⟩,(R Z2812 u23 23)⟩,⟨⟨(R u72 Z184 72),(R (R Z4497 u27 27) u91 91),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5798,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2221 43),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z470,Z5011,Z470,Z470⟩,⟨(R Z1465 u124 124),(R Z6658 u104 104),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2334 45),Z3388⟩,⟨⟨(R u109 Z657 109),Z5202,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,Z7078,Z1772,Z1772⟩,Z2600,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5639,Z1004,Z1004⟩,⟨Z2018,(R Z7424 u88 88),Z2018,Z2018⟩,Z2834⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u91 91),(R (R Z6068 u30 30) u94 94),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2239 107),(R (R Z7676 u88 88) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z506 u78 78),(R Z5063 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1515 u94 94),Z6789,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3455⟩,⟨⟨(R Z748 u16 16),(R (R Z5257 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z7218 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2651,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),(R (R Z5667 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2072 u8 8),(R (R Z7456 u30 30) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u72 Z328 72),Z4926,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1337,(R Z6304 u88 88),Z1337,Z1337⟩,⟨(R u107 Z2272 107),(R Z7755 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z568,(R (R (R Z5127 u27 27) u78 78) u91 91),Z568,Z568⟩,⟨(R u87 Z1607 87),Z6915,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2509 113),Z3506⟩,⟨⟨(R u72 Z812 72),Z5342,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1863,(R Z7294 u16 16),Z1863,Z1863⟩,(R u113 Z2708 113),Z3793⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4452,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u22 Z1108 22),(R (R Z5694 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2193,(R (R Z7535 u30 30) u94 94),Z2193,Z2193⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4985,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),(R Z6476 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R (R Z7789 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩,⟨⟨Z608,(R Z5151 u78 78),Z608,Z608⟩,⟨(R (R Z1672 u88 88) u94 94),Z6982,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u49 Z2526 49),Z3613⟩,⟨⟨Z907,Z5383,Z907,Z907⟩,⟨(R u109 Z1925 109),(R (R Z7338 u16 16) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u62 (R u22 Z2754 22) 62),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5597 u27 27) u91 91),Z992,Z992⟩,⟨Z1988,(R (R Z7386 u16 16) u104 104),Z1988,Z1988⟩,Z2818⟩,⟨⟨Z191,(R (R Z4509 u27 27) u91 91),Z191,Z191⟩,⟨(R u22 Z1216 22),Z5819,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2225 43),(R Z7647 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z475,Z5016,Z475,Z475⟩,⟨(R Z1489 u30 30),(R Z6719 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2338 45),Z3417⟩,⟨⟨(R u109 Z664 109),Z5236,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1777,(R (R Z7140 u30 30) u94 94),Z1777,Z1777⟩,(R u113 Z2605 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z5653 u27 27) u91 91),Z1008,Z1008⟩,⟨(R Z2047 u104 104),(R Z7430 u88 88),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2844⟩,⟨⟨(R u22 Z267 22),Z4708,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1309,(R (R Z6200 u30 30) u94 94),Z1309,Z1309⟩,⟨(R u43 Z2243 43),Z7693,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R Z511 u78 78),(R Z5075 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R Z6809 u30 30) u94 94),Z1572,Z1572⟩,(R (R Z2458 u16 16) u64 64),Z3462⟩,⟨⟨Z758,Z5267,Z758,Z758⟩,⟨Z1837,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1837,Z1837⟩,Z2666,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4266 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R (R Z5674 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7470,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4940 u27 27) u91 91),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1347,Z6332,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1614,Z1614⟩,(R u113 Z2513 113),Z3550⟩,⟨⟨Z822,Z5348,Z822,Z822⟩,⟨Z1879,(R Z7300 u16 16),Z1879,Z1879⟩,(R u113 Z2718 113),Z3818⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4476 u27 27) u91 91),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1185 87),(R (R Z5704 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2200,Z7578,Z2200,Z2200⟩,Z2982⟩,⟨⟨(R u1 Z414 1),(R (R Z4991 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1431 60),(R (R Z6573 u30 30) u94 94),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2322 109),(R Z7835 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨Z612,(R Z5164 u78 78),Z612,Z612⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6997,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2550 113),Z3618⟩,⟨⟨(R Z931 u86 86),Z5389,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1943,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1943,Z1943⟩,(R (R Z2782 u86 86) u126 126),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4074 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z5618,Z996,Z996⟩,⟨(R Z1992 u104 104),(R Z7392 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1276 u27 27),Z5853,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2229 107),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨Z484,Z5025,Z484,Z484⟩,⟨Z1504,(R Z6764 u16 16),Z1504,Z1504⟩,(R u109 Z2360 109),Z3433⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5247 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R Z7186 u16 16),Z1782,Z1782⟩,(R u113 Z2617 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,(R (R Z5657 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2052,Z7442,Z2052,Z2052⟩,Z2852⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4912 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1316,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1316,Z1316⟩,⟨(R u43 Z2247 43),(R (R Z7733 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R u43 Z525 43),(R Z5081 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1588,(R (R Z6849 u30 30) u94 94),Z1588,Z1588⟩,(R Z2483 u104 104),Z3467⟩,⟨⟨Z773,Z5271,Z773,Z773⟩,⟨Z1849,(R (R Z7239 u30 30) u94 94),Z1849,Z1849⟩,(R Z2675 u124 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4284,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1093 u86 86),(R (R Z5681 u27 27) u91 91),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4944,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R Z1354 u94 94),(R Z6401 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨Z592,(R (R (R Z5137 u27 27) u78 78) u91 91),Z592,Z592⟩,⟨Z1630,(R Z6947 u88 88),Z1630,Z1630⟩,(R u113 Z2517 113),Z3560⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5355 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,(R (R Z7308 u16 16) u88 88),Z1887,Z1887⟩,Z2731,Z3827⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4484 u27 27) u91 91),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1189 87),Z5767,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2204,(R (R Z7597 u30 30) u94 94),Z2204,Z2204⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z4995 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R (R (R Z6580 u30 30) u94 94) u104 104),Z1450,Z1450⟩,(R u109 Z2326 109),Z3351⟩,⟨⟨Z616,(R Z5178 u78 78),Z616,Z616⟩,⟨Z1731,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1731,Z1731⟩,(R u113 Z2554 113),Z3633⟩,⟨⟨Z936,Z5402,Z936,Z936⟩,⟨Z1956,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1956,Z1956⟩,(R (R Z2786 u86 86) u126 126),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28237 ok28237)
