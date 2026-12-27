import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 134152767569980) (lf 57349)) (node (lf 303139) (lf 1135012667535654947) (lf 303139) (lf 303139)) (node (lf 35738221977645) (lf 756691605259616286) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564368537) (lf 1062965521945559082) (lf 14564368537) (lf 14564368537))) (node (node (lf 22541666230281) (lf 92363473354768) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289417) (lf 954857684640038928) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747322053) (lf 7527091329569755938856) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 792723703766220812) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080497671) (lf 109962102112284) (lf 2080497671) (lf 2080497671)) (node (lf 60477300588558) (lf 7084306412609045069848) (lf 60477300588558) (lf 60477300588558)) (node (lf 15772278987) (lf 7379517383576880857140) (lf 15772278987) (lf 15772278987)) (node (lf 8389500973) (lf 7674647256766074994708) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282175639) (lf 837768497676632116) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 918826688060915740) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535388905489) (lf 9298059835337991585850) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298262528114529304756) (lf 1098975077511102506) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204363) (lf 3178789) (lf 1071971067906097212) (lf 1204363)) (node (lf 95119098552453) (lf 83564762955792) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 7822230222052832739358) (lf 4362592315) (lf 4362592315)) (node (lf 2056413) (lf 116011631575108) (lf 2056413) (lf 2056413))) (node (node (lf 756688309476966532) (lf 116553869975568) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 837764100167843978) (lf 954863182198259728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302198343) (lf 7822338313941447966760) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 1062946278478807052) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 878304192522305566) (lf 1204243) (lf 1204243)) (node (lf 100617462112403) (lf 6715425574329711493144) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886871749) (lf 7822284277342989189172) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 96768029589540) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10268876937) (lf 1135006073083625524) (lf 10268876937) (lf 10268876937)) (node (lf 101717107974297) (lf 864790088797028380) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 64878971519064) (lf 104465954111550) (lf 64878971519064) (lf 64878971519064)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 102258473926672) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 9297996769550045495326) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 792723703497785352) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 878304192119652376) (lf 11476787339) (lf 11476787339)) (node (lf 486421748125089804) (lf 918844280247222288) (lf 486421748125089804) (lf 486421748125089804)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 860261) (lf 7674611224670521081870) (lf 860261) (lf 860261))) (node (node (lf 46730922074117) (lf 864783491928686632) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325524299827) (lf 7600896311467144855576) (lf 64325524299827) (lf 64325524299827)) (node (lf 8707854107422429315212) (lf 7379535399074901999670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7382859856) (lf 1062950678135930916) (lf 7382859856) (lf 7382859856))) (node (node (lf 3959676955) (lf 107214598307894) (lf 3959676955) (lf 3959676955)) (node (lf 67624193466427) (lf 918836583665713180) (lf 67624193466427) (lf 67624193466427)) (node (lf 9002984002601856041108) (lf 950340894631034892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 1071961176730878014) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 1134993975837704208) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526449) (lf 7379472340983537303592) (lf 12953526449) (lf 12953526449)) (node (lf 1876131) (lf 1044936277747367944) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136196747268) (lf 107213658325020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 918817891967795224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 7822284272944942678060) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 8781587005880947834894) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 918841537910636588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025317) (lf 756691601501437980) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071971074416656526) (lf 918834385984782390) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566517) (lf 801731997163995174) (lf 8389566517) (lf 8389566517))) (node (node (lf 423372451913875478) (lf 1135009369000722467) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 855786745484361882) (lf 954875276826345500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728663) (lf 1098994317488193556) (lf 1728663) (lf 1728663)) (node (lf 2056439) (lf 1044936280565940274) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 1044949475108126800) (lf 155659)) (node (lf 1351843) (lf 109964249792584) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 6862963501421172195358) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007709) (lf 14161477808) (lf 1007709) (lf 1007709))) (node (node (lf 79790579942186610048679940) (lf 107214463729680) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 837768490630152208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 7084387486198430908456) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 792724803277864972) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 116553869975580) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879678120) (lf 7822176175558769311768) (lf 11879678120) (lf 11879678120)) (node (lf 59928551710789) (lf 819754094670823476) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 1044936278552674324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282224791) (lf 864790088998453300) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 810742494416699420) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223433) (lf 927843784262795322) (lf 6510223433) (lf 6510223433)) (node (lf 974951) (lf 936849888971980842) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1099008059235991612) (lf 1597587)) (node (lf 125905424130181) (lf 810731499300257808) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 116011630624828) (lf 1728667) (lf 1728667))) (node (node (lf 900812294652502148) (lf 13087014928) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1053944578863022218) (lf 900822184887795728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 98531217785703672605851654) (lf 954855486422417448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 936849886958714892) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403094675) (lf 918841536971112478) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 7822230218754297856024) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724033677) (lf 7600959377255090946100) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1044931881579905060) (lf 7449927759) (lf 7449927759))) (node (node (lf 119309428007061) (lf 837769597188259894) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 98962489376796) (lf 106115288703145) (lf 106115288703145)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 130854233178222) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981128999074) (lf 113254932381712) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 864796144299327646) (lf 9298059819944828796958) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 792727002032717832) (lf 14832804045) (lf 14832804045))) (node (node (lf 7453250302387237781643) (lf 918817891968114712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 1135019264605519888) (lf 130304007577771) (lf 130304007577771)) (node (lf 3837319128084159971336) (lf 819749696624312364) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 128108608430249) (lf 936845489046421518) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83417800140907063963435012) (lf 927848736896958504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 7379562404179991855128) (lf 33538661720085) (lf 33538661720085)) (node (lf 4058707078566841499718) (lf 837769592691966006) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 7852679219) (lf 936838887815741476) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627475) (lf 864793387331960867) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 1135009369000722460) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 116007872462860) (lf 680007) (lf 680007)) (node (lf 563017031416119388) (lf 1071964475265761348) (lf 563017031416119388) (lf 563017031416119388)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222823) (lf 837761893560287248) (lf 101716705222823) (lf 101716705222823)) (node (lf 565315) (lf 9297933724652820332584) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1062924286098374664) (lf 1892515) (lf 1892515))) (node (node (lf 112159649513604) (lf 107213926793244) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449436199) (lf 1134990677302804504) (lf 7449436199) (lf 7449436199)) (node (lf 8560262138234951729288) (lf 900814489917128748) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 7010501419716539875348) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087250813060) (lf 954870334929666092) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296319140) (lf 837756396002066460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535523156041) (lf 954863183003811894) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 936849888703545382) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579279) (lf 900825483422728227) (lf 10671579279) (lf 10671579279)) (node (lf 1126002723126591642) (lf 1135020364117164060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108004269683425430) (lf 116009483075620) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023615) (lf 855781789896507442) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1044939574134423612) (lf 1138821)) (node (lf 1351717) (lf 112163273048140) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 7822194193255813709854) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007699) (lf 116012436815952) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209028) (lf 107214597963792) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3959791659) (lf 954862082686615568) (lf 3959791659) (lf 3959791659)) (node (lf 125907840311429) (lf 837761896110571560) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 8707628891700623392780) (lf 15638241477) (lf 15638241477))) (node (node (lf 113260302033030) (lf 13087014940) (lf 113260302033030) (lf 113260302033030)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 3984911095072614334532) (lf 7527109350565335220276) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 139104127590573) (lf 1098959680723976212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 396330512580509704) (lf 918841538447507508) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 7010591510958326464662) (lf 900814488306286620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 7527172407557188288576) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 8707718980185845383210) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 9002947964452679057476) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 954846689523597328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 7822239229252087496734) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867216195738) (lf 1098994320709419076) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 5033271307) (lf 878288798956634136) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 102261024309264) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 6862999537914772619308) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 8560145011103226118156) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 1134993975837745182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 7084369463003828371480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 828760198977306660) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969822186296669536392) (lf 864791188510081078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992488) (lf 900819985864507420) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311307415701) (lf 9298113888429124780108) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255266875) (lf 114361021104188) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 756691601501437968) (lf 1384489) (lf 1384489)) (node (lf 4362584124) (lf 9298086841542593069086) (lf 4362584124) (lf 4362584124)) (node (lf 794719) (lf 855780695350951944) (lf 794719) (lf 794719))) (node (node (lf 24740957888523) (lf 89620398997528) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390243469) (lf 1135023662652096528) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 7527109346167288709164) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 101164599705614) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 1134999473395925027) (lf 99516071190675) (lf 99516071190675)) (node (lf 522450545680990228) (lf 9298023787849274884120) (lf 522450545680990228) (lf 522450545680990228)) (node (lf 114912858300559) (lf 7600923349557583544374) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 8560226089090658467876) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 900827140340645946) (lf 33537050976269) (lf 33537050976269)) (node (lf 4501284810151336165402) (lf 954868679756480540) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 974871) (lf 950352989393338382) (lf 974871) (lf 974871)) (node (lf 563013732344234044) (lf 1098992670099800144) (lf 563013732344234044) (lf 563013732344234044)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222821) (lf 92365419511824) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 7379508369780556333096) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851))) (node (node (lf 112161729912964) (lf 107214597963804) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228177935) (lf 6862900447727854010392) (lf 4228177935) (lf 4228177935)) (node (lf 5302231115) (lf 9298077842039919706156) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 792727002838024212) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296204436) (lf 86867861291036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53331750412361) (lf 7527136375461634375738) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 8781587019075087368230) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014032031887) (lf 918841539252813888) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 6346436652957855711262) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385241) (lf 116010289283114) (lf 5973385241) (lf 5973385241)) (node (lf 2072769) (lf 1071954575231516722) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1044942872669356092) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135020368882270286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714816837451367415836) (lf 6862999530218191224862) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1007643) (lf 134154580000884) (lf 1007643) (lf 1007643))) (node (node (lf 92919001325701) (lf 107215269134352) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 864791188308672528) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412634141899923931268) (lf 7822284270745919422504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 855780695619387404) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 878294296917508126) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406334308386) (lf 7527046284777389129752) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 3984911095072614285324) (lf 9297996781644673400884) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 1135037413930598572) (lf 765702100633337892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268893333) (lf 954862082686738484) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 94564442800156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027423944) (lf 9298059838636526469184) (lf 14027423944) (lf 14027423944)) (node (lf 7986913385) (lf 97868346523698) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 92361661317136) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 7379535385880762466334) (lf 12953575611) (lf 12953575611)) (node (lf 8389402717) (lf 792711608869699592) (lf 8389402717) (lf 8389402717))) (node (node (lf 10403029131) (lf 774702703288090648) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 927847081589604368) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 774711505823563816) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898132676) (lf 954862083492184116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 9002812838871671652388) (lf 7449944145) (lf 7449944145))) (node (node (lf 1946378251) (lf 954863182198259747) (lf 1946378251) (lf 1946378251)) (node (lf 864792845361676440) (lf 100062001020956) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 134704470204565) (lf 116010289004552) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 134152230699068) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 837756396002066448) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 6641602578033813061672) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1062946278210371592) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 89620801110044) (lf 42334217707533) (lf 42334217707533)) (node (lf 792728653582860428) (lf 810731499300290584) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 9297996777246626889772) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1098956382189092878) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 864785690750451747) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 9298086838244058185752) (lf 99517816152213) (lf 99517816152213)) (node (lf 131405532717199) (lf 900819987475267638) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566579) (lf 96768163807270) (lf 8389566579) (lf 8389566579))) (node (node (lf 414364153013288972) (lf 954865386523361338) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 105015911211163) (lf 927851479636181020) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 116010289102868) (lf 2023641) (lf 2023641)) (node (lf 16980549869) (lf 1071986465498316908) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13745036271623) (lf 89620398407696) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160357) (lf 837764092583575568) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412128261) (lf 9297969753449839362088) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 792711609138135052) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080514063) (lf 105557411520540) (lf 2080514063) (lf 2080514063)) (node (lf 34087679344654) (lf 6346436649659320827928) (lf 34087679344654) (lf 34087679344654)) (node (lf 99740291179273090748661770) (lf 9298113870836938735660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501035) (lf 1062946279015677972) (lf 8389501035) (lf 8389501035))) (node (node (lf 3691175943) (lf 819754099167117364) (lf 3691175943) (lf 3691175943)) (node (lf 531458844581576742) (lf 819747494782369820) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53331750412305) (lf 9298023806540972556346) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513980628) (lf 855780697632653354) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1294488) (lf 954868679756505152) (lf 1294488) (lf 1294488)) (node (lf 68723570860085) (lf 7084306415907579953182) (lf 68723570860085) (lf 68723570860085)) (node (lf 729161) (lf 950363986388828202) (lf 729161) (lf 729161)) (node (lf 3195139) (lf 114361557975100) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1062953978012991550) (lf 90117)) (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 35738221977629) (lf 9297915704756752678942) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564270233) (lf 1071972721200316458) (lf 14564270233) (lf 14564270233))) (node (node (lf 40133852274697) (lf 107213658325008) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 94564442800144) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125907840344261) (lf 7822239234749645635624) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 738667308729532428) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301854223) (lf 109964249595932) (lf 5301854223) (lf 5301854223)) (node (lf 106114751766697) (lf 7379454317788934766616) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893197963) (lf 7527091336166825705524) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 9002812830075578630164) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546515) (lf 837768491234181172) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 954855485616750620) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 7822338323837052616762) (lf 6510223437) (lf 6510223437)) (node (lf 1135041811574325428) (lf 8707664936990316838954) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1062977062656868412) (lf 1335435)) (node (lf 125905692598437) (lf 711652306021711888) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 810734800788160542) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 116012436881488) (lf 1810587) (lf 1810587))) (node (node (lf 900803497552822404) (lf 116559171977232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053944578930204834) (lf 100062001020944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6912811079) (lf 918826689403387944) (lf 6912811079) (lf 6912811079)) (node (lf 7047274567) (lf 1071953477733564428) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422724115) (lf 864780749256523806) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 6862999526919656341528) (lf 133602945179827) (lf 133602945179827)) (node (lf 112713566560397) (lf 864790090944610356) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 855780697230000164) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 1135006070465912884) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719529) (lf 900818886352863260) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990867) (lf 7822347334334842257472) (lf 1990867) (lf 1990867)) (node (lf 7919698008) (lf 114361558761552) (lf 7919698008) (lf 7919698008)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 105557411463184) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325111) (lf 7379562407478526738462) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7674584199774221926408) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 13624270987) (lf 13624270987)) (node (lf 486421748125040652) (lf 1135017065582231568) (lf 486421748125040652) (lf 486421748125040652)) (node (lf 57729796874249) (lf 7379517379178834346028) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 101166882078734) (lf 860233) (lf 860233))) (node (node (lf 46732801155093) (lf 878307491728326696) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 7822257240352062128152) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 7527109351664846848054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7382827088) (lf 1071957877390688292) (lf 7382827088) (lf 7382827088))) (node (node (lf 10671579283) (lf 1135007169977434147) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 927843783054671900) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002017000365523092) (lf 950352989259120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 1098982774495150142) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335525) (lf 774711497837576208) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953526449) (lf 7527046293573482151976) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 882780298319200264) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 94560953065500) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693858444) (lf 927825091356753944) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262142083443769540) (lf 864785692898099244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 6567779561946705330196) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087250813074) (lf 927848737165393964) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025301) (lf 774706000279355420) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074416623758) (lf 9298077847537477845046) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564565) (lf 7010564480006927826982) (lf 7852564565) (lf 7852564565))) (node (node (lf 423372451913875470) (lf 1135009371618508858) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 1126004372998078634) (lf 112156629106716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623)) (node (lf 2056431) (lf 1062950679075455026) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 1071971072872398928) (lf 548875)) (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 68723839311901) (lf 7084324430306089467934) (lf 68723839311901) (lf 68723839311901)) (node (lf 761883) (lf 14161412156) (lf 761883) (lf 761883))) (node (node (lf 79791760605864921497911300) (lf 100059182293008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 864790088797028368) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907571875973) (lf 7379535391378320605224) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 8560036924712169029644) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394254614662) (lf 116559171977244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12886352044) (lf 756688306724732952) (lf 12886352044) (lf 12886352044)) (node (lf 42336231399437) (lf 9297978767246163886132) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1098979474081218580) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282159239) (lf 878307492533633076) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 819749693805658140) (lf 135802102669479) (lf 135802102669479)) (node (lf 53331750363153) (lf 954865382027067450) (lf 53331750363153) (lf 53331750363153)) (node (lf 974903) (lf 1062950678538584106) (lf 974903) (lf 974903)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8781587032269226901566) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 819738698689216528) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341815) (lf 7379517371482252951582) (lf 4228341815) (lf 4228341815)) (node (lf 2056395) (lf 129756532932668) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 138549404860432) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 918836583665713168) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 9298113868637915480104) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1062950676525318156) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 927848736225869854) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 810731502253277208) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306960662733) (lf 7822320306140008218676) (lf 130306960662733) (lf 130306960662733)) (node (lf 909415) (lf 1062946280089419812) (lf 909415) (lf 909415))) (node (node (lf 12416393353) (lf 878304194132918326) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 1135006070465789980) (lf 106115288703129) (lf 106115288703129)) (node (lf 4280059004650550607940) (lf 1135012667535917120) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 8389615723) (lf 134152768061556) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 116553869918224) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1581121) (lf 7822338308443889827870) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 7674611221371986198536) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 918841536568459288) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 113256140750864) (lf 95119232770189) (lf 95119232770189)) (node (lf 3837319128084159954952) (lf 9297978762848117375020) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 128108474212521) (lf 1062946278613024782) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840614172431630340) (lf 954855485616971816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 7527136356769936703512) (lf 64325524299813) (lf 64325524299813)) (node (lf 3468348217263261270030) (lf 9297996782744185028662) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 4501537042520552914994) (lf 1062939679261163556) (lf 4501537042520552914994) (lf 4501537042520552914994))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 2287666513556575436826) (lf 900825483422728220) (lf 2287666513556575436826) (lf 2287666513556575436826)) (node (lf 974931) (lf 950367282910494732) (lf 974931) (lf 974931)) (node (lf 563017031416119356) (lf 1044949474571255888) (lf 563017031416119356) (lf 563017031416119356)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 864783491727163408) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 6715425583125804515368) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 7674701293364533772296) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 98966985670684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210703) (lf 6198817661073102192664) (lf 4228210703) (lf 4228210703)) (node (lf 8560262142083443769480) (lf 9298059827641410191404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 7674584206371291693076) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 94568939520044) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 864777994168942620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53331750412365) (lf 9298113876334496874550) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576213) (lf 1044936279760633894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12819095707) (lf 900825489529700416) (lf 12819095707) (lf 12819095707)) (node (lf 9224227823600260169882) (lf 116554675683356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 950352991003951142) (lf 6510288981) (lf 6510288981)) (node (lf 1958079) (lf 882803388063383602) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1062953972912341052) (lf 1204357)) (node (lf 29140078370853) (lf 1135019269370642508) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570745373) (lf 774706003769131038) (lf 68723570745373) (lf 68723570745373)) (node (lf 679963) (lf 127557510234216) (lf 679963) (lf 679963))) (node (node (lf 92919001325703) (lf 107214866432016) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959775243) (lf 98962489376784) (lf 3959775243) (lf 3959775243)) (node (lf 125908377182341) (lf 9297996775047603634216) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 801737500090843148) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 138551552344092) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 6862963498122637312024) (lf 32439284441139) (lf 32439284441139)) (node (lf 3394561239868911419404) (lf 7600896326860307644468) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 130307497500845) (lf 8560226080294565445652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48380189523988) (lf 927848737702264884) (lf 48380189523988) (lf 48380189523988)) (node (lf 9076653869361651925158) (lf 918828887084204060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912791199944) (lf 7600959383852160712768) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023655) (lf 8707800044979138199594) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 83569326358544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11732417495893935570974) (lf 819742000042917918) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810525) (lf 1099008065611399276) (lf 1810525) (lf 1810525))) (node (node (lf 2885804043) (lf 878294296514854936) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 1135009369000722448) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165191) (lf 7084360466799689891884) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 8707718963693170966540) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 8929061901273753084066) (lf 7527091320773662916632) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121509793800333) (lf 918833286473154612) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877774) (lf 801730897652367396) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 918834384642424860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704738771093) (lf 1135019264605683788) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072827) (lf 127555160834108) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 774706000279355408) (lf 22542605918217) (lf 22542605918217)) (node (lf 532542) (lf 954849988864278558) (lf 532542) (lf 532542)) (node (lf 778319) (lf 882802293115224072) (lf 778319) (lf 778319))) (node (node (lf 15944059559941) (lf 107212585041944) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577765) (lf 138546787385360) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 7600896322462261133356) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541313192) (lf 936849887092932622) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108257235091) (lf 1135014319756378152) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 9298059816646293913624) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967751) (lf 7822284278442500816950) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 8707800041680603316260) (lf 16846315699) (lf 16846315699))) (node (node (lf 270231922305826828) (lf 918841538850160698) (lf 270231922305826828) (lf 270231922305826828)) (node (lf 4501275802401721630746) (lf 105559559241756) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 4353854988144442130454) (lf 116010825924622) (lf 4353854988144442130454) (lf 4353854988144442130454)) (node (lf 16980599029) (lf 1062977067220303976) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 1134999473395925008) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 7527082322370501181480) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 102258473984028) (lf 1171471) (lf 1171471)) (node (lf 7449600039) (lf 7526983234382605828120) (lf 7449600039) (lf 7449600039)) (node (lf 7181279307) (lf 7822347323339725979692) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 101166882127892) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080563219) (lf 1135001672419401772) (lf 2080563219) (lf 2080563219)) (node (lf 1499191) (lf 1134993975837704220) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 7600923351756606799930) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461493) (lf 801737502104109098) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 855771350710796430) (lf 927848738507571264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311931) (lf 6641584558137745408030) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288969) (lf 950357389318963242) (lf 6510288969) (lf 6510288969)) (node (lf 2064576) (lf 1098976173398392882) (lf 2064576) (lf 2064576))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1062957271447273532) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 116561319559252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95509714830349899516968988) (lf 7379508364282998194206) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 4501428942933141831706) (lf 116010422599730) (lf 4501428942933141831706) (lf 4501428942933141831706))) (node (node (lf 110511187370117) (lf 109964249595920) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 900819985864507408) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670170696942895236) (lf 864783493874843688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 882802293383659532) (lf 16443547845) (lf 16443547845))) (node (node (lf 43981606076428) (lf 878300893987373086) (lf 43981606076428) (lf 43981606076428)) (node (lf 92487031301390908245950482) (lf 7822194189957278826520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082885) (lf 7379562419573154644020) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 7674611236765148987428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 954870335466537012) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 1135001672419213340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 7600977398250670227520) (lf 696403) (lf 696403)) (node (lf 64878971519064) (lf 936846590839750706) (lf 64878971519064) (lf 64878971519064)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 4630618117) (lf 4630618117)) (node (lf 3691323431) (lf 94560953008144) (lf 3691323431) (lf 3691323431)) (node (lf 106115691372703) (lf 7527109338470707314718) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321693) (lf 7674485120582419595272) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 810737553325326360) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723173) (lf 954868679756480528) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 810742497369554988) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8707800028486463782924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496389) (lf 878304193193394216) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 7084387477402337886232) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 9298113875234985246772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 101166076100644) (lf 7315726417) (lf 7315726417))) (node (node (lf 3959660571) (lf 954863182198366262) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1135007169977434140) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 950357387037261832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 936853187909517374) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 57177356419108) (lf 900806791724777488) (lf 57177356419108) (lf 57177356419108)) (node (lf 12953575601) (lf 6715389554328785485864) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 107212987154460) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907620) (lf 819738698689249304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 7379562415175108132908) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 7674701296663068655630) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 954846690329395224) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532684431) (lf 9298059833138968330294) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679253) (lf 855780697364217894) (lf 7852679253) (lf 7852679253))) (node (node (lf 414364153013239820) (lf 954865381221621818) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 138001528610987) (lf 954873077803057180) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 950357387842568212) (lf 1777815) (lf 1777815)) (node (lf 16980549853) (lf 1099008063262589036) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 22541129293831) (lf 107212584452112) (lf 22541129293831) (lf 22541129293831)) (node (lf 128104447385737) (lf 864785690750451728) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 6863008542915004121128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 792714907673067532) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 105564055535644) (lf 43432789811215) (lf 43432789811215)) (node (lf 60477300621350) (lf 6641584554839210524696) (lf 60477300621350) (lf 60477300621350)) (node (lf 13893214411) (lf 1135001672419639340) (lf 13893214411) (lf 13893214411)) (node (lf 7315742797) (lf 828760197903564820) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268893331) (lf 819754092724666420) (lf 10268893331) (lf 10268893331)) (node (lf 531458844581576726) (lf 837761893560287260) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 5436465169) (lf 7600959380553625829434) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980596) (lf 882802295396925482) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12886196376) (lf 954870336271843392) (lf 12886196376) (lf 12886196376)) (node (lf 33539064438813) (lf 7379454321087469649950) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973286937) (lf 950367284923760682) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 127555697705020) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 1071961177267748926) (lf 90119)) (node (lf 352291) (lf 927851487487967304) (lf 352291) (lf 352291)) (node (lf 68723839311925) (lf 6641602572536254922782) (lf 68723839311925) (lf 68723839311925)) (node (lf 119311240331416) (lf 1098994318964588586) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 40134926016521) (lf 98959536447504) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 1135001672419213328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713432342661) (lf 819747497601056808) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 7674584201973245181964) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 112163272884252) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944616) (lf 7527028270378879615000) (lf 105564995944616) (lf 105564995944616)) (node (lf 8634004080183119200394) (lf 7600878312461798129716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 101165002358804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159251) (lf 864790088797028387) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 92365419511836) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750395921) (lf 9298077849736501100602) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 101166478753834) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1071984262045827132) (lf 1597579)) (node (lf 99517145063557) (lf 756688302966505488) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 9297969747952281223198) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 129756533555308) (lf 1728715) (lf 1728715))) (node (node (lf 900812293645844612) (lf 116553870237712) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1053936882281627786) (lf 1135007169977434128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302181895) (lf 9298077839840896450600) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 1098975075497836556) (lf 7047274535) (lf 7047274535))) (node (node (lf 3025491222364862709779) (lf 878307491057238046) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102816485367955) (lf 7379508360984463310872) (lf 102816485367955) (lf 102816485367955)) (node (lf 130305886871693) (lf 9298023803242437673012) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 882802294994272292) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563877013) (lf 1135014320561684532) (lf 14563877013) (lf 14563877013)) (node (lf 106115288719513) (lf 918833285130780700) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728659) (lf 927847082797678656) (lf 1728659) (lf 1728659)) (node (lf 7785480280) (lf 127555698294888) (lf 7785480280) (lf 7785480280)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 109955994845200) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325087) (lf 7822284265248361283614) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 792724803009429512) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476885643) (lf 878307490654584856) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 927853678659469328) (lf 97318390292645) (lf 97318390292645)) (node (lf 3837319128084159971396) (lf 7527091331768779194412) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 860201) (lf 96766553194510) (lf 860201) (lf 860201))) (node (node (lf 46731190509573) (lf 900827139132686376) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 837753100017549336) (lf 64324987412517) (lf 64324987412517)) (node (lf 1695823) (lf 7600896327959819272246) (lf 1695823) (lf 1695823)) (node (lf 7248609360) (lf 1098979475154960420) (lf 7248609360) (lf 7248609360))) (node (node (lf 10671579275) (lf 1135007169977540662) (lf 10671579275) (lf 10671579275)) (node (lf 33539064422427) (lf 954865381221548060) (lf 33539064422427) (lf 33539064422427)) (node (lf 974937) (lf 116010289037324) (lf 974937) (lf 974937)) (node (lf 2072701) (lf 1044942877501489220) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 810740295393411088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581241) (lf 7822194198753371848744) (lf 1581241) (lf 1581241)) (node (lf 1990887) (lf 936823494652952584) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 94568939094044) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 954846689523630104) (lf 4228210727) (lf 4228210727)) (node (lf 7969930299079227113608) (lf 9298023798844391161900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 828752501322055700) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230218758660702340) (lf 954857684640038947) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 810734797835190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071970524325265550) (lf 7822347328837284118582) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852433461) (lf 101166210318374) (lf 7852433461) (lf 7852433461))) (node (node (lf 423372451913842702) (lf 1135009369000796218) (lf 423372451913842702) (lf 423372451913842702)) (node (lf 1126004372998078618) (lf 954876376337989660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 116010289233956) (lf 1630359) (lf 1630359)) (node (lf 2056383) (lf 1071957878330212402) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1099005864776204392) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 927853686511222860) (lf 1400995) (lf 1400995)) (node (lf 33538661785629) (lf 7379472335485979164702) (lf 33538661785629) (lf 33538661785629)) (node (lf 778315) (lf 116011228856382) (lf 778315) (lf 778315))) (node (node (lf 79791760605869319544422404) (lf 100066497314832) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118009301034107016) (lf 900818886352863248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377247941) (lf 7527109343968265453608) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 792727002301153292) (lf 15906709733) (lf 15906709733))) (node (node (lf 113259295359110) (lf 116561319460892) (lf 113259295359110) (lf 113259295359110)) (node (lf 12886352040) (lf 9297915701458217795608) (lf 12886352040) (lf 12886352040)) (node (lf 44535388872717) (lf 7084387492795500675124) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 855765297222090772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 900818886352863267) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 837764092583575580) (lf 105015642841255) (lf 105015642841255)) (node (lf 5436416017) (lf 9298113878533520130106) (lf 5436416017) (lf 5436416017)) (node (lf 7986896951) (lf 1071957877793341482) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8560226106682844512324) (lf 1089541)) (node (lf 125906229502117) (lf 837753097467133968) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 7527091324072197799966) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 134154579509308) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 138551552344080) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 927843783054671888) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503794375) (lf 1134999473396383784) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1098979473544347660) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 9297969744653746339864) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510062301325) (lf 900818887963639860) (lf 121510062301325) (lf 121510062301325)) (node (lf 909391) (lf 1071953479344177188) (lf 909391) (lf 909391))) (node (node (lf 14563877001) (lf 864791188308672547) (lf 14563877001) (lf 14563877001)) (node (lf 101716973658265) (lf 837769590141796380) (lf 101716973658265) (lf 101716973658265)) (node (lf 3394597273064513765396) (lf 927853679867445324) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 8389615675) (lf 104465416306748) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 6442680336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362584124) (lf 9298077834343338311710) (lf 4362584124) (lf 4362584124)) (node (lf 16980353229) (lf 101166882029576) (lf 16980353229) (lf 16980353229))) (node (node (lf 15944059559947) (lf 927848735823216664) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 1135020364117164048) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 7084387488397454164012) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 1098975075632054286) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371454885892) (lf 954870334661230632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 7822284261949826400280) (lf 64325524299797) (lf 64325524299797)) (node (lf 4058707078566841499662) (lf 7379562420672666271798) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 16577896691) (lf 1098968476816998436) (lf 16577896691) (lf 16577896691))) (node (node (lf 837756402512576650) (lf 864793387533336634) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4501284810151336230954) (lf 918839882200645660) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 974919) (lf 1062965519932293132) (lf 974919) (lf 974919)) (node (lf 563017031415988284) (lf 1062963873080770640) (lf 563017031415988284) (lf 563017031415988284)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 900812289282998288) (lf 128104984289447) (lf 128104984289447)) (node (lf 614467) (lf 6862999535715749363752) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315))) (node (node (lf 112161729912970) (lf 107214463729692) (lf 112161729912970) (lf 112161729912970)) (node (lf 7449600043) (lf 6346391613663047041048) (lf 7449600043) (lf 7449600043)) (node (lf 8560262142083443753096) (lf 7822338316140471222316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 9002749779680795328532) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080579607) (lf 107213927219244) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 900806791724777500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465229) (lf 1135007169977778230) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 855775192826740774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546511) (lf 900827140743299136) (lf 10671546511) (lf 10671546511)) (node (lf 35738222026805) (lf 1135023662652096540) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973385289) (lf 116010289250342) (lf 5973385289) (lf 5973385289)) (node (lf 16846348479) (lf 936846584397135922) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1098982770468175932) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 954876383787122766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95507501207548606221221916) (lf 9297933719155262193694) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1007691) (lf 129756533489772) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 105557411520528) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181131819) (lf 1135006070465789968) (lf 7181131819) (lf 7181131819)) (node (lf 8412670172896167502018) (lf 7379562412976084877352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 101166882062348) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 756691601501478942) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284424723) (lf 7084324427007554584600) (lf 32439284424723) (lf 32439284424723)) (node (lf 3984857050227617071116) (lf 7822257255745224917044) (lf 3984857050227617071116) (lf 3984857050227617071116)) (node (lf 139104127393965) (lf 792724804888477732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48380189523976) (lf 954862082686615587) (lf 48380189523976) (lf 48380189523976)) (node (lf 9076653869361651925142) (lf 927836086473162780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027440332) (lf 7822320312737077985344) (lf 14027440332) (lf 14027440332)) (node (lf 2023607) (lf 8781587021274110623786) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 9003056057440805912656) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1134990677302771728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691405495) (lf 9297978755151535980574) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 792710509358055432) (lf 6510321749) (lf 6510321749))) (node (node (lf 5033517067) (lf 774702701744513048) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 900825483422728208) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503777927) (lf 7379508371979579588652) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 8781505939988143390732) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 1134993975838007326) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 7600878297068635340824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 7010564478907416199204) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080612379) (lf 918841538581725238) (lf 2080612379) (lf 2080612379)) (node (lf 833265998702641304) (lf 927841584031383580) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 134705007206597) (lf 1135023662652194900) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 129754184122428) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 810734797835190288) (lf 57727112241189) (lf 57727112241189)) (node (lf 532540) (lf 9298113863140357341214) (lf 532540) (lf 532540)) (node (lf 778271) (lf 936845488643768328) (lf 778271) (lf 778271))) (node (node (lf 24740957921293) (lf 1134996726496591896) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 756688302966538264) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 7822257251347178405932) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108407095464) (lf 1098979473678565390) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 7822338305145354944536) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405666967695) (lf 864791190456238134) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 8781587017975575740452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 414347110381682700) (lf 927848738104918074) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 105015911276715) (lf 1135012667535654940) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 950349691261059092) (lf 1777875) (lf 1777875)) (node (lf 16980599021) (lf 1071984266475061352) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 810742494416699408) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8781587002582412951560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973579) (lf 102265520603164) (lf 1140973579) (lf 1140973579)) (node (lf 7449403407) (lf 7822131139562495524888) (lf 7449403407) (lf 7449403407)) (node (lf 5167996939) (lf 9298086849239174463532) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 96766955847700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563207) (lf 1135014320024813612) (lf 2080563207) (lf 2080563207)) (node (lf 34638307680295) (lf 774711497837576220) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523123217) (lf 7822284280641524072506) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664330421) (lf 101166882308138) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12953313433) (lf 954868679756480547) (lf 12953313433) (lf 12953313433)) (node (lf 33539064504365) (lf 6715371534432717832222) (lf 33539064504365) (lf 33539064504365)) (node (lf 794713) (lf 116010826154026) (lf 794713) (lf 794713)) (node (lf 3162371) (lf 8707718984583891894322) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1044949469739221052) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 950363986925699122) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111941) (lf 112163272884240) (lf 110512261111941) (lf 110512261111941)) (node (lf 129204227498123) (lf 918834384642424848) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412670172895966150788) (lf 900812290893873192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 936845488912203788) (lf 16443547813) (lf 16443547813))) (node (node (lf 43981606076424) (lf 819744752982736926) (lf 43981606076424) (lf 43981606076424)) (node (lf 92487031319405306755432466) (lf 774702705234247704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306155323595) (lf 7527136372163099492404) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 8707628904894762926116) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893321) (lf 107214464090164) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 819754091852234780) (lf 106115288719541) (lf 106115288719541)) (node (lf 679955) (lf 7822338327135587500096) (lf 679955) (lf 679955)) (node (lf 7919796328) (lf 1062947380406353970) (lf 7919796328) (lf 7919796328)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 6912663591) (lf 98959536390160) (lf 6912663591) (lf 6912663591)) (node (lf 12953575607) (lf 7822257243650597011486) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 792714907404632072) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 105559559241744) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 9297969755648862617644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7674512145478718750734) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 864783491727163427) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834789) (lf 7379535382582227583000) (lf 33538661834789) (lf 33538661834789)) (node (lf 8707800064226900869260) (lf 1135006070466150452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 60480388137040) (lf 855785095276511268) (lf 60480388137040) (lf 60480388137040))) (node (node (lf 2080595987) (lf 954870335600754742) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399027) (lf 864793387331960860) (lf 34638710399027) (lf 34638710399027)) (node (lf 8117540287063797563540) (lf 116007604027400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 1044939578966605886) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 57177356419080) (lf 918821190502694928) (lf 57177356419080) (lf 57177356419080)) (node (lf 12953575601) (lf 6862963506918730334248) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 101164197052424) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 92361661374492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 837753097467166744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 7527136367765052981292) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 8560226076996030562318) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283269) (lf 864785690951942188) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 9298113859841822457880) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074416656582) (lf 7600977392753112088630) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566565) (lf 936845490657034278) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 109957605818396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 116008409333780) (lf 1728711) (lf 1728711)) (node (lf 16980484317) (lf 101167015624754) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 22541666164743) (lf 13086457872) (lf 22541666164743) (lf 22541666164743)) (node (lf 101716705222793) (lf 900814488306286608) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 7674512144379207122956) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 105557613084700) (lf 5301739535) (lf 5301739535)) (node (lf 60475958411278) (lf 6715371531134182948888) (lf 60475958411278) (lf 60475958411278)) (node (lf 15772262603) (lf 6863008549512073887796) (lf 15772262603) (lf 15772262603)) (node (lf 8389501029) (lf 801722101559345172) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671562903) (lf 878301994975412276) (lf 10671562903) (lf 10671562903)) (node (lf 531454995955236886) (lf 864783491727163420) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53331750395977) (lf 7822320309438543102010) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513849524) (lf 1044931881982558250) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1573022) (lf 105564055797824) (lf 1573022) (lf 1573022)) (node (lf 68723570860077) (lf 7527028273677414498334) (lf 68723570860077) (lf 68723570860077)) (node (lf 729113) (lf 950373881993625642) (lf 729113) (lf 729113)) (node (lf 3252619) (lf 129754720993340) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 936856486981271620) (lf 548871)) (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 35738221912093) (lf 6715389548831227346974) (lf 35738221912093) (lf 35738221912093)) (node (lf 761931) (lf 116010423550002) (lf 761931) (lf 761931))) (node (node (lf 40134926082057) (lf 98960543219728) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 819754091852234768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377215173) (lf 9297978760649094119464) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955783) (lf 113262784528412) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944616) (lf 7600815246673852039192) (lf 105564995944616) (lf 105564995944616)) (node (lf 1679437) (lf 7822239241346715402292) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 936849887495585812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546503) (lf 864790095440904244) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 1134999473395925020) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436448785) (lf 7822347331036307374138) (lf 5436448785) (lf 5436448785)) (node (lf 974963) (lf 855785095679164458) (lf 974963) (lf 974963)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1071986461069115452) (lf 1335443)) (node (lf 125906229469349) (lf 774702701744422928) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356211743) (lf 6863008537417445982238) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 116011227922492) (lf 2056403) (lf 2056403))) (node (node (lf 900812294652502150) (lf 116561319460880) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8633913990596238000266) (lf 864793387331960848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6912794631) (lf 9298086847040151207976) (lf 6912794631) (lf 6912794631)) (node (lf 7449927719) (lf 101164465487884) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 7527082313574408159256) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306155323589) (lf 7527172400960118521908) (lf 130306155323589) (lf 130306155323589)) (node (lf 909419) (lf 936845490522816548) (lf 909419) (lf 909419))) (node (node (lf 101715094446217) (lf 837769590141796387) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 954862082686615580) (lf 101717107875993) (lf 101717107875993)) (node (lf 1744981) (lf 954868680561950784) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 129754721550444) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 819747502366670982) (lf 112155286536208) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12819292319) (lf 9298023791147809767454) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 7674593206973476683784) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624500363) (lf 918817891967852568) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 112156629106704) (lf 97318390292621) (lf 97318390292621)) (node (lf 3246987285079943315464) (lf 7822239236948668891180) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 7047028777) (lf 855780695753605134) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801187861) (lf 918841537642201128) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 9297996766251510611992) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 7822257256844736544822) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 855774093315112996) (lf 1990771) (lf 1990771))) (node (node (lf 12550660251) (lf 1135014320695902262) (lf 12550660251) (lf 12550660251)) (node (lf 67624059232299) (lf 102261024309276) (lf 67624059232299) (lf 67624059232299)) (node (lf 729111) (lf 116010825908236) (lf 729111) (lf 729111)) (node (lf 68727329366077) (lf 1062957276011003972) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 819747494782369808) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581233) (lf 774711501327269928) (lf 1581233) (lf 1581233)) (node (lf 1892547) (lf 1044909887320457224) (lf 1892547) (lf 1892547))) (node (node (lf 94567463469188) (lf 94562496643100) (lf 94567463469188) (lf 94567463469188)) (node (lf 2886000655) (lf 83569326391320) (lf 2886000655) (lf 2886000655)) (node (lf 8560226109437932765320) (lf 7527172396562072010796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 738671706776043540) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 954857684640227372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 819741997224149020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1712209) (lf 9298086854736732602422) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 855785095410728998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579287) (lf 1135014320964337722) (lf 10671579287) (lf 10671579287)) (node (lf 1126004372998013082) (lf 113256140750876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 950357388916310052) (lf 2023575) (lf 2023575)) (node (lf 2023663) (lf 1098979476094484530) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 936853181466918972) (lf 1106053)) (node (lf 1466531) (lf 954875284275494988) (lf 1466531) (lf 1466531)) (node (lf 68723570810925) (lf 7527046288075924013086) (lf 68723570810925) (lf 68723570810925)) (node (lf 680011) (lf 116011631509572) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209030) (lf 100060054863888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 918833285130780688) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 7822257249148155150376) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 765688906493804556) (lf 16443580645) (lf 16443580645))) (node (node (lf 113260302033034) (lf 10939531292) (lf 113260302033034) (lf 113260302033034)) (node (lf 105564995944616) (lf 6641602569237720039448) (lf 105564995944616) (lf 105564995944616)) (node (lf 59928551661581) (lf 7379535397975390371892) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 936830091722719252) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13745371906056) (lf 900818886352986164) (lf 13745371906056) (lf 13745371906056)) (node (lf 100617327796375) (lf 864785690750451740) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223377) (lf 1135009369001033786) (lf 6510223377) (lf 6510223377)) (node (lf 2023667) (lf 1062942977796046890) (lf 2023667) (lf 2023667)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8707800059272789360708) (lf 872488965)) (node (lf 6641602578041397330052) (lf 864774695634010128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 7600878300367170224158) (lf 4228341791) (lf 4228341791)) (node (lf 2056347) (lf 1062965523690389572) (lf 2056347) (lf 2056347))) (node (node (lf 2885787659) (lf 107212584484888) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 954865381221548048) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 6715425585324827770924) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1062926485121630220) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 107212987695134) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 6863008534118911098904) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306155323533) (lf 9298059832039456702516) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943823) (lf 1098975077108449316) (lf 16040943823) (lf 16040943823))) (node (node (lf 14564139161) (lf 864791194952532022) (lf 14564139161) (lf 14564139161)) (node (lf 106115288604825) (lf 864791188308672540) (lf 106115288604825) (lf 106115288604825)) (node (lf 4280059004650550607892) (lf 954875277631717452) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 8255332411) (lf 107763951239228) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 138546786828304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362584124) (lf 7822347315643144585246) (lf 4362584124) (lf 4362584124)) (node (lf 138553297895628) (lf 96766150541320) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 42332338626571) (lf 954870333587488792) (lf 42332338626571) (lf 42332338626571)) (node (lf 130303739125901) (lf 116554675683344) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 7379535393577343860780) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542568) (lf 801718803024461838) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840616371656237060) (lf 107213658783784) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 864774697781821464) (lf 64324987297813) (lf 64324987297813)) (node (lf 4058707078566841466894) (lf 7527136373262611120182) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 4501284810151336230938) (lf 927847081589604380) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 581655) (lf 1098994316951322636) (lf 581655) (lf 581655)) (node (lf 563017030879117372) (lf 1071971072335528016) (lf 563017030879117372) (lf 563017030879117372)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 954855485616750608) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 100066497314844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 6641539518842936737816) (lf 7449436175) (lf 7449436175)) (node (lf 1663051) (lf 918828888426643500) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 792724803814735892) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910023) (lf 1135001672419213347) (lf 1677910023) (lf 1677910023)) (node (lf 1098977826827436180) (lf 954849988058529820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 44535523155985) (lf 7379562422871689527354) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706483601589) (lf 1062940778772791334) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12819095695) (lf 918839882200645667) (lf 12819095695) (lf 12819095695)) (node (lf 35738222026797) (lf 138546787385372) (lf 35738222026797) (lf 35738222026797)) (node (lf 729173) (lf 116010826121254) (lf 729173) (lf 729173)) (node (lf 137455464202430) (lf 1062947375842558002) (lf 137455464202430) (lf 137455464202430))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 936856480001851452) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 113262784675918) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 95509714830349899919687724) (lf 6715425577628246376478) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 614427) (lf 130856045117550) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 105564055535632) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 837769590141796368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 7527136365566029725736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 96766418976780) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 756691603313459230) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225878470707) (lf 7379472332187444281368) (lf 63225878470707) (lf 63225878470707)) (node (lf 3984911095072614334476) (lf 837768493180338228) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 1135037413930598604) (lf 792727003911766052) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48380189507592) (lf 954862087988478004) (lf 48380189507592) (lf 48380189507592)) (node (lf 9076626847213796245654) (lf 954857684640038940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027440328) (lf 900825485033406528) (lf 14027440328) (lf 14027440328)) (node (lf 16577781943) (lf 101167016575026) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 8781713142954398154832) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 86863432089616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405471) (lf 7084387480700872769566) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 7674476113383164837896) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 918839882200645648) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486430125394151096454) (lf 7527082324569524437036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 7674728317161321299980) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074131) (lf 1135014319085289502) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061900174174208146) (lf 7822239225953552613400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960629901) (lf 7822347327737772490804) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976913) (lf 7674647265562168016932) (lf 7449976913) (lf 7449976913))) (node (node (lf 1946378259) (lf 927848737836482614) (lf 1946378259) (lf 1946378259)) (node (lf 864792845495894168) (lf 954863182198259740) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 121510330671253) (lf 950352988990685192) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 130853695766588) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 819741997224149008) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 1134993975838244894) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 1044931879700856840) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 1135014318682636312) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 774702701744455704) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 837764095133827116) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1062927584633257998) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 878301994438541356) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 9298077831044803428376) (lf 134702591025331) (lf 134702591025331)) (node (lf 113813078204559) (lf 7822320307239519846454) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 101166882275366) (lf 2007157) (lf 2007157))) (node (node (lf 414364153013288980) (lf 954865381221548067) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 105015911276699) (lf 918844280247222300) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 950352989795991572) (lf 1777863) (lf 1777863)) (node (lf 139105067245805) (lf 1099005864239333480) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 819749693805658128) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 810740298346299432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069))) (node (node (lf 1140973575) (lf 107214866432028) (lf 1140973575) (lf 1140973575)) (node (lf 7449600015) (lf 9297870665461944008728) (lf 7449600015) (lf 7449600015)) (node (lf 7181295691) (lf 954857685445673004) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 1044931880506163220) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 819754091852234787) (lf 3691241495) (lf 3691241495)) (node (lf 279253416822489110) (lf 810740295393411100) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 6510223439) (lf 864793389479493690) (lf 6510223439) (lf 6510223439)) (node (lf 134705544077493) (lf 96768432242730) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12886196376) (lf 954868685058244672) (lf 12886196376) (lf 12886196376)) (node (lf 33539064504349) (lf 6862945487022662680606) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288921) (lf 116009885728810) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 104465953177660) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 1062963868517138492) (lf 1597575)) (node (lf 99517413531813) (lf 138551552344160) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244535) (lf 7600869293167915466782) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 14161477692) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 113262784528400) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022219) (lf 927841584031383568) (lf 129205167022219) (lf 129205167022219)) (node (lf 1630279) (lf 9298059825442386935848) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1044931879969292300) (lf 15369543845) (lf 15369543845))) (node (node (lf 43981606060040) (lf 878301993499017246) (lf 43981606060040) (lf 43981606060040)) (node (lf 102816619602099) (lf 9297933715856727310360) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724082829) (lf 7600923348458071916596) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 101166882258980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393367) (lf 1135006070465789987) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974313) (lf 837768490630152220) (lf 101717107974313) (lf 101717107974313)) (node (lf 1745107) (lf 918839883542921280) (lf 1745107) (lf 1745107)) (node (lf 7919796312) (lf 12349472828) (lf 7919796312) (lf 7919796312)))) (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 100059182235664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 837756398552432670) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 7674512142180183867400) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403045515) (lf 878301993096364056) (lf 10403045515) (lf 10403045515)) (node (lf 59927477723149) (lf 1135012667535654928) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933166948361) (lf 6863008545114027376684) (lf 48933166948361) (lf 48933166948361)) (node (lf 860263) (lf 7674584203072756809742) (lf 860263) (lf 860263))) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834773) (lf 7527109335172172431384) (lf 33538661834773) (lf 33538661834773)) (node (lf 8707854109071898132620) (lf 7084387493895012302902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7382859880) (lf 936849888569327652) (lf 7382859880) (lf 7382859880))) (node (node (lf 2080595979) (lf 100066497658934) (lf 2080595979) (lf 2080595979)) (node (lf 34638710399019) (lf 900822184887795740) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002018649834406036) (lf 950373879711924232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 1062953977476120638) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 57177356402696) (lf 954849988058529808) (lf 57177356402696) (lf 57177356402696)) (node (lf 1581247) (lf 7084324435803647606824) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 936849886690279432) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 92369915805724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 864774695634042904) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311039013001) (lf 7600923344060025405484) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960523) (lf 8707800029585975410702) (lf 7449960523) (lf 7449960523))) (node (node (lf 810731505810817156) (lf 878307491996762156) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1134990677303361560) (lf 101716973625493) (lf 101716973625493)) (node (lf 936862535504150670) (lf 7822338321638029361206) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566549) (lf 1044931881714122790) (lf 8389566549) (lf 8389566549))) (node (node (lf 423355409148067854) (lf 107214866743354) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 138001260109995) (lf 1135017065582231580) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 1062965520469164052) (lf 2023635) (lf 2023635)) (node (lf 1139548161054703836) (lf 855785096216035378) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13745036271621) (lf 92361661374480) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521225897) (lf 918828887084204048) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115943859833552900) (lf 7379517376979811090472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080497675) (lf 107215269134364) (lf 2080497675) (lf 2080497675)) (node (lf 60477300621326) (lf 6862945483724127797272) (lf 60477300621326) (lf 60477300621326)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 7010564470111323176980) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893319) (lf 837768490630152227) (lf 10268893319) (lf 10268893319)) (node (lf 531458844581478422) (lf 900812289282998300) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 5436448841) (lf 900822186498523194) (lf 5436448841) (lf 5436448841)) (node (lf 1103514964915290292) (lf 1062946280492073002) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1573016) (lf 107215269396544) (lf 1573016) (lf 1573016)) (node (lf 68723570860061) (lf 7822176178857304195102) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564368585) (lf 1044951123436044330) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 130854232637500) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p36296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc721820106ae39dc344833b06aa38fc01e821d104a21cc4098e651caa083c32e866b0ce21d1c3a9911704a209fc1348e711c8e446c73991070f8a1c5c38c850705920b548885107841e395419d83551c7e39941ab8e770cba19ac33887470ea6445c128827f1ce209a4723911b1ce61fdc72182010d1200f410e882510e6209c435886f1076204c3b491071c6e074420c910101c2141c38d82c91c960efc73582e9223b1fac73a5101815602bc88051078b52441a88dc7f71c860804344803d043a20944398863104e21ac4378dbf0f8e1da42d385a91cda001c71b804f093a141c2998707207e1b747259119858e0a9a003c7f71c86080401e821d104a21cc39a8e750d4a20ec409882110ea216441681d10832106c88c8007000a195c37d80e0a2331fdc721820109da107c3f58e6aa22f395488ac4630619444e257802aa22338dc72581d1015e0382887c6650cba1b3a886ce6d221711a42d4847ca2130804344834b042d441e736804f21b5441606082a8a20739b4290849ca2030aa472550ff8d220ec41dc8385070e06a487ec4db0bd21ab436850fb8bfe17a287cc0530b72059a87bc073049941ee029907aa1eb0cec10587f71c863994737833d0696396c73b83830e9e40f2879c6e30e3143c60e581c9005543be036824ea1db39cc3e387068feb1fd400650eb80da0a94331824ea1d338dc739846f1cda14f42878990a1cf07241f247f98ff20032872c74f1ced438e34c8718882b052420a818d08960eca870ce73017642da86fc6f10c6143764398862a1b7169c2d48e6d21b311bc29a849c90e317fc2df45218a621484318483590ea20d2401c769029a200c43850d783460ee286ac06f0bd1434e237849ca1a301cc2f450cf8a0e03a2851c06d049521a610490a2900f201c43450cd90ea20b2865c20900aa1a7c11a50c98d521b3a42fc657100e217a863c47100de156c35984b6a18b1b943738630848b19d401582450cea00ac3cb90c383160e62860c02105320cda85fc2090d3a1d3c11b8013066942f63a7877a90db1f143bd47f79caa1fdc4368e5ea1771abc36750b99ce6392c85bc6e9054942d6735909d85ca392c17982f1213942ce23780550d3e1262858c46f00aa1a7c24d481f8296200e401881ea14321d441747fd8c9214e22a1c019054914f62a1861f0a791fde10482d305a20b147398e651c6e392c85887fd1cda1a7c3fb90a10469205600d84af02ca180c27547f78ffa39b434f82d31ce639941688e37058a392c85886dd05560cec8598e3f0fee396c1a98e5e9023215c40a47f7806e074423780af040a0f0c0918297105e1fdc408881901c2053428385a7093942ce1af8e5e8ffb0b4471b82c51c9602bc1698e730dba081473282ab0d06143c01d87fd2166396c1e18297105e1fdc408886101c21c1c0e887c71c7e0d9473b50b3807611a41ac835b1c7e39dc0e885a901c211fc409909f90e6211a3fec2d11c6e00ec1698e730a1e1a0c2348e65058a392c85880af0dba08141558209214208d432e869d1cee1f1c383886110c61fdc3fe882f108e0a5c23f83bb078616a472d909f1c7d42c605786dd040a0aac1048013005a015411580511cda38fc23486830a1e0744070881110261fdc3fe882f108e0a5c23f83bb078616a472d8e77215f1d3c19b486d84e208248568e6d10da0044016804d00a238dc71f90af04620cec1a983611cb639dc732820702461d242d481d1029a20643fb8835063a0eec1e182a11c9542be0288e3f009a38dc016801108d2082432d86770d321a747398e770a1e16a423f88470ffa204c1528e4b015e0adc07081d11cc921b613890ad1cda0824117823306760d7c1a983610cb619dc34c8e3f1cb639dc7328e73024616a410387490f8e1da443687f7106a0c741dd83c30546392a856c20900aa1a7c11950ab90c642a64398824a14f1a1401e821ca14b1bcc06382a6a1471a743a78337002608da850c2711cbd427e095833690b71ff442d8656a13b38ec73a909b81821c8637782a48e3b1c7432d8720a1331aa482d41118d221b32087c10f0032044284bc74f06b61dfa737ce431cca0d2471f4e5188d2010423f847b1ca212ec2d48e3e9ca339dc25d8e6e9c93392472282e51ca1425614582830d261b32849c0c70c6142463a7868f0ef1423e06086e905511b5636a86590da5423605d82c701cd136e26d84cf0bd1422e3778732a1130f5419c866b0551421e37882a4a10b0fa4841c7c30f8219d2840d06103e641fe0e2802aa0fb12b4257824e89db1a9411f44e789da175c273507b88de16e434d849c8dd71bb43758630a0f3140431886eb0ac941de30181b0a0eb18ec0ea507389e2144a838c5030ac941be104820b05111fb62f487ed0c6141b61d6815b036141ae25584fb0b22157a834c4ab0ac5419e3dc87dea0cb1efc3a98336a0c71bbc15443e383760fdc1e743e187c618bc1f050618306070c0f9505f84461b2c142505d8e5e043282dc68f0d9941661f6844ea0af1c243878674a0ab41545e383ef173141561f8840719ad414e2c380d70235414632a81b5208d413e38587110ce94136189837aa097027c274435186260fb41a850498bfa1e7a823c4272085411639c87372045410e0bb81e0a08318dc2c28512a07f02e405e8630a07b04ac19a503b8402086281cc04b01d1) (ReplayFast.packedGroup 6 0x3a400781ef021114ce1eb8e731caa0c3c1638e4b0dba0ed487e8e771cca1f1c86b87f71c861a2400383bb0402000c01e82971c7e20c4417835510e621d44128839042e105c128844b07610c3e1eb8e73076a43f473b820f0fee390c187802d008200f47368e3f08de0d5481e865d0ea6399486b87c7197a1f7c326864b09390c3e1da90f507ae39cc3fb8e43076a43f473b8689000e0eec72a8201043a2094414887310ae20ec42585331c9602ec73287c7082e112c187908d01da09fc027804b103514ce72a820f00c21b4c73543d7800e39541078e510a660f741eb8e4b00c239aa87ec20f06ae1d3c19a406185d60b940308e3b00da391a728c7bf000d206e2838e6d1ca239c2299c3b51caa083c3fb8e431b7e14cc2838521082a39b471b868b0082206c88190fd1cca440c3fb8e4300821a2c23483b50402435c370821d0b4e20a423f910590ae212a881c7f71c860ae473250fd8fee390c10080e1102621cc412821d21eb435c732481b815602bc72582c9216d1b860e88e3f06aa068c0b14533800e0eec72a87f71c86080440d82ab05920b541f38e4b1c6e02bc29982970dc24472872c1a303ed435e10787f71c860cec1a590e5066942e634690c88a671fdc7218039040220c44398825083639c485c833b06ae14ca85cce5504fe0ed4107910f0669206e1078dbf10361ba415280c70c621f7438e4e759076105a40dc0071caa0f9c369c457061514ce73b86890439106e3fb8e430cfe080410e821921ea106a1dac021076a3994155820f0fee390c15682bb2171105629285370c610ed63fb8e43025638fc01e8007065e0c9409781210052004c01083bb1caa08046df8e651cde0ed47398533082a39dc34a877b0f8a1ee420c883b10e6209440d821d029a1a2c2d39102882b1fdc721803d04021a2410e8825104e21cc435883b103a1052299c1d11c6e0b5407343b582561fdc7378e651c7e004c01080070776395472182010d0a429c412887310c620ec1da8e770f8e10640e885331c6d0ed609587f71cde38fc7328007065e0c9409080130042395410786d3031a0ecc1da845704d20c0c735909d1c8d1b4e3fb8e430402429c413886b103a209443988630d0a00f40a581490b4e07443be8e370f8a14ce84680e91c96141c005441b84aa391a030c2e51c8e09a412340079cca39542318e550fee390c003820f00c20ccc3a78e77066204ac71f834f08360804344803d043a209c435881d025e048436983b303a2063471b8533029501861c18e47070239ac003820f00c239dc73a90ae89db09fc1dc877b0efe192c27640619cca0e047358387070a106c0038e550fee390c1a590fd00c239c486b8b9f08422e8286bc27f1cca1fdc721834b220a343465983bf1c960b1c71b81d121ae38fa882c27f0fee390c1a587571b7e0fc436a83b909b6180c0d18e6d0b8238fc2d48d14a20331bc63683f116ed01863fb8e430706391c1c08e6b06e6106c0038e55041e09548848061066e39d60108e74a1fb118c72a50db8096057a73ac2e505e6392c8318e7489db180487e85bc80c319ac3fb8e430402208443a882d21b639c412a84ed00c20b9471d91051c95436e332865d04fe1b3a867c2e51c951b4e20d8007041e1fdc721820106660cc43a78121025639dc71f8689007a0d3c10e882710d620740a4818d0765106e3fb8e43041e395420d8e4b055a399220dce650fee390c15c82bb083638da003ce55041e1fdc7218e65000e0ae415682bb1c6e392c20dce7301761ba488c400786ae39dc1aa8e3f1cca39541079107000e106c19c8381070639ac72382e51c960b1c05d82a088371fdc72182010d120cec01e821d104a21cc43180210026423407380e91c960b5420d45338052004c01087f71c860804344803d043a209443988631b7e169c2d48e6d0a66392c36986971ce61f1c36e90cf0e0d14ce1639119214a196c378849d0a6618c2369c5a91cda169c01480130fee390c344849d21b6106e2838e730f8e002e36e8706800f441c3fb8e4304020d5c73b868906760d5471f803d043a20a442b884b104e21ac40e882510e6204c4318e65041e36fc71b81d1000e1b4c723841b04aa39c48808339002600a4090812d029a169c2d48e6d00161a4424d84db0d5619d2005c65b0016141c24e51018fee390c1ab8e770d120d5471f803d1b7e0e141c386d50972136c88646d3841e0e0c19c801b048d106e71b800706aa38fc88387f71c8608041ab8e770d120cec01e821d104221d44168e55041e106c88091110d421a943538e711cea422c15485030182157c25586d2a223083c3fb8e4304020aa401080c1067238ec1b98061047d440672582e51cd643b622b830c883738dc00383551c7e39940e887f71c8608041ab8e770d120cec01e821d104a21cc41d8e550836392c17482e51cea39ac371845705c20c1220dc6e91ce61f1c20d844b0619002e36b87f71c861a2407080af1c961ba4876400786aa38fc73281d1220e1fdc721820106ae39dc344833b007a0874413886b103a20944398813104221d442c8e55041e094413f8269073e39c472383390d4a004c0148121029a169c2d48e6d000e196c36b849d0a0e0384005875b0cad001e2d48e6d0b4e07443fb8e4304021a2401e821d104a21cc409910101c2141c24e86971ce61f1c3ad8006a20f)) (q (ReplayFast.packedGroup 6 0x71c222817d03e603042fa82a50dde43d43c28b158d8a1e8a182cce30f72071c22283e5041e2be466088150bea0c1458a817103260654099813d027e021c6598ce119b621c62cf864b0eea21c257cc79515f243d2182c4450f72071c1f3817d03e603041f2820f198243ac40a8305054a08ec7ab86f31eb237b40d186311dde19340e880ed1d1143de182842504763d6a84dc5f1224d391e2cf864b223531a620e845298cf05c41be82570329319632687de98bf04fc0eb4c5d874221b262cc59f22352dd6323910895f31efc22181c72136456a531c13d127317f40c9481596ea298c62f8c670fe231a431c881518ba450462c839d0f5a06ec87b83ff03ae175489587cf02661d5c3af837118ca42b42e186491c8d205662f8a63087a1e5449c87bf08ca1fbc40a8c59063e44f240acb7514c6317c21e87f118d2119463386390f2a24e420891570c3244240eb8af90266051c0c08c650b3e180440a81b082ab05740aa802aa2b706248acc1c703e5455e2088761225545560dd83f7027a075a8a9c5e50bc60e528a8c64b0fbd453606b81d4a29313ec3184e778c5a150262fcb751cee317462f83f1229245328a7c37107060dba8a6cc5f060e10847d64e7794c61e548a487bf0fde317c49c8e7718b22dd48a5c40308a944be2fa912ea293298c2218c5d083a317c5ba914787e211428a2c1470c820e4e3b28e5087230e442f38392a287190409f8e54a2831eb43b0913f87f21f32886d10d0f3544f61ca83930d6a062c125513b8c42188c1f251398d861d0a631c64718c544de210844ea26b110c72551338f2a1fba898c7350f9144be3b2879ea25718e43e64c5b8f1e1e4c33a4bf18c0216fa531cc5b16ea44ac531912517e1318e09f875f1ca9318637f80d70a2d298e3c581f514c6319c57c85f50c7605c48818133027e31943cf81950b3e1d5c0418c610bfe212c2df85c118c6192c23a80d70b0a31a482085190c2e1f1c0ec512d884a113a895cc5b18be44a62128452a24f04fc0c95125836a410e32a84312085448e3b0879ea09b1e2c82650f783761fc463483ff0f5a1f3c3e681d70dfe43da84dd09b07cd44861f8911f883e113a87bc1330eae1d7c87b511d86260f8a88dc15b0b7d44662fc91178d861e8a888d03f005544362e684c8a21304f420881d6a20f1a4c11851038bee064a87bd0f718c543fe3de87bb0ce943f61778fb6a1ef43bc63250f58f7e11143f750ef8b3e19242df50e98b3e16fa870c4810b75435e2cf85baa1ab04ac19850cf83760fc40eb50b582da0782054c187095e17a2053c0a7001e02a284ec65501f20792846c7230e8520561cc882d102939de18f83e507c2072c3904e73827e3942737c31f07c139b63d683f30f9939ae1898fe89cbf0c7c1f24e558be239462cd85ae9c970c7c1ca4e37828e38da723c6ff18c5390e3d68e3f862610b41e74e3b895613aa71bc6411b7f166c2f585ae90df01dc08e486d83021e541ca421980820862425c649090216f241ec5fd032920be05d8720905b1ae435b85e88763082c35c90f680c3082c1d8838b0bd21ae403048258cd619bc0978336903719bc331881580ce092a3b4c0bb01cd1b8634686ce8da71a3c36745b18dd202ec16782a68a871abc8774005800a397a078c0c50c6103b6076801101e113b635a86ef0a86093a24ec6e90545106e357826d0d9d00f6348803c8157083c05543b58d361dea1c3c6af04da428a187c10900d617a2059c86b107902ae095835d215d0186039824a807b136c366400781820a92002ce5508c6399403083831c8e0e04735800706520cac1c38385063e0dcc72a820f0fee390c00282e51c9600f415591030576438471b403d85ca392c3fb8e6f1c7e39941dd803d1042209443a8873105a20ec0558e77213a0b241638e731c6e1f1c0e88418815738fc1dd87f71c8608046df80ab1ce20954352823f213a016416482c7053238dc874802b03a2015c20c869b10d900f63fb8e431c7e00f473782011b7e087420d86891ce202ac73b400580c20e0c72383811cd6395400280b30592433a059c20f00c20e0c72383812169001603083831c8e0e04735820f213a1fdc721820f000e018418f838507020ca41c18e471ce60ed40598e37007239ac1728e4b1052215c4258685070e36fc14c82f11c7600142d3830f1cda11bc02985b121aa00aa002c7f71c8601841b98e6505760ed441088750706391c1c08e6b105a0b9472580070532083c72a831f065202cc71b882510e6204c37080050a0e143c736846f00a6127424b802b0d222052002c7f71c8600e410080e1000a13b411f853384a20c32276c6a51ce20f5e13f830c876b1fdc7218061000e0ca418f83b5007202cc71b43b59cca1fdc72182bb0d0a0184003832b063e08046df821d0432106c1a582511ce239dc34790ff0efe1b3c36a85b30d5a1392187c4690a1e11fa059c04b0346057a055c68f09d901863fb8e4307ae39cc03082bb1cc9018673287f71c86018471b803907ae39cc1da90fd1cee1a2400383bb041e080486b87c7043a2094413887310d620ec437841903a21b8471f85a706aa40f43a3876880c30f5c73987f71c860ed487e8e770d12001c1dd8e55041e080418782c71cca392c86b87c70dba14cc10e8821104a21d4439882f10c60a5c3838061015602cc2838e6b1c76) (q (ReplayFast.packedGroup 6 0xaa905d1610f99482637f8740a40f1c8c2a752058eea170a901c69b0931480627d855c8f071cb42a7477d8f0619743be51ff8ebe18fc72850098d8640228fec4f10a9547ee30b854aa3f3060c09851f78dd61cca8fac41d03e547ce2e190b306e120064008850a3e317fc87451898bfa462484d51ef8c8e1eb41ff87cca187090486151ed817603ba8f0d1e10f3547ae8c991df08ea47a63ab85c2a3cf1fd440c51e58ebe473a8f1c0550d3e08da8f0c5cd0989477e36187a4a3271b0c8c945498e5a15228eec4f10a91476e35e87a4a3b30c7c1c851d7a1ae475602984988a3b147431851b98d2212523fcc7f9101543ae25584e2a18304cc87750a78eae1f22844c045009216f2836c18b1ce701a42f44dbf8eae04cc2e0487780a2170243ac185005521ce3208e7290d718d46df485d841e422242cc34d23710866345821890af0834875449d841a1272276c20d09d9215601190c090a7080485348438c0241b20f1c65503c50c6e103831a8633081c18c431d840e0c7214bc205052d11ee234847a88fb11a423e447f88d211fa10bc201042d0876100821c8a97194c2a545ab8b3616aa0efc65503bd079632a81e48a9f194c2a745498ca615222a6c6530a99086e100821a842b080410a47fb90e61fea3fcc8770ff1208e43b8822900b210c402484d90862132254c8570951203642b880c903b21ac40e465790ea195a27cc87509f11fd643a87f48caf216432b485190ba195a27cc85309f1213e42a84f88953213c254480590a212a2006c80500191ffe3ff800c8ff71fec006423f840608fa8e9c17703c147460108336870b0d5c3a7812d070a0cd2870c5ff0c9243828e7c78b2091446e325911aa1ab083c86a45438416150a003c20d000d428e10590a2905f0834417508f841a423a84bc69d212d42be10790ae90d30d6c43450bf86b642fa83ec20b20f9473635a908aa10f08348435065841e4192831c20d20c508de1048236846b082411a449588de125224dc46f09351d562d18754826316940984231841208c2119c209046508be104822e849b082c126424f8416093a150c20d0541092e105824a8493082c12442478416091a2e1c59f0b8516f62cf85bc8b83167c2e0450588e6141224bc46f092d396e05c9038893311bc24c44b788e212da154c20d05510a8e10682a2854f083415342a5841a0a92002c0051cb50cde10783368673083c19c4335841e0cd2198c20f06610cce1078332a07b083c81e515b8882456a2d8c20d0b610e1e1058386a14b083485251cb895a17a28e4c4f10a21471e0b891c58bee06528e1c4fb0a7d470602180a0a37f1a3c3bc86650d9d46f60b8837ea237167c3b8911a9cab050c72a51bb895617a28dcc34f1e7546de2208189072946d627780cb0a7d43762d48e18908f437442351b38c8e06ec1ff81d6a35f1d9c8d751b180ee047a8ccc5fd010e1b1c8cc51af8c8e460a8d6c3050fe546ae3c5879ea3530ffc8d3c7ad2255467e3b087cca323190409f90cea30f15c48c351078412441a182d191233a0c148c88cd7102a46743d985f50d8a114c20e87a30f4a1e143ab919f234b1c8c3f751a3826643a28d0c7b70f6a19d28cfc7430e7e160c37b8c6519a146761f88454a337188c31787dea33346240ca5191a32207f28cbc577232b1cb43a15193898a17343d1519199c61ecc40a85f50d8a29ec2c7918d0e863304391918f888e44ca8c6c78b0f45391e3008e468b5b166c2d6518b81ae076272ac7651ca9078632a81e0a31317443d14ef79dee3a7c0e88fb2a30f1284264514d8c8a45328c2c6411ca1460e0a38e50a303051c0eb517f8c9a192c66e847719c145f631187dea2d30da48b4836aa2f70d1c1a081d6a08f195482351798eae2fc28bbc8371003003442b8800a213110c8845175836a42d632a90b49c8f1dd4723517383961c861068720a2e305b40c94bf18b3e192c5f8516f827a064a267c1cb09fe18c2182c305099e459e2148452a2c702040ca45bf94ee035c66245bb8266075a267c30503ba205467181fb0c7617d432a86c522ce06d43dc87a30f4a1e142e8878b0eae0784660841d0fde45bc66d84cf19c2458c8848cb2899f180c2cf90e10b7e45942dd8cdd034613342678583201145be391916d8b121d0a8b3c1b50c46192c67091631966459c3d1516b863e0da22d7c59b026616ba8b4c0510465459e32a85d10f160784660841d1cbd45963c2878b0bd2060466051638b36051c3b285ae9cbf1ee472f50b78086039a0cbc20d216d063e0cb85c7031d458630c860903ad457e2cd85ef028e1d9432085aea1c3167c870515d81ae15bc08d484b8b3e212a893c6c70bf2021425085750991302e02780e6860b1ee440a83051816304c8938aed0bee45743ca84430fde1c8c36287a50e861cfc3ab85830dee3194607515d902a302c8938aed0bee44f67778c06a24f43dc603844308aa100c6029109863e317287bc5f51ddf1e2c58a43058f7211140e383e5041e2be41828eef21ee0edc8848cc8a1ef1ee42228eef038e0f941078af919920c141f3817d03e6030487590f6a237121c2dd50f7a1ee2052777c3050f7211140e383e5041e2be477783e6a21310941838fa09ddf083c40a8eef076e20542fa845308aa109458883070d8a1e8c3c285d121ea440c37781d1054a02ec74a4eef841e) (ReplayFast.packedGroup 6 0x21408e52a181fa153a0a0cb9915ae05045cb8b9122a628ea94fc0f902394a7635e8742a53713ec2a052258bce07ca8a9c58f24494276041921e91cf10c484e414182f21fc40a0425d8d8a020412e48e38de6031c1524141973205e493d846522a6176c2ec84b915ae2e5c5cd88e311ce18d43af921123d2394493191e51712050409b88151716392c21e8b8d07320e543d683230f921bfc37e847b108a44144268829102e085451d858f2536425c3bc865b05464a7414987f501c203dc08d529d88ce3c5a94dc13306e209847d54e4b8bb6176421a8e4aa533070494bc42f03c5454e0bc87f122a54a560e38e5ea527013411b52918d921b2c33a4805900a0032947c6e30ce9454e8a98b96a51b020440a5279810247128a9cb9b24f6454c93c8ad6a27f1eb489f5153a2a62b5a945c851220a11ea8a9d153173149f618f91db8f7e0f928a9ca3b0b1e4a2c31f817924f611943af921108ea498c40a915311ca07e457c8b8d0f5a1f2437f811d172603cc07e906b1729454e03b91db22a5496607d92590a99454e3ca845f08ce454c806927d09d14a2e8f28b8aa513185c28b528783ba07e2942c0fb03bd4a0e0b88193032a04cc03b836b05160c4411c837ca503070493fc42f2169454e14684e9212e454a93ec5e50d7a119c22f828d072a0d6c7d5527ba4f62c6c2fb8cf6a4f717c42f58b1ca4f347a45c4421d843a49de426882aa4eb2a0458d8cc719ee471e04091c6a4e71cc43978674a4e31a5c24c526f836a0782936c4b70bd149ae2e8879aa4cf1df48b2c767028e1044788483b9076077a671c0f903c53376347905b19b719943bd4cc189fe15025c7c0b701cd29ee3df87ee82f32e3c3ab8ce30bea05e48ef8cda8a931ab482d417999c629ec2c781ff198206840bc8b8f0b721d5c67185f502b2054c3f9864b0c02167c3e981fd0a9245925c7c1ff02f233045c78ce30fe604cc325860121ae499c66e858308ea48dc53d526989561572933c1ff02f218043f9864b21ae11d467185f521c2336c2c49192998307fc0bc87f30c96180467185bd21d211d43ab85f51982336c2c492658d864782660cce30fe605e42fa864b03fe1804874875724c6205404f879f0f1633041d3818120ed498e36287a4a4c3192487785bd0eae11d48f0525d8c2a145a90cc1b503ad46e60278496a35b18b429f517f8d36126a886c6350bd611dc2d650918d8e463275bd2490fbd338622187ee99bf0214363910c92bf1bdc3a2417999c605e466d858919c218d42f5895f026616b423b8cdd0fe61b0c8bf81fd19be13ec84687b31d6e159493081ef0bbe1fba75bc5e30bba424266fcce302f2336c2c486c3232a337a659c32b0ea9257e671817919b6162467085eb12be01dc53d8eb70d86132424f84a119be13ec90c8cb29d6f07fc5c791ad14f60264671817919b616246708cdd0b3203b424b847701ae3ada4afcb8f19c605e466d858919c229ec361895f19ba1664076847701ae3ae48dc8eb692bf07fc6718ce102f2336c5c791ad0fe607f40be85eb0b12257c0d885d519ca1b0c326925d09f649863d9863103d232ca92ec1ff19c633840bc8cdb171e46b43f98a7b03fa05f42f5858912be06c42ec85d519be12843d980fd0a9e152c39184ef21231fbc0f5863099cb175c2f281b0999b03cc659d08d0ac9257e0ff83a7222e1e2c660478389421e0a4aec69f21a5256e3c5912e92b30d9c84883709077173c2a544a78ad647720bccce1171e46b40ff8ce30bd618d48af8cb3075a027c2cd865112ba256467287c514f6163c0fe817d20ee04cc72885ad0ec61d6c4ad8cdd01ae11e483a81db0c2e06dc0dc81bb0a2e333420b86fb1076216c3fd8789094e44242e981791981256e67185eb0c6a07fc04f915f19660eb46728a7b03fa05f483b81330b5a11d4728875702ae05442c7860312b6257c32687b30a9213a436586c924c2497431481c50bd2039c2a0870918b5498631284fd18b617a292ec64d0c62168c83fd0570fbd15264ad895f095e41fc2a44ce583fe027c3018ce30c6a17ac672915f0ebe48446598e5108ea0eb409990770bc217948b2d16524b9497e21681c123a54976274925b8d7a1e6a92cc61703bd495e2558594a34b10748d252558dc61c6a929c0670509494623a875721ad48de06b9236a44b020c912509b82e2426a927c62b0fbd132e04184caa49b013c24c524b8ea640f28f4c63f02861d9c72845fb83121e542238394898f17ec3ab85c308ea47a426352498c561502923c0cb0a81491607981f2a487018c0515241a34218c291fc52f01d516be3ab85aea47b17dc0a18392a477064c91cc5d10f3d302e29c80b7181548de32281d50c2e144a91ac04b01cd48ce27e8674a46313f429c522f8f220c8c3aa522d8eae43a23e1c1c7063e456c1f283e10f86001a915c045014548a63328778a44f030439051e98b9e0652265c6c30996132423a85cf0b9a06443cd813323d148962fb86c3099613242e785cd032216a43cd52238dee1d028d1c7572345156637585590a093b8607e8ee08a93127c2ee84ab0c62337c2778548a44313fc29d521f82e2065290ec049092d486e361910ca43303cc08e52178d2a1c6290ac4fd0c6121d60c58874a42705b490752118c6a1d7c2d5520f836a077a1c9c63507254836079854ca40f481c3f741838306)))) (q (q (ReplayFast.packedGroup 6 0x15c477d83491e6115c619f833d1dc9152e25085710a954e3e39685770a994e363a78334a717010c99f53898dc61c5a920c64d24814e1e03681bea70b173c0f052658bf249929c1ce971e420af47da538185460aa405d82e2a6ff1ba434c82cd0e354df6165804d01dd3dae3618902929f27044a786c504763daa9bdc2a905b14de6325864d21a54dde25c86cc9e2b1b145bf4c718d8631c2722cf1504b209547224f159e2a39029bac69d06c21dfa9b9c01301d14d667d98f29055a3df278ecfb31d3e0ae47944e9183420a22747c3711d0704ac19c42af855e3a4474782b11d053a4615b9358855f3abc7a582af1f1d3a1e74382b305723c72743ce91055a3a1a9b8c011004205829b7c5f50f3d4db64d489ab18b54dae0f480bf02114da6012801701dd4d9e53c8b8d01ae33424a2c6bd003e005c23780a109d21b0c4a25365803a007c62d53639ef23c8c1568faca6c33c8c7df82bb1f594d7e34c8232941328242c48583140528265048573142d16fe2df8b8aa6bb035c08f535ba6b6036c06a8aaaa6b7290406c8bc0a6b30af478c5357809a08ba9aad03f24694d4e1e48f74a30b17bc8c253518dde0a8a78ac2571e292c562fa8b14a69f09cc117534d8042059a9a5d03f264a039a305c6990461076e025816683a7074c30581daa6931d845a3534782664c9a9a2c7d30c614d0e083810500554d06027933f816e03a299ec0bb01d142762fb909ca67701442e151e78f16305a85ac05100aa16f2309c6670cda1cca235c65b0e6506fe12787930d6a1fba0dec031216a079430981b5037e06f402d85d3029a11ac8f353398bea445a425c5ff1096081e09992bc8407080c103837ca66f4cdc38086ff196d4cde69a870319794cd620981d89303083c10683e113014cce2fe91cf2346064a998c6950ef54cbe0e381f8a65b188431183e6a65720b412753298b2e4c9c2ca4503a0c2140c0f990810c5a12cc2af45038bca061c2af85030055158e2b185610bca18b40f953278bfe212a992c04b009e16f2966c5fd2599492e1f3924b07c14b4e02692d2a2e71eb43e64851816e0432279c7c901b24972254c60f09e213cc2e9885100be12a223ec5170a3213cc8b9847ca6471f1c28b53218c5614e298fc437038e0f9298ec5db0bca13a298dc69b09d14c66335877e900b1a8c4025317a4ee11ea8fcc1c323f1390e0e083f91c854c560b68964a6271c542a048b781a622da988c17112c94c3e2aa8594a61b05c4881530b808603a2984c56b260f13c42a653058f720f92981c0f902354c060e48334a5ff1d4c19a4183830e060a97ec33d1dfd423e84782d89ca317bc72852fb8dfe1eb43e752f98bfa427297bc5fd00ee487a216c17708594bd63d683f9225510b6216904ca5e718e48a052f18f7a1fba977d0a910254bb638287cea5d70b6484782e2a5d31d843af8d38a5cf4b9c9748f7705723a32974c2ad055e3a5a973cf211d020acc78b52e5855a0ac47da52e38cca1dfa7c0cfb91d4a0acc7c052e180a24b7e34e8236a5b317d496c52dd80a6434a96dc08323894b662f785fd16b5134626e84d10bd14b5e35686ab0bd14b5631a8e50a5a71a6416b8236a5a305c40c952cf8eca18f472852cd8d864632965c76515294b262fe87a30ba2064a963c7512079421e1f2908707c14b1600882a4a5870b3c0cb52c186060b8a95fc29b0ce947fe2f791fea57b05c449c52bb8eca1d845ae52b98ebe342a958c1bb0c8e0ffc0ec528d8c76486293dc435063e44ea473c17711cd05a6040818e82c705a40098162a4eb035c83a51538ebe1e7a679c6af049d259e2338ef292cb04f488148b781ae033423d884d0019216e02680e68283213c0a04857818200aa427c7f102f11b7e42d884e8db7030442b4141a4f605040bc8cf30db62c6c4b2896719f233dc60886471502163c36f88b71972318466a83ff037646a48d987ad03b21f3c3ac875d027604d406686f922a6259c4b2927510be1afc3d15275801a01e407b811ca2a717443c481951173217c03c800c916f04f43b0923a8dbf49ec58d8cc724ea05c43c591cf231a205453187570d7a1b7c65c474b8df2200236fca8102e24a3423392828db705e43a588b90c82166c0bc8651116e2c7c4b78973182a04fc8af843b1ca216b465e8a850eb61d8c2c7915318c233640dd907501a6035c23d910510ce1e5436d87a70f621fbc42887070e461afc39e46db90ce186c36f87410db61c1a36fc6df0e56214245bcc63116e2bb43af91ef15f22c4a630c43b0f851d2e3a588b9a5722c723a5c74b25622c7a3a5c6410b36318c45a88b915da2c443af92110f16289c8f78e510f36163c5898145087e1efc36186c10d7e071c1f283110e9618543d487ab0cae2114630474b8f921d2c37f86f925153186630847aa56b15542cb51738cae2112679d27b028245cc58d917519e610bc66a4cf399f206d45ba8cb922ea410c663816d03be107418f83e102061e5493e87bf19e61fbc0e5872f054945ce0bc92b5163a2c7c8d7875f23522c3c58984390f7e46ac588831f22e54ad695a92b998c633ea95bc31f0f7e45ce93e879507c245cc3f752b582da4ace09f9102a1c71ba487152b1a136332a957c74f0efd4a361d4928d03294ab63ab91cea55702ec1524ce78b0a162c67352a988e618c2953c69d0ef14a9608181dea547) (ReplayFast.packedGroup 6 0xcec97487651b6953863b9876d0ce9537e2808c5aa9bb032c16c54db8bde16aaa6cc6bd0eae1e6aa6bc13306e1534685994d10931535636285c48adf15bc83954d38e4629ea889c4712225534634b82daa4a30e7c86147a58f4a494426254cf8d7a0a22a66c58701b21c0c28b54cb88ea1442a64c5fd0106065278ac4f11e2951163219444a98f1d7c3e654c58f261fbaa61c77121d11c463b887110fbd15fe361857f0e8553062b6810324b952fe33086730ef552f600d8241031642bc1cd54bb809a515a66dc65919b552e680083491e8915c62b88f3b1fba0d0c78254b78cbe19c43bd54b5849e12c435a8564a967197c33386cca9634b5c36654af8506150c14654ad8cc219a436754ab816e529aa54c0f91d99529e0318108a94b136426b828d12bb01544ae4497892e125485980490d220a32a51d4871a91528632d86630d9d527e1af949d80a208d2847c21f211e5212a4dc05128bd526610f83709d1f3a3c1b45497816e0422a4ac12b066d524e92980970519524625985e8a91f091c12480711059523638180d91d41031e06382a8a91712bc87d54898dd20a9a303c209041a0b6228cc28d2522416a28ac5150c0e14628f9c77523e53e5e7cf833f1f2d416e14682830d5e416aa43c0810b39521610f92c0a90703e47634c718d8a31c2a40c12b07c951fe2a88630a8fb1a6411a547b8dd21c5aa3cc5d90bb60e52a3bc4af012e13a2a3ac65b0cd61deaa39c063014151c632d866b0ef151be34e82d1277506161c88399030a0cdaa18c28528620a32a36c16d250951ae3a7943aa8d31a5434b85c2a8cf19743358716a8cb390c6485463895e13aaa30c7612881513614c944ca8bf1a6411b545d85320f9aa2dd0c30055516637b82dea8af1a7411a54558f16473c1bd875706220daaa29c4b30ac90c76091831ca8a308e4a16544f895643eaa26c2410055494e929828ca89735040418a96a8931d7c3b08d06a88b1eb4a22544784560b8a929d253014551161fe92eca8871d7c27954418bea48ea92bc4e924ae139a0efc1df287f03cc2b2543d8d2e4b72284c6430bde1d7c2d585091e2950ee34e877aa87315842b284ab0b314e2634a938925e21c5aa1bc7bf21260f9aa1ac083098d47ce8f990e88a1314243e454338d2a4f828f9c5ff23e550c6033824e89e7190c38284f2a633196c98c542f84120d9aa16c5fd032a1e8c03b942b8d7a0a2aa14c29107a1509e1138370a84b161c92ec72d260d1826304925c9feb1d8437f87ca9fdf3cac9728f7e9f173ff47c583c31fc53e467c887610ebe34827c8cd250eca36a27c1cf831f223fd41e190129f073fbc7c783bd1f053fbe1e483bf1fdd508e23885a10bd1508625985929d4b0c940984e7b9d4a16a473d413182f604c2a0fc20f04160e5aa0ecfaf1f7216a477a541b895e01d2a0cc4eb09ca505e34890d29ba7374c2f44acb8b0e160c2b68aca9e2b166c31e861a8f3b242c486802a812323c4477802a811f1b0c78a4001811e000404845c58f3a17143d254158eca17bc931541386e20d9c3a78338923b247448f802a926724cc49b802aa8231e543c78334a59f17f40a192ce96071b143618b02a747082c9d153ab84164eaa9b6c79526d94d9e9ad9366a5f7190c97d4e3f838238faa07c645231545be0b8916ea2c717f48b1540d8bfa498a1c9c5f50725477e2f991de85931ba41644fff87523ffaa05c68f219148462f59210a4fb110c93e459d8bfa487a092c59d024913e623684f8879b1a6c1e6537d81764df29a7c047269d502606082a09c970e74725529588824a528f4c5f123d108661008218a80f1d4433586650e661d4c3f754058bd618d42d652e186ca4b8288dc5ff2235500e18883d3051e0b7aa00c5ef235d48660a39218a7ff16243a253d5863e089c11293d4a1f7167c87d45598c62030c2ac51358f2a44d29fec181013e210a9e6d3cd06e14fee2c28518a7f3071c3dc864d0c614fde041811ca43318d490c53f589e2152a9f9c3f325f54fc615283e6a7db4fb44cd875f13494fbe333865f0d9d4fb63b2876114394fae23786710cbe18042de90d702b61dea9f3c09f27cd4fa61398232a7cf11bc238860309d14f9610882af05763a1a9f1c3d90c614f869c082daa7bf168423893db8f2a4f6a722ce451cae3ca41298f5ea2d309d48b453dd84ea4ef29edc1810bd14f661fb81bb03ad3bee0a18efaa7af06241cc42c985921c6a7ffc21f06060a327a1cfe51e860cf47ff53d58722090412190f121060f929e9c21f06d1482609f85ac8fa3161c90443cd8b72126a1e5c3cd0c320f2a3e5c7cb0c121f429e8c7010e8146362fe918ca79f0dc434a93cd86ce1d3c3bc50d9809e1a5c86c53cb86b20f929e4c2a1054600449e053c7854a0fa2961c0bb25854f1603380a0a7870054077535f809a4d7a9e0c65b04654efe05d82a0a77b1a4c9ddc04d04654ee63a4831c84f71a4c13d93b7808e08ca9dac80d10514ece331871aa7631abc12653af8d6a09229d6c06d048d4eae35793a2a753019c12553a780ce4e96357824a8113044c02d8088a5df4bbc06e53a38496007c33a53a184d6019c9cfc6b504954e7622581fc8e1b1c3433a539b8182418a9ccc1b520e94e5e0bb81e4a72b1ad485143798d8a3e921bbc3790ba20dda9c9c03320754e46039806d0abd203e426880e8ae3)) (q (ReplayFast.packedGroup 6 0xb6c3ef90670f6e0aa2b14c5f50f45479e2fa87a30b8a1d848f356278ec24dba0f1c1b503c55896278856b0dfe145ab11c7bf229213ec2ef853f0aaa29ea407c67d09820004407847aac4317d4361879aac3f1a4c11a561d8b4a167c0b3561b87fe4beab0cc74f0665585e06b92b0a93b0d94a4e561580b600bc089808aac2703041544e8180c6028c008810c857b0af474045c78b8e173c2645611838e1efc87a922707cd583e0df9387030e07ca62cc60118b1015e2ff8056ac1b10d49ea831f07c20e441b38369048609040aa87770ede0a7c33a53d5886a4f520a6c1d102993f9e37882a69e8b3f9c800833d1e89582e11d8300ac131ba437283e6ac0f1c8400c824a81bb00dc0e880dcac0b0d84a2b5383815a037a15ec2bd1d420ae49c142bd85760af474b4e819e563a0415f9382ac0720b493656018de20a8a875c59121d557ae83580f32bd557fe094815ea7ef16349fb55fd8b164fdaac7c5792b1d57ee07d920eabf3130423d43b3859a517a035c06b00de17a40d483b2abef570c2c68d969dcb3c14785834b1dc9001e3748006abeb1d7c8d452a7a54e0daaaf9c761235157c60c5839483bf05ac2f281deab5718e4a93525d88ca0eca2b6c56d24b904c60e481308c1b17acad540c78de6031a254c60d095149862fc9260929f4fbc4a74ccd822e33329eac20927a925162388944a697167c9a54cdf8bf2337a91dc5fd2475487e2f7921ea3c317e48f053f38c864fcaaf7c4fd0de957b61ad874f0f0157ae08d80cb2b25496607d85792bce10743f7872324b157a6136830cabcf15e40f255e58bfe13a2af1c69d0f0151f616f947d05b11d9e3b39528abc34b84a4d87deabbf1a543c055dd88ca119c78f55db88e611bc2a055d98b4a168c19a545389f6514aac0c5892b01509e1d49426a3f71c043e741e581f607940f185cf23f5575e1ac828cabab027cae855d38eae1712ad2c3ad2b495746301931d036145c62fa9170ab9f256414655cd873e0a32adbc7710fbd33863ca941f0f66110c67083e507ce0cac1cc86ef2b6d572eac18a94a553168495455c98f2a43bc24685db2a9643faae3c1a105155716856869f29ce126a953d2a706cd46c606591b0ab8716242c78ab4ab831acc399473d8d861cf2addc5d50b4a56ec01555bf8a8214f427d8596ab7b197c338877eab77024ca7455b98b461dfaadbc6b5239a415c33a84fb0fbe1a6c2a04131865204c2a17c20f285d56d604a9076ab6713ec2b055b18e2a1f7aad7c7652355412e301904aab5b14f429f85b9249d5126a248d6b0eca342aad5c6350b5556a62d285a30671542627d95090ac9549e3d687012a4d569e1f78450ab4b027c83b483b80ee06c230ac57901f6186430a883aab47123c2de55a182062b32acfc0a70daa3912aced32701564382acdd3272b3304cc49c51eb8bea1b0c2c4883723d5563610f82daa4b356342bc9258ab2f43845a9558f81f6563aa28d45106f9565603b8ffe8a2b1bfc28a846908f9486e041921aab2713ec2c892690a7e1c8c911559181f21cb4ac7d2592b1b173c2a7558b810a395a898d1310f3556263af879aab070704ac1526989f6164493455878af2561627880fb1075560e07c9296a7ff1b0c9ff55818aee364aabfc7650c7955f62f0817f222155ee25885e8aaf3551c64c557787f605e2abac75726dd55ce2178d3eaae310bc8ba556f802a009c0af5385898a10bc9c2556da07e03baab5c1d10a29547e1fd951ea3e31d5c8f85569a1d2170c2ff90b2aacf123c2e151a58f0a4692869c69721a5559632e8336aac700cc342821aaac304acaafc05102cd55763428216aab719348334ce18f2a33821e6c053079955661208074aaaf16242fc864b23d55556391916d8d8645b2aa9c5bd240643a2aa8c4a1094d3a960a88ea4aa9f04cc83a554d8c06056402b554b841e082c1cd554988064a32659c76b1965551e3628742aa8b49cc3f75543841e08341f05541880e11528f8c64b23e145463ba9150a3e7192c8f9553f88223fd2a9ec6970d2a435a848cd1b18de424467f553b8ec246aaa9cc04b02c154de3248630aa6b104ca8f55338eae1702a98c6630e3154be2c485771af540a63809028aa5b1b0c2e2552b9d2a0adc7ba42ff8e5a0bfaa94c40f2a21549e1fe87ceaa4b1b0c6ac552380c600aa8a9c5ef22a542462fc90909d4b072475255218a5246e2a8fc64501b607629e0c04d01760b2c9e082a4a28f108c8a3551d8c7e546e3af8e6c903f048c40f55198eee12342e1483782664b2240fc81f106d545e56b821f15a954561cf9134a9a71e14a69551381aa0762a88c7010f95543e99280e880af12248449325216a015a8c5c6472315543609991feaa171b1c2e255098bba18c2a83c1332519540e2149502aa0b1ccc53d5503880a113a91cc5c7247154063ca818114f653fe2a985e8876b16f41da90e8a9fb190c3e786150a211e9636185f90f4a173488c54fb88961fca213c42708a553ae36286c3192918f631e847729d553e61d69498a9ef1b1464554f5843e0b8aa79c17f2915538ea7192e91a79472e3cb91caa637180c04f83ad043e33949e6837112b24c6aa1fc4ef287d53c684481b0a9df1e542218a7aa9db0eec1f6831306663f7224ac697092953ae2fc85aaa9d306041d381b0a9cf060404f83a720ed539688984e8a9c7) (q (ReplayFast.packedGroup 6 0x5ace2c2935cad5f05e467d8a8519f22e6c0be911719d65abc0ad932708a633c420e858501ae4564b58c0f302355abe0bc8b9b229632f288bd1172d5b30540fa87f2ad57056c2e05117a22e2e6ab53d58319b1445e67d85f3222e2a142e896a6ad4b2c7c60a8cfb2d4a32f45cd81fb22ea4adc2188ccaa56f10e495b56a991ce332ab53c0f9241d5a9658f816d12ca2e6ab51c0d72605580e06b8ea8a1a342d496f4ce78d863032671c20b04120a1253fd0d12c0529f60da8ce28afb339c53f857d14f958ee3a7963aa2d345a41b456a1816e40e2b4fc0f914ed19f601a867cad3b10f41cc539788624e5a7b1cf591d8a0b9c7bb41a984763d8a0cdc1a9033617a27b1c42b1ec55a6e0128029039a4aa2735c41f1cd55a660da8b74ad2f180486b510b807e442ab4ac64926755a4e00c80e6a773048c9dc53e9808e4fa2b48c50d02322b02b47c66b0f015a365f080d901a15a2e51e8761149d5a26155871c90070aac07647498b5200fc0918749068e200ab43d0ad0b814cce0b89332ad0b18ecb41c1bb07f6544a93bd27704315a06036810c917301fc45c533b80aa4ceab3fc1ff03fa05f48ac567d830617a2b3dc58d253d59e61d28795073115d625085750a9d59de2d291baa45f382c3e38e188f6b1ed491752ed8c8e104c976567581aa046a226c407089959ce02d816f032159c63af92d4a8c304f4a30566f838e18c2b36c40b08a959ae2098ea6acd31dd43f95667803203a2b32c475246d598e320813f03a959862ff85c08adf191406b856e898f131c099818eacbf192c31855098c9a5422b2ec0990361596e3e287f2a66b035499a4a91843e2a42b2ac0d5023d593e2148ce2abf302a401555f38dee0b6a41dc16b107550662ca94189d6f193438a8eb6a627193498953418a524d0285ec69d07c20d6c85e549d8d3a5272ae7c20f04160e4233ec67d2bf153160e387bf088a0f9a7b8cf9505ce3dc29d7c249275e5312ae0c68d0e2d55f606b928920e955163968300a2d74f548b55531a14a1ba407882a6a97316548708596a8ff02e407452e5803a008c0865045a3f64112965c20f041a0faa931c5a3066d48562888735098941168228c248187030c08651fb8ec21d9462a4fc1885210942108c269f7f3ef47e087351f7d460687f9544a20f1b547eb50458ebe3082739c17f1ce540be32c9530a04b51c490b4f319e620342810c4d300d212da7a9c75f0ec230827a7c5e90dd6570279dc17b2af93cc63af92ca83e307c4a3f4ee58b1a1b0c7e54ad195a2411480e8735203d2b4681090250e76409a567cf2125ca3dda55dc75f23dd0876020821d08f52166772885929710d2e1a58f30955f0d047a243459e760d147ee4aa184ea441a548c3031ffe0a14540c067037d29be04a809b14bf00ac878945c94971b2c1138288946319048c049678ab6043a453c64d0e2a419a451c1af033e17a2030c061291d1a8e3518f530d063d3a351c68b0d0a40ba068d2151576228c55080d103ea1a8c52f48a58132055c11295ce9143191c20991fa8d47449452540d1959e03444518aa1261a28c2068d21515761fc45688acf149628c409e80d1114e2a02068ca3111462a84525918d0bfa05c40ca91cf0eb21d743288647026a04ec3c588a1114a104c8fd84130c8e186430887ab03b2174c06886a300be2002453c5fd11462a840b8819500ee463435e921515762a447ff90f714dd228e90a8abb08ca228c51895f31522292c09e8163242a259c55d48a3abe62a44b2a8ad114962b3c323921515762abc0fa8a5f036a10443b083a5086a229c45185f50f2a21b40ec87cb0652032c37b870124c62a04537830305c6088416f90c3053200aaaf9caaf22121e54557831f242a2aec1ce91b703f13db611d8f6c955f2b3c90a8abb08ce485455d87f115a218e455787ad2be6119452581bb07fe46a495891b30f9e1d5c099836b0dee032c55783112806593c1e95659827a46cab2bc167036157ce5678aaf1522485455d8a4b0fe257cc5685655a42a1fc455d54298f5a0ff4a1443cf8f5a0ffc0dd83cea42b48548948aa0a42b5944557965514624424548921508a959562259653831a07fab28c42108a5593e15b8a80ac9b0fcc89b5515a3de04cc188875706d948562018a4aa153485433a4f4daa2a3d32420d0a91081592e039824a85bb0a3c16e55778332049c0b25225a44a1fbaa34d0892aa54a2e116871305ba3fce07180e500553d368998795272a0e6a79cd5430f7e1e541f390c321e13c0e234928a9dfb0fc4abb4eeda8d2170c87485350bfe4932773c2ab0e3501c62ed838900e101861c4806087630aac183424d8dba0a5a038c3b1049a01c42f44ee39dc63fcc77e834b067a3c0a771cee31dce3d341a38f329dcf0cfc1a68f389dc73b8c77383411dd93bf67f98efd068a3c427f9c34f06920d0c7f94e87803200440504e7f87e2102c66c42af855e3a1c15f82b51cfd5926091814a86371d2418d562b806a58ac0455647831244ccb22c62f03e54e5e0819396a227180c889802b012a1392b21c06310a11ade1ce831f23b20e5435b90a2ab0b06d4ac256418562002ab1fc123029158f625684e8ac770d7481e56398d1e1deab1bcc5b2c6b14042b2563380360084086563182520732b17cc351dde300ab16cc030dfe2ff28f3d1e7126d58ae9da82188f6f) (ReplayFast.packedGroup 6 0x40cc4888a1f1576286c48883ff0c8e1eb43e687fd0eae52e265ec64708de11cc0ec8cbd0f9d40ce4888a110fe2586c50f502b936a426c5074f71826604fc9938a1c92eb0ffc1fd89749dc318ec8aa83bb08de19b40128a1313221eb48d483ff2bea4ac48d987570f9e283c06581330b821bdc2ff8a032332251c23294f5054e54ac4b04635a7da18d24eac5ff0c9611bc00b802913aa16f2466d5f5137921ce4948937142e57d4496463590e645544cd459388de16f42e0864b0eae46a44e343518b26233431a835112220fc48c888d30c064f7c88f89c094331af49f343518c6a286c3f98593119a18d400b85ff08de192c2de802921ae1dd40af87570266168423893db133a0d444e046358b26233431a919d121a17fc50c891327e618e4736875721c2241250cc5f508de005c2d0802908e2009400f864b0b7a435c3ab87752356057c9ed80908c6b233400b8029004a007c31a919d10fa546c48987b31432024420fc41f08a528663ca844f24b2414446d4a098c064f6a4abc46f08e6271c4da931312ad275650c90d68b272754466844f0e5a28242c994b31dc21b0c30990329dc328242c98a03089e4c1c1dd866d004a199c00f82a90e661084a608f712056249c223824e93ab1fcc326846f002e11cc012859713a93b3607d8edc8be715dc31a85f3094213c423b92152aa128663ba815e8ffb191c3d6846f08e647bc3e7875f0dee1ff450d4a178c924faa4dbc5a108e218049ed48cd93fe113c44c8579119a250c50b89b71189285e44c88cd1286113c4ff85f5224e27b42d084710c064f6c77789b2919b233444c49f3888e591a466c9ff2ca6231446689f3142b1af436193e713d927ce4b789b2919b113c2bd866d0b4211c40128667003e4f6c301810d0e6623324eac53b0a721c5407349b78102264e07e811c929304340f9492b88ce500a483c1c128d90abe9f282ae86973d141a58344919b1cb42cb8ee0913f1ee4506444f942e227c466866d0cce285422787b3120e24ac0b88ecd136d113e44f88cd142e25244f98a19142a241ca30840b089e264c8a389d5038e49f421289b6a28f25244f9964d1431285644f894903f524ae44f88cd08de4acc4b29103142a264c099864b2409227e50b894913e6241c2d08471113e275489089b727b6180450a95f51432445c8a3892aa22f1ecc828c66d0cce3b36399918e913f241c2fa846f113e2864766892b20a2264c8c389b70f1646ac8a99116a30f009400f9123821a456a828c7612246457c8d58785142a26dc3008ea89d9b28644a489f320a226dc88495031325227e4a489f3120e1ee444f8a0d125606d482389b71d9a44244c94ecd929227cc237915f2a9228540998cfb8c0216f2506c1c72551227e483864d141a24ac67d889e941b2524012801f088a0434b3f494992924882502c61329dd252650b894908de283450a8ecd0eae1d844c98f0b119a461c2ff8e4b140a26dc84e889ea30f11bc78588cd1292170486b813324f624e40b889b69d9b285c2fa89490cda199c3cf878b136e1ccca774a0d920e1f144a486710b4e3b345068147027e264c46683ab254e0c7c8a9878b136d3b3650b85f5026659c2506ca1712c717d4b384949a442285c8c388cd120e18ec766899313aa11bc3d691a907fe57d43ab8a1523664ac43e7813301961bdc2e085c30bfe19245028a0d233251144a4948512c5461e8c392218fe228628c3ca171d9a264c4ea846f120e57d48d49117942a1d5c785c6012d553b364ea8ecd142a19c432f833b1e161fc43bd511387ee06ec86ac63b03ad3c2e19d846f002e00a4785864b21ae170c300815e9e17285c9798a189d9b119419d85a72b7a1d9400b8029120e059c0a38f0a9d530624a114cfb83ba005c01280e9141a035c50b85850b2a07f467cc4651d5133d63ec871699e7189c2f44cf18be6461a675c1b32489336632590d699970bdc7664c15962a17448814b9b8d3a57b258fc2772c091b7ea3393e08947128425186de8bdb17b43619588950b43547cc4973a10e0a94335833492e3501c19a496f8f1658a2402c28319e60a323dac24f2129183e32691488a2705ac8ac44f58eda1ed203cccfb12e22c7c5cd8079182a45d427a842f19b113d64b896a500f325c40ff897108962a140a080791996111c3ca818912e22c7c27a85130e461cb4b238cf501e6513cafe8cea8a2701e466581890e861b0c675944f21f633d424f92a089eb163c542407992e22c7c67d85f70ca22a140b8897312de1e2c84e8ceb222633e442585ff19e218dc2c292d12c5247149b7813300fe01e43ab85c108ea2e6c06b856f026a144c30784f5100a174a889c971163e33ec0b892b3173525c64b896aca19f07d40bc4e7f8f220cac1ca4cbd8dee491a4b8ca852d4e39fc6658b9b12e244248af8cbc9cff239c5424971950a33ec73f8c1512e233c42c290cf19ea56145cd50cf950a39fc60a8cf90c02445c67584ab0b3e4f6cb5449719cfe305467c911719d64c9c5cd813302b632f44b890cf19b125c673f8c1519f2445c6758b9b036a33ec993815302b204cc3248481150a25d44b893990196444c2c88cf52b1e4a14391817729de332a867ccfb07ee4a3273fc1f5150a33e45cd81792d5e336473f81bb219e503c67850cf99f618ec88b8ceb264e04cc8675113a442444ab5ac0d703a5))))) (q (q (q (ReplayFast.packedGroup 6 0x227686b83650b7920de1ac835b0b8518cea5b815f0b85164e15e88148adf19b4333950486ab0d5441b8437038e19c40148025003e15bc2c993ed0f72241a2c9c9270bfe24ea2b7c56f06aa1d5c41b85f5089e11bc00b8029004a007c8c38593124e17fc87085c121ae04cc319889d1196248404889c711d226d2465c5f525a2224244ec5790ad622722c9c44f0aee20dc2b78355002e00a4012801f0b261e742fa918708de11cc2d0875f11e2244c96893f90b5211942ca90068b2720dc8c3856f06aa164c068909b1121164e8c38017004a164c46589bd143a471c8c6859d129a1af403b84651ffe25a407380d52cd5232e3af909b138d164e8c384730b424fe48158017004a03a406b859519f115be1aa8837089e005c23985a10052009443d8579125e233c3af88d727f2232c0748161115e15bc06b85a90b2524be2bc875708de249c2ff90e111ae170445788cb0c7204cc474c4f101ae4c8cb5a4355906e24bc49385ff127623a449385ff086e071c227846f002e00a4012801f230e0d544a393270b7a18cc8e78091138e22444da80d72c49251e1ae91da86ab17fc23780170052009400f90e10b82435c074913b06aa473c0488891136a035c756493b88de005c014815f296e1702497c837125e251c8c3893a928f17d448c9187239e23c249dd1cf137924be41b88e9a30e22fc41ec78b26dd20de2fa8351118220dc474883d13b9246609f92d491d319b432f85ff239e26ac9b68ea8907b23a496a483786a2113c41b835113ba1d7c3f889e6906f1d5c23785ff13aa43842e090d711ee279c4e981330c6613c42b588932d6a2584991461391620d4423784711232184c460892f107a01dc49d8757128e27742ff84e90b821af441b494792320d44460892f12761d7c4f388f72136445c4d5493b8bea0d4423891ab209226ac3c2818921f627748a188f6907b23dc237818f026604fc4ee883d0bfe54cc91c492f939e23044e886c311ee11bc8c485c5259227743ab81330b86192cb3689e68c27184c458457586a2113c012801f1126043407e857513e5184e48c835102fa17d4309879f0b8a1e14a118603125b1b0c4e8461392320d440be85f5125a1e8c3c2878b284626ac300844713ba1d7c4f387b30c261fba496c7990d7a1b1449d93e726722742493c64b113d24868e78dbf25a1246648c87f2923b11140e38025003e05f44a449198f7e28342fa84730b424fe43258919120a283c8af8991252a26d43c5909b1dde4ce43d188cb128e286450149198f7e11140e3866d0cce246439992249233113c23985a127f203cc9fa89191206414c44d49198b2a449c0ff48b18cda0d44490866713361fcc21c891911621ccc2378017005211c4012801f29de29ec48e85d90f0a46342ce91190d7a01dc27489269233266c3f98351124210e4497861329de29ec3c2892d0d862464493492d926e17d423791e70f361d5c3af8f0b1259246635e86c527ce24624cdc7f103f9258647b80d713a5079621481e4920f0f94891833491d304fc47b48cd82da06d495247fd881644b22bac7230ae9164e2ca8e7c86a30d441dd844f002e19c401480250cbe007c3fe85f50b2615dc3f889130c72549c97988e911da23343ca8907136e4f7c3ce87790c061d7ca598f6b0b2e40d2483c9130bea18e497988ed0776549c47488cd073a005c3388029004a197c00f88af120e1e743bc81610ebe0dc4a06821f11c1241e45789130bea18e497988ed0776549c47488cd073a25844cd890711c1266e237940d23321d5cb30890292c322bc1dd85f5122618e4a9388e925e623b4466813312c223844bac6c5259125861ce8907843e0c0c00b847103f2062487d94b324a5233600b86710052009432f801f01223bbc47083a9043e3a3ca0987570ef2056c8e788ae8b270d443f885928c6b1b0c8ca45f38c76317a2c9c5930ffa18ec1a880170052199c32f85f302c218d43d683ff2a4e4bcc8f7875f0f9e25a44cd86f72562032ca4286cf140e1b14439c4651ff518d6338865f0ef218ec0dd85f511ae287484d8635027e271c0eb839d12ea0dc410f8c15140d17ce22787fd06a2164c31d866d0cce197c2f9871710e60ffca9392fb12c2232c77083030e6616543678ad090e717cc0dd88d7142621cca0788ac90e718ec8aa89a50cbe19b438b81bb08de005c0128975119a17fc43981330b821d5ca06895301d25212439d0750196521460a89528be718ec0dd85f311ae45544d2887303ae25d446685ff1096271c4568795120e3aa449b48cda966282c361919919e256544a948738c923dc48f58a0a8be719240dd87ad07fe32f22c9d1470ffa0d442d084710b26141c50b85f30c064f6c466925f03ea21ca466c8cd138d281e4a995f5129917ce22787fd0aee451c2c98a172966165c2f986c3141657d450345f386a2113c012801f203a07d41ff810b126e3b344564593a2a6451c3fe844f0b2a449c2c983ff142628742f98a0aa2a7197c33691470e2e1ff41a885f5002e00944db859501d2449c2c983f707fe25d44d289c7290a3bbc4a945938376164c9f59153281e284cafa8a0ea2a722b497d889c8b27193c4db86010c7606ec23781d7026617042c987570f1646a4b108a0aa28f1fc41a851278c0611bc23884e309ca027c9f750518eae47ba819c75f14351ff61a887f106a2) (ReplayFast.packedGroup 6 0x37d406f8de3008e09cc31486270b3e1874b028e0502ca375c1eb93e9269e42b434c83531bf638043ef8df71be60fa42d487c70e9236341fd807887af037c6f181651bae011c13996051c0a189c312859f0c3a0b441698dc31bee38043ef87c703a22fb42d48dfb12ba42c426c853e82cb011c2cf85a506be069c0b240df9be237d406f827d22290b5602490d2842b06ac05340df9be237d423080df1be20f5c6fa40df9b6e46441088dff01be130c8858dfd0d120b8206fcdff01be36dc6f891910c4e177c4068dfd042a380c39a8e0105aa370c82387ee901b037c6db8df1232204646e182d5206508566ff8db70066096410a8829101a37c46fa88111ba2016c046818d08c207fa408cdff1b6e09648c882110bba17542aa930f0b2e454c274852705c1037e6db803304b20854414880d102237c48c882ab1bea479c6fe91171c06037c045805b00ba37446f582692729037e6db84b92216370c8fe850701be02b495a8dd0a3fb12e42cc51179bea36dc0198df104b20854414880d23ce37f48fe8689222d47f6045805d1bd609a488a51e78986022c02d805d1ba237ac13493950e72380a8a9d1910556141c29480411bf51a262cf84b9098237ec2938494842b4644155903b042a1a2433f833b1c0a454c6ff51318d5244c28edc69109c9442e2cf910aa32337c48c3c30b1be211846fa51538b46167c77051478ebe32e2898c5a30b421a3494751238dc61cca88bc7351c01442e25c84c1098637eca908dfca1c709ac9d350498096587273dc0451cf5411e0898dd11d9a37c2819c73b1c0140ae02185a10b4a02dca9150078baa18c27bfcf7f200e3a3415a8e96a00f0afc15b8f769eff3a847bf82b31f693dc6155830a9ebb08b41704f458c06027c71d4f27897a5a422abc5dd0aae18c21a5cd9908ee36a21a2c34b068a3d12557c01b004204221a5caaf06953b86347877e9d9b116c756c1ef03f93aa601982151d374ed40464e7d900e1c1a1edc3db27c539ee09581609b7f39ec74d4cf18c721f3a665c65b0cb218ac27d8733226532ce0e391da98bf03e4ad04b1f816e1554b4040718bce01c248ec4452c21053601b814c901f00d4407404180822472044c02f011124662f589188e931a1c3a44a1b830259e22f8c5f124112866342964088ff1a2c23f4a13859a438a1a3c3472771283e343910a92c31d34b1c47c18f822582505c047163d281e16893dc8cab0b5c9af45158c8614520dec655037912a623684a8940b0ceca764a0388de57222fcc5f92435274e0b89454848b573c12248b788d222da4e8c64b2b5927062d095ba937b15ecac849b5888654024d2c00f2925267607e9424932318dc9fd498b80aa571224bd4a5092d25f60e5943692d317bcad749618f2232ca23fc04108fd253614281ab050d25262c2811a928f06d499a492f880e544a433c2792c09038636e80af108a441442690a110ce205c14b870707fe038248ec68b262e0862474c6852075234e32495a284ab3d7479382551f95095e7ab8e4d04ae3e9244dcf571e3e09547d248898cb65a3a30ac231045e196c00882a68c2708ac01541a9849206a22b7c64101a605140ea444f843e0eb4141435583ba07ea1a8c3ab0cda19c401286670cbe10d48ec927b063e4fac1f087792746078e18f93d3054905de2b788e90bea0d443df861306aa06d40f181dd089e009400f810b0c2a22248af8177115a0344a9d89b7112105de0da80fb24b24a14469879502ee271a444c88924b24a143ca817712f9185631d85f50f7e06d4884889b2b1e561c92c92850c2a1e140bb89c7136a44c450b875f1379226e2fa846f115a224487b878b1106241cb10879b1432226a483c7570ebe3c2c06848e983c6287c30983550ade0d440ee844f004a007c08588a901f6234c4ce9109138205dcafd48d386761d8420894b71db1233e8198a1e9163087c4ac4613a50e0d522c9ce450b2515d623787570ec21d7c4768f0b121915be227856f06aa5304482456f86aa07740fc81e3142e078c2b78913003e009401480170f3a1d7c338865f0ef224441aa81dd089e042c43e95e72b1e119c665456f8fe6078e1a883550fe2078c2b781dd122207ec0da8575208e27022bad109136e26748af8a1a8adf078c3f889fe83c71fc41a8835503ba07ec0f188ff0ad226cc3c590f712862854b144569a21226dc4c5915f13f5078e1aa8351002e00a4012801f084e078c502809083c70d540f1844e88531cb4ac7435186a2113c1aa842913be15dc2fa87f113ce18e447b81b50ad2224cac795850c2a4a144e985d1142e44c43af89dc8ad315a447b442986aa0d4422789cf03c623da0f2c57903c9078e081842903c515a646688c086ab0d442b4835513bd15a61aa856f11a622c423985a10ad24fe44938a11143615d494a92cf133915d648888d3124e286c09f92bd138115a61aa8575138215a450f89110c26104c4b6846506aa15d44e085690cce007c4678303049e253a467c3551152113c012801f021a03f4761461386aa15d44e085691152113c012801f021a03f42328ed08ad3287c48887fd13fd1286250856923f915d68c388b08adf22c448e835506a2277a1aac8b10c2607d41a883550ade27442ba89ab11971e2c99c457586a215bc1aa857513a1174e3c581710ba515be012801f086e04348ac85e70add)) (q (ReplayFast.packedGroup 6 0x18843ca8e051c061df423383f912eb1d847dc48d58326077c0fa810316ca4bcc5b841df8146040c56c81a9a5e62b9a0c9c1031bee1efc5de8ba125e62f4a0c7c1a31dc5028e0c78ba9031e040c3df8193178e1d841fc80a3030b119480040a38326077c21f818f031a1eec3de87b30f7e18bc66d80a3170a06a43ca83e30312293483281f30102004ca399613214606142308e4883532e145e3833317720c4c0d440a38f761ecc3bd868f0efa063c0c981df0f7e2f1c21f818d0c4223545dc879507c60e8ca5e8a4d20ca525400983b50bfe2f7405186c30106398246ac17106261e2c215837a83bf064c0c781030f761ecc3df8b71178e390c1fc8bb903be1dec3478695085e10f43f190110d8a2e141d190030e6a40120efc193031e2dc408187bf178e390c5dc843d07f21d8421790148327063c6fb8bd28287050c5e8418f820637dc3df818f177a4bcc5d0418f8f7e064c5cf818f25022d920c7c1df087a064c0c787bb0f661efc3178621031228f40f980f307c652541da85ff2bfa2e8a1f1c189087a1e54232839483bf064c0c78621173a05c451e92db266617fc5d1419382061d840c787bb0f661efc31092f3288204cc1da85ff23be2efa0c7c7b30efa040c0c78ba70ebe11942338faa831f040c3df92f3247a2f12081c7b31c66040c0c78ae903262f7c5f781df247a2fb20efc62123d5064e08187b31c66063c574819317da050c3b2886b17dd064e08187b303be37dc5ea819307462e1c0c78ae90f7618842ff83b5026625d20c9ce330f66040c0c78ae90bfa077c3ca87e50f761efc3108bef247a2fb48f58bdf0bfe0ed40999495072a05ac0c941df8f6638cc081818f0f7e1eec1998bc917760c4c0ef8ae917de293c1f185ff213a2f7a1f1c7b302061efc5e487bb06662eec7198313031e2ba40ef81710c4256641da41df95d2058c92e8efb17d9063e3f281030f6637dc5ea81f516e61efc71987bb0c421f840c783a508ce3814701877d17da1d947d5418f979210b45dd41038206063c0fa81031c6637dc3dd87b30f7e18846d5863b1af206ec1fb85bb07c5063e08187b3031e37dc71981df1b550186030839a87c735e41fb8f9083bf1eec3d987bf0f4e18843f087e5221606041d28395292a380c8af8db4831f1f9471987b30f7e063c62083f71bee311c08187bb0c42077c61a915f062631541f18e02903f1a4434790d687c71efc3dd83331fba118c54241df8f6617d43df87bb0c421e540c083a5072a5254701914518a9063e0818e330f761ecc3df8621031e1f940ef879503020e941ca8311292a380c1f1915f1b190f8e3d383e283bf1eec3d987bf0f4e18840ef83f71a9610c43d987bf0c421e9c3dd81b503be0fdc8e98d4a83bf06d49468a310266380c6c68e3f1ad5063e3d98df71c661efc6bc83f702061eec31092191b52541c701410383be063c0818e330f661efc31d813d220605b48aa8c4083bf063c08187b30f7e363cab88c56831f040c7198df70f66063c6d581030f6637dc719818f0f7e363c21f83f7027a1eec3f092bd1ada06242328395292a3c120c7c13d0f761ecc3df86210c7645546bc843f072636349888939031e352c0b5879508ca2acc1ca8083292a207c6c041039c661ecc0818b390f661efc5a387a708564472081c7b31bee2d4471987e302062bdc5af863b087e1efc5a381bb07ee235446b87bb0f4e1e540c4846508ce28d40c283950622419401080132d0a0f4c0ec8079051e032ca3e8df9048643fa081c7b30f7e2d1c0dd83f70f7618ac3d3862116be040c5ac904716721e548af85f516ba077c946944f02662d4c1da86c30bae1e8c2b285d101e6483a081c7b30f7e2d1c0dd8103252d0f8e21783e2a217363c62b8d6d208f0fdc71f4f919c0636a40a3877d1f223c42819c63b22a93c662c78aa49c671ecc5d58df71a4a1f948198c250fc618bc78c818903e603cc3ca87b3152a07d459687bf0f7611940c2839520ca52540108e3327ee34ba719c7b3152a1efc68c81bb0f7618848238d3501ae598c719504780da49a40864f198f662a540fa8b2d0f76188468592f9257a426c78c8d2e94fb10bc53e50338f661efcae58d189e3304cc719cd3b103f17fc1da4123861a3e7a01bc123006e207c18d421384260a4478c4e2f8f661fca702c181292a068c1ca4e038c020ed2700c06d265537fe3b090009bfb191c3d3862103ae468c3e64dfb85b24b9c03c4df984460b6416d871301d101861d380609bef1ecca7d4df5819615ec08d4df388160fcc5cf4df18b4a498a6f5c3a10361378e1b887d9279d375e6ef8e330b5238ba6e8c3611c3d370e10685a30b421ba434c86749b6f0a1444d881490231b8c34a87d90e31203613293a88d1312e436a445788ce0c3206fc0df1be10f5e13c961e8703167c2ee85d509d213ac294895c82cb167c2d2955e81bf037c6f183d701be378c31486270b4616946fa816506a60cdc19a838107cd05966fa80df1bc6461c1698e011bee0b446e181651b6e18a4313861d1be60fa422b835f06c2375c70287df03a21f1c5e483bd1bf2411c527445781be378c8c38df71be61a24313862907d237d41698e0105a2370c312861d219637ec2a0850f1a2220341de8d1d08ae37e2406c61d0c4a432c2a083f117491a2606f8de3067e0d046eb949d1c090f5e1388df482cb) (q (ReplayFast.packedGroup 6 0x32630f862301912b3e5678fef1e560ad478b4fef959e0aec7f751a59f3e3a5415f8fa6a1cf0c9487351a38f7258028cfc0bb054d464e9628232a3233e7c7ba82ad1e3d3c5601193c28ca7194c78a4f979f2e3bca8c3c59f2cbd0cb6339879100560cb43aa5173802a009c0b351718036003c0b351558c02454e32591e321a233628a2c64b0b85445e94991152ac9435e86890d68da34b5c36851158042004c07340578c96015a885c0112699440e8e882a6a0cb1a7494950478bc2177c1ca50158cb248a2808c78b2c41403621c86cf21921e4c53d50058d261b3a801c43d1435400603b935c9fbf163c08e4fc18b1e046a7c8c0f31e7b0a3c17e4391a1c20d74993424984920e42782d1d929de0c7c124c6b504913bfe6018c012bea2ffa77dc58f0e893b563618c9e9cc300849b94e49820a41c271fc3e125fe0f9a719c64d2b610926124824b0f2a57c211ac65d0469381679e833d1fbd37f60bf95b495d70d348d549179c0a0dfc6004915885650a21bfcbf716c20ffc31c87ad17ea1f141bf8aeb1bfa57d48d48bff0eae18040ad90ef2c5a1f3a1bfc17107fe06ec31c87ad122a245c3c591a90eb21d74881813502764ac43e7918d0b3a10ac1e8837f015e1b743524e059c0a38cc8928b7a8d4b017435288009c67497c702c7c503ba2de46428c7b1bfa0ffc8d495f519061d5c97d8c8121c2192463f8c5923d62bf26fece051bfa31da702ce051c66324c601842d190d38ce2fa876125ea54ec63d4e0597e631b492f8c6a9bfb32146569465180137de3248cc09a6f2c54aa391a508a524be3ab84751d6d113631d892f089a59d40d980f323e934ae0d8817d03f9274e2d487c8840f081c4e94cbd8c8e32ce2c380d70dfe4a24a074c478d8616343a14c3797ce0fc46c448478d062344423870685470a9447182a3039618c2614cc2901aa03448978abc98532f4c8978bd096a33f045a8842b086230da5a8d57318512b8e151897d05492a1632594c2937f0eb4b2e498f8f0a173490349798c8e482a4aac44519652346341803b08f522ee060810c8fc31a6416993e90a4e0b4c85890ad04ea13aa3ddc67f04b240ea340c72d15c518ce32c93b28baf193429f410b8c924522081c69304ea1b3a07dc77721d1028e2eb8e2f0146040c3dd87b30c4203ec10782092ade042c3ca843d2a96176c1da877d1dc622ea085c0fb041a0824051810302160ffc0dd86470f4e18cc4bc842b285207643e7895501961bdc17046338bae03ecab780a30206042c979820f11a204f44df831308561f9477f40fb81f6175c085810301461eec3de862b0f4e1884319898d0fc20ffc0dd86470bee4bec5a88cbd03ae07642f991730f9e04d406586810eb21bdc37c85410a7e11d42b3898f232634aa4c7c567132a2664241859101a219d469b80cd0d4203f445c811c931b2aec69c4633988e38bc21f85d70146040c08583ff037618bc3198b2b152637f42ed85ff03e634b407993f68c6718843d985d70c66311c7178a850146040c08583ff037626344c78dfd0bfe349e8f58a8c931f175c514498d887e0ffc0dd86470f761ef43df862f0f4e18846fe858f0bb617fca07968519e207cc37b86f90dfa03ccb0981d703b245cc06580cd131a0b7c587498d826604d43ab85c30eb250d44c7898d1a4e123408e86750d4222e2623c7e5150a175c051810302160ffc6238cdb15dd311e3f28a850146040c08583ff188e336e2178fac988f0ffc3d3862118462aec97d912b184230743ab90e123d6306a60bc42b085e305a5a8cd3118c62c9a542c4671c5d28c68ed86d4932f2e3c00788508c6700a400b846f0c650b7606582dc917722ec63189968fc32cacafa8b288baf38bc08180a302161f9431087e10f661eec0fa85d70ef6119c1ff87a7146244ac94681331c06560c7984a319462497c6844a318c421eec3d987bf1c0a380c3be92e91f711dee32391408baf18842eb81332365175e701877d0bae308c82291a88baf0ffc8fd8f11028e4bcc62945ab8bd646ba284c2430731132e0a3813d1699077e0c08a7f0735063e0c78344832712b4451410b8206028c6fb87bf0f4e042c68691571aed042e08180a30c8e1efc31587a70c4203ec68b86510bea042c0fa8c19036a064c68a875f10d616ac28487cd0f92074423a8d110dee14e42b393031511064e3df81f5183206d43dd87b30c56188470181332732032c0c98d0f1c0604cc544914d1a224384240877b0d2a15020c9c6010c4216243d2410b8f7e03ec0818d170bea028c3108b2318c634540858c19032617fc687858909962a220c9c7bf0f761ecc31083b5266652541f18cfc82171efc07d80a30206345c5918c631a2a1eec3d986210fc6042c1da813322e1042e0b6920f01e61efc31585d70aca233468940fb8206028c20886470f4e467a051c1030f7e077c5cf8bc7014623545d640a394621efc0ef8b9f0206064c0518add0ec207d45b487bb0f66189c3108795087a06041d2886d20ca525400d80211c061df45428bbf0c0646ec5208bc3021603ec76a4a858ec21b0c8064a318f7e077c5cf81030326028c56e8bc711ee23d43dd88d5175a10f41d28a1b10da1abca4a90ff0d261a3c42c48d58bea54ea0efc1df147a560c46a41df91aa064c0818e43146210f40ef4a31a5e62ee20efc1df0206064c3dd87b30f7e) (ReplayFast.packedGroup 6 0x17d43c584452cfe034487b80f30b1e326408d83ad01aa04740bc80770fe63d4e10f8445038e1ee4b0788a70eae496c1444c298fe630a4894914b1a0d30a66a98c451a421e2c222967f01a203cc2c7936f02361d5c61488a702f132e62a18f52880f101c2018cb89ea707740fe4f4dac9e03423ffc56502ed150e5aa82c10a861ffc3f8910903ea31546108f530efa10440c24c4f81aa10340e947ff8a8644242a187f101a21ffc6274e4b81f237fe2c79674989f10d44cc899529de286c07c858f0e4608e4907811b0e8205cc0ba80d301aa033417e87fb106209323ffc0d10efa0e9421a94ef14361c8c23382390ffe10446ff47ff81f2163c981874105fa59d406586f7051e0b7c03c45438ffe07d43f88c550f7e10e4618863b01a22354610858f21ee2ffc7258c4f0a8640e4608454387560c0c10f8a9112b21af40d08743089e2014391854328a5392e07e872d023a59d43a180771822361e35e8ffe98cf315461888d518411ffe89282c38fe235ac2fa89b913760634161833b01a203e42c7920f023a046c2e8817302ea00bc06687ff0fea2074404814b251a2d3436186c501192d363a287c70f350b0e6b58d0728921df4208952929aa331c9048c8285830b041618bc503fe2b943f881f907c60c7c4bacbed0efa2e9c3b09529281a2e5c5c1846506063eaa466c31f0f7e3d32161c1ff05860b043f889751b1a23345a68c6701a1355e8b185d11629319e2c78c6701e63f7c7e096750102032c66a8c8f0606423a633c58f087606244f981f30e4607143a093d12a8e418c37b8cd5191e119cac64b4d8fe225d465048cd92ea0b0c5aa8c3d02da483c0799175119a0bdc6c3906b22da35f24bac2c103f224e68ad80f303121e54a77872308ca5314b4e87fd851e1c3e11c82fc85870b045a182c3169a1c3cb368b5c8e1f2d340fd929522962ca2161c2c10fe22d0c0fc82c3063e0f8a161cb5d165210443be846712e90b065aa870f05861fcc3fe82c11b1a2f146a38639127246342ce86bd00ee3ffc66a88a10c324cd406849399a8e323c8e380d085831ff449c8d6b176e10e43df8e4b18ce30c40e394c512aa583c1478d8301a20b046634c6782da45d49078c6705ee45b46ab4e4b99062c542e8916301a1319e0b6920f119a03cc8358d648e971bf43a549398ffa392c5f681bd8bee06f45b7843702e21efc4aa83110f164634633837d06f61af45c182f308ca2a440688b971213163c9e841bd921205c42fb833b0f1624e42ce84310379392e3fe81f9086e071c2fb8daf1c961efcb07846708ca451e0b8878b285940e699a86191141392e2fb8eef0b3a46340b88939026a1e2c10191cf0eba1d644a586bf12aa0c441be837b05e20bcc068858f1f821d0406686f9117136c629482e29b5f10dc0e381710f7e2554b0783110f1646346338cab08ca481a698d12518a91ff65728b3716ba2d0c69887fd169934c659b8d311b3b10dc0e38ae516ba2cdc3df94c512aa583c14790f7161203446c18b1b0583104c38080d50581360e2328303043e2a444ac8e7b0505357e2c780d09a632b948928af485871c3c1618ba717da23545db42c39a621c3c1618d6b28c2341a161d3111a760b0c3fe8d2085874c4468a84390f7e49748e790f7231a167463a86bd00ee449461081c72c1e0a2414580d104220c0c8a384130e0203541614d318e1e2ca45ae88d5166d1c3e5aa87f10e1e2f448948bb68e1f34c42fb864d0e1e354c6a387b92a82331c45387570f3e477c6ab80d10b1e57ac2298d65083a03f44c7470f8c9a1c3c6ba954119aa1c543d992ad0fbd1c3e894864d13ee27ec6af8445298a473c3ab9067114e1c3c3848c5b123a2b8c2f091589abf44946224d3195ca2cdc5a18b4d25b246acaa08757114e2c6a676cb15190532866c68bc51686518468a4c4b98c210d47378299207210d418f90471c9647640e3818922b60f9441690a3210645ac34a948497c3035474a4b559b5e07e46d78c4b16aa360c5f08d5f1a612f866d78c4b22ce36743f88db117c20cec3b0877d2a5253546768ca124130c0c7dc4be19b5e312c8b38d9d0fe236c49048d3108222f82904cdaf18962d546c18d5fa2122f848928d5e96ab36bc625920925022d52904cdaf189648246d8925f031a2f8490ac42f006d48266d78c4b22ce1fc46ce4dafa412360c6d78d9d233a2f826d7cbe1242a357c9048d830fe236c43d68daf0c720ffc95887cf01961bdc6d792f31a6218e487b95271942521467652158fe236c49048d8317c24854698965903ea2d5290ac1890f2a0e7421f83952412360c3f88db117c20ffc0dd87ad1b5e18e495895270f9e032c676920b8dee24aa904d20916aa07d45f08d9d2252357c884914b1a6148265f081c71b5e594c3f88db128c234c44aa927d0622357c0b8878b1b5e17dc777837d194208e41d4920788ce50b2902c0d51d4145eeac180d0806f06ec1e7864723de46cc958917b006d47ee2328206a3a70b8c16c953d28f5155e9df82bc818701bc2ee86310aae030a23fd27708fd37ce6f991d286630cd419895d90ea659ba8fad2e705b220528f3c04d2c3d451e3b09146a3b7083c1048ee29be737cc5d583f11a31132e7228acf1029050e265814315bd474e6868d2507fe2e828e8c30511c946be300859f264a55b27f7c65507524b4a78bc7b907d1)))) (q (q (ReplayFast.packedGroup 6 0x8e406880d724ea09743048133191e1f2410f89b98eae453a4ccc18516aa2d0c4a5c6ff0b0645d490988b985ee1d02058c7c5194202c497d4819ac36351a0e7c6430c2e18642c186ff19e2073c28b43cb9b162fac17cc3ff030a4bec5aa41858a0e034c5f582f90fe234e46da84110efa538c0c242f98a0e034c17c8d8b07962fac0fa8c53036a44248218d688b974b643c594e30f3d107e39c8fb28797141c0698beb05f2362c3f884390f7e36d40fc81c712aa1194233837719ee0b7493e8d692c1e3d5c6c1823b19510b766da8beb1a72104416e437788263e7a1b6d1251ad10c5e22f8a1a862b1eb445042f988ca141c06987f117d636d41ff82eb88ce3e7a16ecbeb16b6058c3be94e31a7204f4788423d851e51620a5c6f72909034e5aa814b00fa034c5db8cb9047a034c5db81f524be2dba11ecae501a62edc11e841f17a108f60698bb70fe22fb40cac0d125e62e9c3c5863902e2471cb1491c517061af403b8fff2a4e2e5a069c0d32ca22f42069c0d301a105be5b781c124fe2b92069c0d32b062dba069c0d101a6163c0c487f117da18e421e8795121624341dd9527172e4bcc5d3839d2d3a0e5411c8321064609745c183032186087c11e8be5032a2f6c2fc93ff02de1f1c7d6423d8b1e1cb407e874102360bf437b82dc832b41ac934927327364a2a0b7c6c327ee0bdc3a140d383ea2b9203ec14b16aa01f40b782eb01a646743f9836d07761ecc8c78723088e1c5432680d10b1e55e43a183a70d8621b46ca94e701561f7a069c16f02962454069912106d9034e0a5816f122a0bac03e8b55224224540c681bb0c7627d44fc80d105f206546d481d903ae1eb43e780d3019a1bf437c87ad08560f3c88e8317062a592440c86570fea1cac11e80f706010be6068891502fa1ecc31d90f719321e2c32681bb08560be40ec81d7019604cc1bb8d2106ff0eb4ad294991b2a1d5cb1043778f16163c1bb91191b46564c6ca42f98bea1c54326858f037618ec1fb87df1a421d5c10f83ad0f36588435e8d952b4a027c099828903aa08e406582e12b260a3c6d180fd05f10dde189842b0af203f482683770796173c174854e86db0dfc0bc42eb829605bc8ce917b188905be03e81f5029618ec068816f2d06560c608416f81a2052c03e816f087a0e9443687f1062206ec31d836d03b2032c17587ad25e60f3c3e783d30dee172ca42858f085e0bb4aa38efe8b97560c61042eb82961fc417580d086db1fc41ff82ebab063152160c42f079d05be0c687f105d60cec0b782c1242a30c2175cc6705d6497ca2442eba3de05ba102d40306d905be6b5925f18a901f60ff807d02962d5421e8795089606ec31d85cb03f206240b7839d2d3a0e5411c831113321eb41ff91b325621f343e79527079e0f4c09a80cb0dee1bf437c820505260bac176875901a2163c12e8fdf0e861afc45c8141290a252a4ccc795087a06241ce839506465a7411c954b0fe206ec50e80d12d0a163c03c825d1956087c1818243132a032ca428dfb0dd21c4c33a4995a0ea047c099807711623ffa0b7c63b0fe2172c819843d0f2a06ec0518999132a02c469d91ef0fde075c0ec87ad0f9e1d743ac8723027604d437c80d10b1e03343a186bf100222e40b791c48b9710f43f8879506e606ec5ae87ad07fe172c594839d137206241ca831101a25a142c78b1b19e21bdc1e783d325620bb40659547290a2c224dcd21515e9172e3f892f316b90dfeb4280d0832b0ffc1f88da881630ffc1fb8d3a80fb052c0ff81bb0c76194496c89d720660dfc4dd89b91a0e1fc46b587ad07fe46cc95887cd2b561f3c3ae8759027604d40658cc70dee1be4a428c8319da17442e58789032a186c42f807d016200321bfc9d7206610ac3f882c1087e47ec92e8d3b07fe3fda160d25f0c760eec69882c118421eb41ff92b10f9e43dc06586f7290a0dfa4ebcb370856275c21f87f116ba0ffc50dc4671f59275e92f8af4922b46746a942c1a4be06ec69889151821052e5aa82c102962f1448689d70302286c5e880d10b1e459c5b781c722b603cc08d94ef01961c8c3f995470c9a2e0c1d38ce09437275c0fa843516de03442c780f926061fc4a778a1b01962fb4391823927a21d04aa382fd172e1bdc5c1828f06060b7a4ebcbb713ae32e68948bd093af2edc0fa8b6f089b239c06844078742452c68a414b880e0b045aa814b187a05f44eb8d751abe44a46a3844701a2113466a87f32296345462e864d0f661c548998d370fbe1c8c647835d0e86539c3618d7c93b7111c3ca90c302fa07cc84086290132055c67293da93af052c0fa8c3c829706d40a58f4d1ae9052e0da89db13ae18ec0c687f11b1a17d406880f9266a163c9078cd5023604742e8817302ea034c06680770fea2064b138d1502964a345a686bd0d8a150e7ff8c8e880f0b045aa85431972101a4c7c3ad044a263a614c0e5288d263e04c8282880f263c3f99109185235940e3915b088203cc06884550f72193420383e50e2a229c195858f0efe046c665869b248d35968a58c20985319340c089fb188a071c8ad80f301a2163c08d9675019605e4453875719c253541d38c98931f1fcc614908f0f7e19348948c31038e11142fa967f01a203cc2c78d372cea046c08e8c83198e032c03b83ad0e2a3d4cb11898f1ac9423e6148d53188a) (ReplayFast.packedGroup 6 0x156c2599061210242bc0ac90e89a730604030c061072934c63ca8181088e552c2cf860127b64f7c0ad83a10362252404f90c713b534863b890669a2b413c8a84d078eae430237ac6f52bde187c8eb90e899ef05644694ced87c24c041f34ce18c9257bc38690d099ab43c43754ccbac664182663c1e315391f36b5a940f198e04cc30c84752a661f32663c0d7281e185c8204cb9904a1baa659c06f0ab622ea655d083215132a607e915c891312242e04ca18abe05da43bd1e310ed323e24385c086ff1bfc1bf4c83a0a2438263ad0c50e31319e0e8811a8b5f16bc1b44c5582ae08ac1b34c538c5207ca625c51f01d9311601080e8987b0fc42018d169863055c1158370984314f429f84832465304610f93d30b5f16bc1b34bff8bd220b4b254513832203cc2894be5a58e17a25b7c20b04120a0a248c64d20ae124429c470d8e261c325aec0cb1d6d2d6e2ec89be96873a6475182f31d1126fe0ab89be919b111c4664b378e4627d2394c7291653195c40448cd831223348ad426d84fe09b4584c795088e4f5a57ac795088e28724fac9f521e92b96354846b2191287671787ee93f33b1487e8f7693eb11142f3915887d711140e383ea93bb3b4c7b482e71f11276628f852d0c61275e16d91e705bd26ee00d817b24d9266616d94bb05bd265641782bc880f199420342058dee08124a4c17d12920e621bacfdd1eca0dd47fb4975a15628624a4c949231e27cc313882d21452526223817d0d6a4e5412581f300e618a49ed491581fa15ec180811d0e8608e403b94ce921b245c656464f922e300a321c0fd271d101e335873286ff160c3a0416f879e54548d940d382de02c41bf840701a6160c321912901a2035c829930301e6242c6184643a2521402203c37f0c9e05ba1bfc16f0c862434068897501a6035c4a480f306fe456c48a437fa29618ec06b837f129203cc2c18c3d080e34544f989950e46551c647499593ba27644f989db0e46180c2bf8d7c92eb05bc321919d1b1644248a58d38922b44246b2490da2ce05ba40cd4d905190dfe0dd83f103b105be0b786430162369c06985831032034406b811b01e603f46d1837f1aea242e222967e86ff05f44fd89f703765a1493a940f02f204cc1fb8d210a9a354c3c590f706fe32622a6c7b3088e463c27a854c9033160c62296a301a11e6616c829b0a31193e8948d688c8702c40ff454d8e621cbc0f9904f29c245f228ac72d0af603f43a0854d02361bdc8da4501922a351a226c78b223106160588da682df1fcc058c16f016206140fa8b6e85f3140437a41858fe205bc0c2844d176d06160b78bed05f206145aa80d10dfe06145aa858729de1c8c3a042f982de45ec5e242c38f220e520b7c7f105f202c40fa818516aa034406b858502de4c0c62a8c21082232f20b7c16f01620eac0c28b5505f203442c280d703ea19141618c5518621bfc87b81e30c12145c5ff8c110f92185c10f851485870be4068816f0162239c161416f82de442405842f98fe20be22e5c09f1009150e10f948507974cf416d436d8e0601e217cc2f9016207d41b68c5285f305bc058818516aa44246da953f1a7105be0b781f5016105be3f8818516aa034406b816f187a161c981416f96aa585c0b7425d874a21b20e7c00f2ccd06f6334866f0e6505be53e8c5481631fc40e78bed15ca2fac058816f176e17dca9d81bd174d05be0e78ae5030a193c058890b121a06140b78974839f1fc40e74249a87216520e7c18505f2073c5ae8b2908222d543228cb301a1073e17c8249039e36d46b593111a75073e17c8249016207e421b81c7030a2d5432283cb03c603440e780d70b0a09746838171238e1bfc3df8c750c121d1492e960f06061f243cc942c8797172c6b442f9849202c40fc82f91b3a0be4058824903f217dc1e58daf1ad514563ab94d724e90f2e05881f904920be40c28b5503c6073c21b81c70f7e2554b078d8301a2035c2c283cb02e2473c3c5909d231a4af4101875d0eb21afc09d85148797320c67685d124f10be65ad82491ad236d405881f9086e071c3df89552c1e034417c94871b0632a217cc18516aa034406b8cf701da104c2328ea68493061405881f9049203448ad80f316aa0b7606b894884bb04f420896b48493061405881f905ba06248ad843718c20c7c1ce86b72a8646dc9e9821f0f221de41b3865f1895078ea9a861925d9073e225814082df0e7421a831f208e39bc3ca94ef256e44d44be86ef049221d40f193d527120d9c025c04b258102c6058816f0fe236320b7c16f0162073c12e87f116ba40cc69d41cf8162073c12ec7f117d9073e05881cf0fe22d720e7c16f016206145aa819525b2073c3f880791ad64634777859d0d7a565465541cf830a2d540ca81bb0fe20e743ca80790b0655c462a81892d3a034411c80d704ba265465541958376547a0b7c0b10fe236d2058c18516aa02c45e2816f174e0fe497d416f81622f1457283cb02de06545db416f873a1eb4572818516aa190c21e87950b061bfc97d83fd172e1f243ab816f03125a741ca80d104720c8412e8b83043e0dc40b080451b0e1d12058c3cb030a2d5405883cb05f22d0c0c28b55039e54d466a8999103246342ce90f70d7a01dc2a1499985f206145aa83cb1686073ca9a8cd50dfe160c321839d0f2a266461e81892d3a)) (q (ReplayFast.packedGroup 6 0x2145804f77810632727b2c6c316d93d4e7a98daa9dff031c86f436d9dfe0db46d94f6197de1bfc5f14f538dfe367a77fc7010dfe33ba748c0d501b62b2273ec65d0cd61c6272fc2ab20ce1f7c7f38ace9c5f057caff94809c07119c0ff4df581b63aba6f5c261055d36763ab8d8982662fc26bdc7010e062d5a6b4c0af01aa036c55b4d618266074a6aec2e51eed34de878802b21065172698c59f1b3933ae05c963099ab1b0c930408799aa29ac0438ab499ab020c0408c94987b44642e894c8986f420c6f5423d819608f2551c791065646da54fc761027a25e2518c6010302380c87487910e9e0e52284c7970a11276e39191329357335439941e1a4d60782057c0af2739255e06b86089293054419091f8925b1d5c71948339c9e044c762470fa72a026c840454da2be034a057d541015d14060768649269506ae93882e28247167ca4594210bd102be09180af1dfe46740d585010f2a05f4223954b089653ec3d98d3115ea034c391915f15120e8462e84f514f2224c584870f0d6a430c10f904f0a9a2ab48e6857705c21d0c42886c313b6180c5544501835644a454b41aba33a06ac280844718ba0c8c1d0817d0f2a0e64aa5844b29f61ecc57a87230e1e20cc185858f0e861af43618ccf29ce027caeb48338e4620cc1d08795088e430c0be83990d6a3174191954b043e1534827908b05c2032c42889db0c0654bc08d80fd227235ea419c4710b4228242c7892d0e851c3e35a830d060a4e5412581f30032007c3119063209e1f7c1ad82da8a0306ac31d85f502fa112c8948cbf29f6391c3d985010b1e34dc63d83ad043e16bc229841d0e1e04ccb1d8e331a860b7467592748e1f163c4d489ab2b4a53e46a08e2f0eae1dcc3b6962124e615b63c28a1c8357467405181ab231e1c8c3ca844702fa452c2c78d370e8631b436183a71a1e21b430194e71be252548dd9406835744a48a58cfc815f048c77f856d015e53bc39187bf2212456c07994c5051e32cc387879508960e9c0d781ab11460c342cf80d322be29943628d371c26159c51890c8815f112c3f987c529de1c8c8ad80f30776252411c858f20a60bf408d87410e8602bc12686dd0cf239f44194949889653bc8ad80f316120e9c0d181af061a531465993db08aa37640e88fc08adb071c0918eff089611143df890b259603cca7d89491d4a531406089572252224453b829b1546299c1d68c37114e30c454e802b0ada041c54f4c37912225540e387bf088a4b2c0be87732c76316cad290f52aaa2a6a551c7bf1a6e53542c18757114e2a724abc44b121653ec4a494c50182391c06989550f8a03cc0e387bf088a4b2cb0784552252163c8298d37023a046c03b80cb03a2255c43594050eae11d455188e3032e331432685409547391c75288a715460eb410f8c31051200ac35e81070e861cb46ae4aa3861a320438a88a7212e0b8a4a4d4fb0896242c2fa89491546034c8af9129150d2a8e3df81c702fa167c300864b018617a44aa87850f1e1e7c81e922c929353ec894844b121603cc22281c70b1e414c8a5811b1a0632bc065864d0e2a229cb118aa312a9102e3248c588807068cae343f181e60b72091ceff0816100ca7d87b3088e3bfc0be87952a96463c61e83a109ea2c2435a812307e241544ef8ab1209e2524861821f0a9a422c61b82e10c6a21446bf860313b525263ca844708960c344a48c910c061b1436a8fa482473bfc8ce87b3231e30f41d08b090d6a13d4223817d0f2a552c66b89df1562413c091821f218635842a6c7b3231e0e8458486b5088e3174190817d0f2a552c2a6872f020a5384618802a9ac3422c6c482e101fa37d2091c44b0245357e3de8621136e18040ad8d5e880753ec8ad8795123a53bc39181c70882397c8ad80f3298a0a3c20183a70e1f1c3c584440399661e54225830d272a2c240d181ab1146382c6f68db91bb2100c0e88c771b8a094c1658de48817102c894919d1a9130f661e8454852b1ec414a83d09ab3032c35e8df729c92a8e665938c88171154201840b038e3bfc0be844b225233246b68d09088a1efc485960f12aa53140608f61154643d43c28d6895470eb45518d59114e30c46b0930f01d2161cb014d598eae0d74a9695a51ab135a61d6821f1c8e35a42f787a31ea61af474894989ec3391c6b485ef0896242ca62830d190a1b1455194d50f461d5c3c288a721ea3584659930f0b0e38444518fa29ea71d5c1ae879b2b4a54927a6d0ef21653ce626886cc9e231d5ca6a4eff889607fa769c15d0c92559a744c70b209e4a44b1e49158e5a245231ac57b0c6938be6a086351a8937ae95f83e699ef1e54b4e40718bc201c212ec43d04b90fae3df83ea8f7700cc3dd48d18a1e23425e8c35b28d517c632085f096df02c45e84a918c0233da490c5fd124129be1d48a908a33550c53744a396de1462236c46d094522961d688a49b6b110c79c4daf873e58322fcc58d0bf11ade21a86b68ba717f42e949478c8e251a6d1cf611d9e0bd47f84d9da07e543a6c6c1811bd5362e09993d89b0f45246654d839cfa20aa6bec81f0d9935ae0ae88d28263054c0984d65863e46da6afc0fb0ce9354e3cb957a9a8f19d43b8848d2d2d34e662d90f48fff11c423987fe9a63167c30093db27be1e540c08af5088e1accaa58d310fe6192c69c8cb90e66) (q (ReplayFast.packedGroup 6 0x4af48e792cd1106034c099875714da167c64784890bfe316cafc40a994ce22445528b15182a4664a068c630f0a04cc54d875701a617fc244859f0152060c42b425b919a0e745848a690472096a09ac16f00be1fc40dd887910f605c42ce878b21ee4af48e7918d0062080c5398881026a1b041ff87ad0eb20a4a43dca67154a46641e783ff25f62a6c0698c83153921e621f87f10f2a06241ce8b09072a08e443c825b14e521e60dd863b25620ffc3d680cb24161f3a439c5f70c231e2c8e7875724650a569598a9680bf05bc21f87f100be0ea414a8611119a071c3df94c52c1e238c233914714ee2a94439841318c6382ca9b80d290e7331c53b461194f22acc20987011142318c0f193ff0c3245840698e77268e2aa214ac29510f20c562158206852b06ec1dd863b0f2a0624584839506220a5403c829107f606541e981d700fa36cc3d38133264e44ccaaa8ac2852b4ac48d989b904c24a0a02fc16f0fe219444398315052a299c539881510fe22048e788a10eba1d64308805e852b2c5436290f70f0a29dc54b8aa5052a43d218ac87921ee0c5243cca772b562a92439c16f0fe24adc1ce8b09047221cc12d8a6890e7096c18aca73062a205212dcc150d8a5034099875706e2084412d42478eae535a0b7ca27087e21cc0b782470752087c43d8879145a28ac2fa81c7298a1efc4aa928f0f160a6c14c8a6f064e4a4435e879b0eae0dc40229228848f21cc953416f8fe2091c1d4821f146a28ac215816e848f10fc5128247275a4ebc0c39644944b10fc3f88a35145628941ff842b1ed921ce51387f1119a0e745848a35145a21cc10f89b890e71fc45138a35119a28b41ff839d1612289436289b9045a42ec4394a278fe24aec95383a9146a289c20982eaa58b2cbc87b8afea5771fc495b8a2d146a0c54513528383a23e7a919d18d0d7a4a0a323c647246548b6300922ca02f02e480b4ca18b4e4aea281cca10a05062e0c59558a4d71dc493550d184ca43428aace4722a9413629a904c99c3198c67047998c0e1e6237ac65b0de9124632c84909843576c6104569815e15a2502c373140926ee2d289ba81c30adc0704cb99be232e28cac58d23290cb6338832c8fc31f844ae48478a1e211a735c3ed1cd54b066ab8c86a56743dc534527fa4fe40e4955d0f716194aa640a90f716214a9e51290f7145526e61ff91b3234e04cc4dc4b13968e40e458952a58b1e46c2950c077251d1ade0c486b722b54a3e21b821f06062014a57928ea52f03cc43794aea3631d0c3a086bd0dee0a348d882e2a51f061c8ac528b8b1e1624554528981ca215a93fcb39207228aa605c4fb0b2241ac60591c2a47f180c91f526b8926451217fc0fd05fd144625485108adb1c8c2b65253898a16a4b1049ff922202bc4ff51779aaa02bc5dc4e77a4a62aaa05ac42f01690f463118e76879f04fc8d9431b94b240e462040b583761eb4328928d234e00dc9358145027249bc1e883cf016a0c6c0ba9176a4f33be47e385a91fb53c16107820d07d6272a42bc20d10ae4202352c4431e090a56391829480fb01f40dd85f2852b1c0439f42058f5a06ec31d91b3256247bc3e7813301961d5c102429388560a541e882930d4949de3ca817d0c06539c6fe8bff0496189c35a918e8d4b46342ce86a5237949c63af8faaa4db2c44a1a8cc2a4d7166c31f861aa4c743dc64b45f982b617e202fc7ab00bd102e3ab875f081540e632390388817102c058525bac422aa2929c64726693b4e3ab875f1da602c2594c58b172112262ff848880bf43dc8c692cd0b3a4af42e986bf0062017c594808aa49b10ac7fb5249abea02c2923d25f2429323e2ff8c8e8bf31924a8c458b8b1a020c2fc44c7a352162c04184c68bf3131c2fc4db39b662b24b428d84a48b19649714ecb81f23b2a91fc3a10302055c04d81b0a4671eb40dd861aa45b0684a344d65873e3592914d24321bd48863b08faaa4372a647778a6a98872a9c0578a4096db310c0578b6ca4332ad40578a44a41303443b28a8aa01316348045207a9de456c391920ca37b1e2c8de51e9947a47a40684e79823239e28fdc0d316dd415631f94c69e370bbc78d4e658b062ada731ce631cc90e261c49054a3cf479c4875017a22a0732732d01d1cca130480b51e7815e27f2650c47108e632828ebc6e9093a1ee415151c59d2e3ec408c8e4ea36f0b5c05b923ea23344647ac51b58e9a50ea87ed0fd1c9d46b635a9606a33b14a480d517d801e5a4a8bdc2ab054945ae790847f1f5d04462408110a2c702ec165885aa1fb43f47d8515d8556039a88cd1191e41452e3109248a243188c8d6511d82fa07ca6fac7051be90c3eb3e830ea03313ec9c84e6780da2142731ce672032130c7314e67897612f4733511984a6393a419c8331d2d43f608b8ec49fdb06b40ce85e89e93192440f4f0f9fda3d241a18f0ea1931a4c86450df830607ca868c0472789245e48b8b86a18317fc92b50ab9c5a38a42d48ddc893312e424c50a98dde0b1c955508f80664bbc3dd505780da22ea82ac38b0bd12b062c78ac0a0a71a6416993e8a0a30b149134ac18b061624560504d8d2e4932823ca3915aa020c5bf50439aaa08ec64d50418aaa422a7bbc0811eed3fc60638565096652d25a4cb49177a10ac5d74b49884210945d646f18de2584a517ca2f1692) (ReplayFast.packedGroup 6 0x4b34acd8d28899318ec05892d91942460a262c64b2665122e2fb916f206651846a5448992e638fa02fc05f03fd11b616e96b301ee03d43fc808c8883032caa78eec872b02bc4f8914d113106ae85981aa872358049a8918e858711043e1425b815e104c1fd8d78840f0c8c1614123a15a20da054c0fd0af259d203fc22506e1017e3f8805f0b1e02a4091846500fe25544668311040e0c0c10f8186840f05bc9608171238e4af48c6878b2136081c0998ed506fa034c178932705ba329203fc43f0fe2048c03f80a90606017c12d821f0722163c94b91b120c21c8ca0981330e5a21cc6a58d67037649d46b1906b28a648ac40243918b1e2d1c59c842b254a4a5c76389150e460bd41778b591eb63fc47bc425b887e087c181825a80ff048c02f87f100fe05bc96091c7062a324a0b7d2ab167101fe09180a900be163c21f87f10f2a0624ae78b09072a0c84191846702de0e44115822d06b201fc868811f1c9e074471e407f9aae25444a98b092b9e06243ca858f015e020c03f8c9f08da27cc84087230d6a49cca4587410e864e8c65391fb0cf21afc36b8ca9228617c43ad8f0288db03cc7e092831de50e460c4858f072227cc0f98723038a1d0483195f2872303cc8518fc10cc6032cb0982d882df163c21f87f1161a235c36295470e5a3bec3918b590dee44cc4f981050f7a01b430993e0824702a402f858f02de0c0c1d4821f024623340c34205a98a0a6c4aa83272522087c1b888b10eee426469c4187a52e2cdc8d84123887e017c054820502de0c0c1d4863b0b1e052c1c8821f0bee4a5c8d890610e46504c3ff813318c621cc06989a902ba1cb46a2812326ba06446a1816b28a64202091c43f0ac626a43ff821f07520c0c03b944b1ffe2014141907d24d217fc36581872c6e048a1c8c21f04b7163c8d88723226627cc3de80f32c2653747e0416f88ca05ba123c77702ba0dc20b7c20500be02a421f816f298a0a64233858f18c6034c6ab86a512aa3e7c123808304b603cc16e8fc125064af4640839118fd096e0e3954322b227d42ed87230fa21d043a187c7128a473c86f8d6b1901091e2fb858f023e3f7c0e8851282df05bc102805f08ce163c1238d5718f64af48e7820725063e7c7e087c71171091e3ca81891612355c63180d30b3e2ffc2ff86d5014e322c36180831cad08f61548f5c840b017c054823d0409074e10f83a90c76074c06594850dee1f3c3e5824722c1074e31d81d903a61864099825b225508f631d814b07520c0c21f823d043e0ea4181858f087e46c494b872313ea2cbc3c585f50e5a2d041498b4d0d7a0a144d28a6f0c5652d2149cfad05ee3b120a5c3ff25621eb43e780cb029508f610f863b0f2a06246b295cf072a0c8c2848311047a23040c192a50cb61c8c9f089f30e1a03cc16e8b3e847b06ec1ff92b10f5a1f3c11e83d2840b119423385f502de017c2c780a9040a4b144aa8327298a0a6421f954305262bf43c58f9f169a1af4581846d01ae074458289630722034a236c8b3038e046c08f80f301fa01dc0f990df13ea2c1c98e848b24e50a4e2fa8955064a1efc2c7843f0d8a43dcaa38745117e1c8c39686ff0fde27d459a8b330bce1e1408388571da61e6a102c43f0f2a062489a8aff0d8a551c3a287230dee1fbc4f9846701e6046c06586f105bd05be054863b03760ffc95891b323de1eb43e780cb02661d5c37b815592560daa054c05f0b1e1fc40548155040a01e406a9675023e03cc03b8293075211b424494c513ea119c0b744898752352c233887288db0ea421f87f100f259d40798795256e0624ae790c313e6279c9a890810e46119c11287410dee2b3a149c43f0fe201e46ab8c9318c21efc8ac92c108ce11942ed909b17c2140406942059aae1fc481c8c63102a034c1d4829308ce167c6ab9039102a21cc65f81c70f7e531447186310c9203b438e85bf040a3312149c3a9087e1e5495b8189072a0a4c391872d0fde334c310944f0b16333a149d16d0fa2333c1c88cd0840b1bfc75041558b1e10fc3f88b13038e31843df94c508ca119c0aa807901aa49fcb3a811f01e601dc912816f8e4613b4a15874282ab17d4a6287bf038e163c0579039255205042cf8b110f16583c4718f9f0c622d3432486bd1632400414540a980be163c21f87f10c765a1403c961707fe1eb495891b323de1f3c06580cd02661d5c37b86fd0df202a403e8d57102a0ea41b8815508ce21cc6628c830c9249b20aac79503122c24284826104ca471441993290aaa513c3f785991406452a054c651116a2c642fa95f50eb22c6c6418649162e56fc3618475098a1724236864680bf017c0b785f7087e02a418183a9043e08140aa8873111a224454b94c50f7e2554947829b14de0c9c03b86bd25222a6c2c485c7099206442e681330f36096e3ab837082ab10fc10f83a906061fc43ca8189119a573c1ca90c30a12224c55983210646318c0c180d30eee509c0ae815510ae420405b82d8840b087c1d483030fe2096c1028873154908161ff820484b706ec1dd843f043e0ea418187f10f2a0624ae78b09072a430c4dc850906420c8c45681830cb64f843468695051a509c099804520ea215c0658dfa830719d409ad0ff22661bbc37182da815305bc02f843f0fe204d412d82952a8653144aa829b05320c9405490f72136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c3d984c9075a094431d80af02d2570c0dd83bb0ca213e4289875710d618340a285c92d0a05e410f8367282656a401080130386173430d84ef0fb618c22e6c469015e1ebc3d885c50d7e1b0c36089e90cae3c0c410850701ae1824474859901d23a122e4c0af2432404454c451380be0dec72380d309920eb40b494f906e23bf4858830b283913e602f837b1c8e034c26483ad285e094405781692b8605f40c6844715ea13d4284872309f21d5c3ed87d90ee621ac3068145027211a423a874322da285455a89e929c249cc23686ed0b2e14e46c844f981a6017c1d6816929f20dc41858efd13165072276c0af2d0a56ac55f44c9815e05a4ae1805f0daa53ac3f98e470f66034cae984a90b323c4c80e90350b52074481691b91d7112a6326895f0fbd123e8468af48883180c0be84470f2a2bd41d083991bfa1102245c7450db2211a23ec651232a3bec3a186d90e0e1cac43084f90cae1ebc30d444182fa539c38781b087c70eec1fb8df28797083c104836886fb0f2c171437b82d21fca101c7351f9d07ce1078661041219cc3bc83688367199480a8e8e82df031c318416983ea017a09ec58f227104ee54495f5152901f624084e880bf07fc0b7813d00be028c03e81c7087e1fc42fb916f027605a40d98965247a05ac05889550c32456408580f305ba358a0d9c13d28c205ba0b4d461154904f609e805f087e05bc09d925d00fa071c3f880a31aae05a46858c792c1e080a0b4c05f027601f40f9816f00be028c03e813b027a318c05881690e4606cc3c58171087e355c92e81c70216583c4aa831106f60df41018c7305e20b72101c467228d07ce21f861912a906ce0e3843f12aa186408587d11a0505a60b78c630162017c3f8843f00fa43d409d878f12aa40f41da86490c3e504400d94c50bb224ec23387930bc627d4079813d1aae497405181c7259640e445d855d2c1e16640b48921228e121c61b881482d30b74681413d80be05bc09d87f10c762a5454391cf0b3a3cc403b91cf0eb2463433d86bd0f1605c444285f7259a1afc546884b0bfe2a3c92b86ff0b0612a4a65413b927201f602f87f102de01f409e848b206604ec627816903e6080ca308c931b0a0e8c8a685fb0366123a101d23d016204f4819864928c248ec3ab90e10b1636020f9d46100f104eea3084c880fb05bc02f87f10a260f8c6ab925d088202c4309807d02760c0c2e48c792c3631ca09dc1f302e2110409d8d1918f234d40dd878b228e08e48de940f077a0df209dc1710b1e18ec3c5909d231a473c95e875d0eb2080c35f813b1f3e0ffc3e381d1130611f468841f399fa342cb0d8d0280fb1fc422080b103e604cc95e8cfd1a16320c03e41f388ce1fc421f844101621924993807d09da17348f7875721de176c1ff80a3076a07cc3f745cda13a34ba276d09d1a1d07ce3918441016219242c7859f0b9a18ac085863103e613b4277920c8c5718ec0d981e903b2032c97b88328b9b34649268d0a80fb01f468543b58bb21e3c1da44419232426c95c43e380be028c0b787f10a26463c2e6861308ce0f8c220848f0c56188c0e295ff0156396c831933b05b118ae23387f1091e070c857862a891f028c233843f03121e54aa5918f0fe207cc2328b09272a01b49cd848f0c8e0cdc0108013005241746fc86748c8f19aca33940705be4f84082804d01d118ae31181c3104a55a436f83368883017c0b787f10a26163c051918f0e461734309846707c6192422080ab0256057c99d80e524460b8a220c05f02de1fc428985cd0c26017c32480a3231e0f8c65c8467087e06243ca954b091e1ccc08581b30386071485790630881123e332873119960cda220c6490b8611bc247802b088211948614441a8fa432c22082da8c27184c03c8cb123de586c3ab8cb721c21924309858b1969184e31d90392d063462289c5131529173631d80b102c604fc48c8c631e623464b418c1500f231e423283031de513162ff84c48b932a2463691c719f916fe493864b209e348433a45139512586c1e78a8f0162320c3248d2689932acc8198a9482df144c0e385bf00be028c21b87f10b92163c2e684c912aa186408585f50c2605bc2088b3916ae1e2c57593390f4648dcb598b530d7a11d403b90c082df18ac0b7846506063e7a315cff511aa2cca309c7f10b7e1c74076861308ce35ec902410b8b3e042a30ccccb12e1184e03c88d5162117362e4858f0a26071c2df805f014610dcb0792cb0fe222f45968b2124ba40e42fa878b21ee2c3c57d8303298a061c7cf829904422d3486f86bd01e621bc14545c98b7e017c3f88a351452235451545bf9272144a2b1c0f3298a1ff458445138fe2144c2df8563168e15e646a8b2e8ac706ec28983f70fe216fc2b1940f099215e45ab8b390f164dbc99c87572b2d16fe28987f1099218ec2df8a2d168e4d242089157197a163c30c8b3f0c9225e40ec87cb0266032c37b93272b7e2cf42e3c47524c916fe02f80a3231e1c8c28987f1099218ec0dd83f70ac6503c2bc8b5727b204cc993916d16a515e697985128ac74bcc51a4147828e444a289c05f164628a428980b1014610fc3f88b2d23521d5c8d9961702662c9c8778c830bb22c94aaa87ee8a27017c59187f12bea2cb203ec50719fa34041ff807d0c9247aa276c5071a0a344c0b883ff00fa) (ReplayFast.packedGroup 6 0x17c0be807d02d202bc2fa88990f7e242c22281c7000a3c140eb8ea52212486c1d680f70c06569404f89bf2c1e4f2c9a1828915721af48cb40f780be01f40b481d7015e17d4884921b075a3a9444c890b01e600147828ab52b8617243ab878315724d0c03fc15700fd01f6002816900be02bc2fa8aa70b1e03dc2cf860100fa06e46b784ab036e4f6c6868d3f2a7646ac6bc875717e23364870813308ea48dc6b841b9800a05a4057916d0e462bd44658d3e80fb03dc0028169015e2a9c6b986351ade017c300800502d202bc2c7872d01fa264c654854f0e8601dc6b8849f0d7a01f20dbc15b072903de0028169015e2a9c2fa89cf139a2724782805f0c7635d48af8d0d06f61f141f183f11ade0e54099815702a216b49a1906b1ae249d423c96b505ba185c0dc81b701ee53343fd8e7487e300140b480af154e0f8c1bd87b322da4ffc39186f7231e34fc3c596210eae1f7c30f864d1ae20fc4a1c43e386f61f140028169015e2a9c6ba915f1a1a17d402f863b1ae60f8c25c8395026616b42c786430e5a03f405484f70e82211c08d43e3800a05a40578d73154e18d46b74395939e3c140be84412b4a34fc7778c88869702bc16e8d9083af05a405780d11516482471b41058c761f3207ad277161100162fa81bb02d2017c31d80af03ae041407a800507ee45041a58395281e4f646a78da1026645e48d5439582d206ec08280f50c7617d4057805f000a0fdc8a08a99157e11b48d5434b8c7616ec99340058c7617d4057805f02d2075c07a8105000a06ec5458cff2d0a1e2c777817918de027c1a58d1d2c2e49d469281332aea2fc21a5c0af130e180c0dd9327090243845488c830266054c3ab8d2503aa1e6c38a8d5881eb04140eb84b9000a17d40dd816900be063405780d30696051c4c4898519fe3bbc2b7839501ea34721cac00501a605a4082834b028e02bc67f80a3015e051cafa8d252d0a05e43c585f5125a1e7a1a5c0af22be2a2a082c1d7000a06ec1dd816900be18ec057834b01a604141d394e702664f6454592751a3a438405585fa820b18ec1a580d3037604141ca83f7228216ec0b4805f015e122ca078c9707c63682245ca6b157e0f8e8bc94d4872b0414057805f02d20d2c069800503762a2c6378d1d0d8a585c93a8d250266574c5f841058c7602bc02f816903ae0d2c06981050c0605f42cf91cb000a4c9c24090e102661b4c87593d918de347c3969546820b163c23e93271522054c082434b83ae00140dd816900be18ec057834b2d0a163c0a395f502f2349457a87232a8e31bca73813324ea075443594051a3a032c497434b800a05a40578147151509b6057915f18de347c362919683af00140b4805f015e570c136834b072a034c300848b026612a40dd863b07c6075a245c39501a609b41a581692aae1fca1cac26d069602bc0b4800522be113467f434b8c7617d40578169000a017c68d8d4d2282457c8d58d9901a61d5c6c493d884db0d2c31d80af02d2570c00281bb00be05f41d3826d07ee45048af80d3072a1b0c6c58601015e4984247864b03b22afc06b8da0872b017c31d80af02d2570c002834b04da457c069860122820fdc0dd8d99156a503c9ec8d91026643bc54294e90ed601dc4f589ed1326364c9398af4869702bc0b495c3000a017c3f9834b072a122a254c64b0f49123e300848e869705a400280af0fe6570c02f834b0917034c300864b0f4a122a247c1b124c248b2245c169000a02bc3f9863b0376017c68d8c9507ee5354236cd9d03ad0e56057915f21210d2e0b480af22be09b668d807baaaa2bd2002c05f0696180c25c85f503760eec0b4817d031a18ec057837b0f8a391c069807b0266055c2368251075a027c86a886b07f63bf43ab875b0ec6087c9e983cb03aa16b418880cb08d211d475b847d072a495c35e86cb0d9209b474795a90f1e46ec79c85e9000a127c24592751b361d143a18725108d122e44a8ab71572000425387250e5109b692b821f09ea3a24136837c88db017c03d813306f6391c069834b097217d40b480af091611b490d448b8f8a06ec05796850b1e49d44359075280a05e43ab80cb08ea3adc64b86c5091511b602f807b02a2055c1a58169015e29ac362848f020b225c2bb847d020a2ae4083906a80f7017c1bd8e4701a60d2c25c81bb02d205f40c680af2b4a13242e6968502f215bc03d86c518fa24f44a0878b26de1ecc3ab8e33192e03d693a813908d901ee2b7858f0bea05a405787a30b8a1e2c3c487870eae1d8c3d989ad136231f4254954709da353c3a2807b24ea0b7436c813901ea20022e6ca6b21ee2a62276c5f5015e3bbcb598d4e8993017c0be834b2b4a05a405783a1285e1324362894308811326057805f02d20d2c4a4923f074237f4a17848f020b159c2c7857708fa449c55c802b020a41aa245c48b2a8d11f62c78e648697017c264815b01a604cc0b480af2b8618ec2fa886b0eae16b423a834b09da443423487631576166c0dd86c30f6617341558e33156e27bc23e45cd837605a477e90d489db06ec31d80af156a5a148a681d502f22d746c8434b899204cc02f815b01a618ec2fa80af02d2570c43585ad08d21d8c55d859b03762afc5008d9909da0d2c361847d83aa033423e4513a4c6353a27cc3ad088e1e544a4945a8993017c1bd8e4701a6)) (q (ReplayFast.packedGroup 6 0x4cc23a81450f3504162f5812512c61d7c908878b026611d408241d781ee40e405880050f7e10e40f981d70bd6258c777813303722fea0f9cc0d03af1e2c2f641cfa0721efc002891f180e258c908813308ea073c61781d31856180c2558519023e13942c88c2c83a717b4a69916c839f163c31a8993232e30ac03b81458d7a574209dc58f01ae1bfc304863b01ae1bfc4c889d324e904960029039227a205208fc58f0c76035c37f837f05ba145c391943e820703dc0028103023e3464ac18c24823f049408f810312fe02c42f580f701f20514907412581ee560c08fc1030162001409d904523dd040e092811f020602c407b813f01f2483c0b9817513ca27840da856f075602bc2c79675260603343fa8839082e0baa08fc11f020506de67987ee824b02c42f580f702060494ac180f911ce483c4d381458ba205d40b9858f0ebe48442f6879b26061b0445b4125820604fc23380b101ee0eac0c0811f024a10f4103825d02720604092858f253e4c0ca86807706e241dc116822b093650740e891fe827351c43bc9097286504964a389630b1e4a7c07c813300ee483c83b85d10bda333a08fd58301ed040e08180f7016217ac31d800518825a0c03c813f0756047c61a8eef0c9e087c2d7821f03660c0ca1886bd12b23bec74186f70cd64f8208fc13f03020eac05880f7020610f4103825d08ce00142c785eb0c763104b418079037615bc49b8931024a047c43585ad24ea07543ad8763189a032c779835905c61bdc38693ff0e821a843938f02823f00142c781331f3e074408f811b00ee03f483b8ce518a23124361916d05de333417b80c71f0d040e05885eb000a49243af81032356309a081c0b101ee001409f81032492258c099875f18120eac0a281d10271051621e80f70b1e02c400281d320aa2fdc3d389db2a8d04e60c0858f023e01dc83b91df1871040e002863b2d060c6a07bc7f101ed03fe326907e81ef040c0588f311c6e02c40818f310bd603dc8d58a8681ef02c407b81031e6206dc54a813f086a221c44294ef0e46258c09c8145026617ac07f8a6529ce45b454641b7800a29542d58a608207040c07b9125087203dc05881b702061fc43df813f075617ac445888f154a1d7c4b181010266051409c8a7701fe299c0dcc8b114dd03fe36280ff0f35040e05880f7036e04fc1d584390f7e1fc40028a570f1629843af962114b647fc306813308ea37f40df90f714a2027c525931b2baa4f3452986c902060dda0dbd109027d051e1128099103201fa09fc00503f10406209951081ff1e142e887890f0e29ec9078723020203fc3a5873e824b083c10485ae81ef02c409280f70fe204fc2d58a88827f457c68c413b800a30642d58c4081ef1fc407b41058f361af4aea40f7824a03dc0588ab312c604cc1d58105082629e409d8303043e53e46f1947127c104ee09280b115661d7ca6a8a68820b03dc1d582ea81ef1fc409d80b1024a0cec07b8c63145903de4f089e5168e041407b413b816204940028af1027e258c3f88c40824b1fc40588125028e04ea0abc00515ee40cc61241258fe2055c058925f024a57d45524125824a055c1d581f3087a400c12e831106460b04456807d07f601e40db82430606087c0c1865b27c24f3c38695c103423ffa0dbc25d06220b041fd8079200610f453986c5085e4a640798c5f036e119c7de41b78daa4e9435786cf0dc241ac00c81cf0cb608f20c8d00512b1055e3f880b1000a57d45304125816204943f881572bea28d20abc1bb0b3618ec328891922ea17cc90996630be20f041fd803b0d0e186c28593831026427c082847a824b02c40028a23079e1fc453040f7836a17ac09f891902da484cb3185f1257a305407b41058d86462207bc75b032259cc05696150076202441a87f506320492061c00514b101f6217831680bf1044082400580be055c30080f702d201f448580f302fa00140578f0506f6030c6ff817881871efc0e391870c96167c06194c50bd21bcc3c9878f0b7d055e057816900fa242c07980f70b1e034cb3a8179088a071c0ab81b70fe6457c16e811b1a3a193438a80cb2c4506de0ab816900be01f448580d3088a332c4aa94c504da504430c88bb074e430a0abc0af02d2017c03e890b01e605f407b858f2cea05e42228ea5221253140ab8603036e041c3f981b903ae215c4df82dd0a25075e05782dd13e106de3018955298a1efc752844502ee22ec28c800f095e1fcc0db88a7283106de1ae83571bf9055e03e8445015e05a402f890b01e605f407b858f2cea05e488494c51d4a055c08387f3036e06e416e916d13e2353c391885724c62d6c87a41b9820e11140e3864d0e2a227c9449622836f05a402f807d1216041ca628ea501ee03cc22281c702fa02bc4f6834b10ae193438a80e52c45055e03e80af02d2017c48580f301ee163cb3a81792212165c3f981570c6a0d2c326851482af02bc6a88d930f16588416e8757114e366a07bc05f02fa01f43df81691216071c00280af1e0a226407b859f0c02055c3f9911b230e06dc55c94df237506de3df81c7230e13bc079938e82af017c07b860100fa05a405785f5121603cc3df81c7000a3c1455a95c302ae2ae40858ab7036e2a2ca9f84a9157d06de44c817d1d4a44249a189bf2435055e2cf854b094213bca9b8ab681ef) (q (ReplayFast.packedGroup 6 0x2d495880cb07fe46cc09987ad19e21bdc8d487570376030c07b839d06e2040c3008f0b1b1a42cc24393fd02aa4eda081c0b5006e030c081961b07fe1eb467892b1037646a43ab91b30266043c18883d3056e001431d8c0f02962ff46ab8a5c816b00dc0618005187602d4002953f183102d60028037018630ec0f18c0900be02d461340cd81ae161431d8175019902d62fa80f7000a18ec2c186ff1dde2fdc1d4830310e62bc40ad94f90eae29644ab87c880bf03dc09d813e806f047c0c6805f016a03dc2d38005024a4bcc92f8c17006d049607b818d0b4e0dcc90a411f80be02d406192f3023e4a04593411fac36017e05a81b5018603dc31d81250c02017c08f85830dfe05b406b81752299047e68888d51a85017e07b81250c0202d4061859f0302047c0518795087a4f6c899849f0e46129c02f91bb15825a8c0b6d53f1511047e07b8601036a18ec68884110ec2076494694d50f9654a40658133191a1bdc668900329d20c0c13282e2816b02d408f818d01ee169c923411f82da02d41d580f702b618040da80c30c76047c0f981730b0a035c0eb41f383c606d431d8a7926ce16140ebd14d0dfe05d630490a7020905ce14a8a97043e53e43c594130eae05ecad2925a823f05b4061811e82db02d40b5c0f70277056c3008d8d03020eac2cf89b70f2a10f4801906d040e20b4125880d27fa0dc43bb81d6816b030c09280b52ae2586c92f8b32816b0494b0d80c3024a55c41b983ff0676232446380b4824b049409d9125165d0496092879501ee04ec37f94c1168205ac07c8a2c82d7483c0b5944f27fe2cf209dc94b024904d632d8663026904960618b3f02da483c07c8aaa823f2aac4738d42820b04cc2e084752ad653f202fcaad00be344a081c0052c362bca061c1250206041468c80a3023e030c07b9315168e04ec4738d4a827719243ca843d074a09743f78a3101561c8c870813d1b01040e092811f036a041406180f7027610445ba81030af218043b088d512f204cc2c7932719aa3502081c1050146049408f80f70c921e5421e87ef02060e94a838a3082071c8c0da928d02664c9c8b681028277028c07b86490276239c67e413b8b1e1e5421e92592266344c391930322da032cac98d0e824b049408fc10501ee1924002811f1882306420894610ec22354578897902ea309a08fc105000a047c61280c301ee192431d81570c024f6409993270b7a43bc23a875702e5047e09d811f01ed04ee08280c301ee19240028c8325e6306c2638aee824b560c0614105820a030c07b8649027e180462c815b0b7a1d5c9938475027604946c0413b800a030c08280f7027e192462c875702b64c9c30085bd08ea05cc1d5942f0276497c78c92651ab505ce0928c48820b030c07b8649027e180462c815b0b7a285c3ab932708ea04140b980f70b3e18042fc815b0c9231643b7932703ae16f423a87570b1e49944738d4083af0eaca17843d0f2a4f6c8018d8d20da1ae48c084b6839f1b1ca7b4173800a30e4092c58f24c9030e0928ab30bea030c092813f01ee19240b98a89082254ec9468a9702eb04cc1d2843d146105ce30086490816056c99385bd15524a2c2e341458b123352061c0c3024b03dc09f86010c760494082925f0c9222ac552843d074a04ec54a8d8b146104ee80186010b3e4f6c35c8181074a097421e8a170c9217e462c82071abe2f4423381830a0244cc9a88dfa824b001453080f7027e047e3008104821f0e741b5410587fe46cc68391a68207343c59e8b751b0103de3f8800c819b18ecabe40a98756087c181808d9bfa172a006c0b122be03dc0588103015200140068c25036a15bc2c7899f134604fc0c680f911ce4a7c981920f1a1603340ba817329de1fd439188092a8e45b4046400d820a040c07b80b10bd606d42b78947015204fc2c7813b01f2239c94f9303241e03342e8817502e6043c4bd92b912ee4844006879b109a19f2087c58f077653bc801872304720bf43a08743049a20c484f867d2421041605880f7020602a409f80051236163c81c8c0508721efc3be904512c648440e984751836180c08284ab023e30748358591155e14642724105800a307c08780fd18ce3b62054c0f70152239c07b80b1015206d42f5856f020604fc884810507560eec05789c513863c6498180f9253e483c06a80cd00ee05ac2e785d102ea05cc3fa8839082e541c86a90771ab61b0c92940a9820604fc88487bf087204140028c3521ee300c0548c51028a31240e78303024a01e20e7c005020a040c21c87bf027e442461a863b01ee43dc60180a918a2051462484ab016217ac2c789372a860eac092807914de304410f86cb0d920c9c94b867524e658d2092c12501ed051605880f7020a0014081813f221230d487b8c030f1624d44988439077602bc361962122da4ffc3b1875b0e461c9c395885f14f620ac41f85e3028a01e4aae8417043e0c0c79041458b1e0014b2a87031bfe333427d8c4c815303dc054919700f21af45374125800a163c155967501e641ac38e80ed189a119ca464105820a02c407b875f01f248e49074105816217ac07b8005020604fc88484391d4a0eac0e781d70c06041409284ab023e258c3af92110f163bbc09984750f364c6c35e90eb17f904963df84391d4a0eac2f581770a32258c3af92110f16) (ReplayFast.packedGroup 6 0x6440ce80f702ea07e2129c0b1237e49c20cec19108ca067402f824b08ce117c7d0424b875e30fc1d784311a910676233824b08721efc9d781f903220674006846508721efc9d7894f1d4a3d5c3628fa5201a1b5411685191e3e094c126424b88ce10e43df93af03f206440ce800d04950676300859f0872550c3df8465033a030c0ad8777024a095c44d822b217a2f4414d913b07ca4fac8788c5b1ce5067621c83cf08ca18040ce810307e2226a126c4671c9907061cc8e0d17fd0646126843d08ca07040fc84670f2a0624584819106962b9c04086c51c9a0f8e9d38fa486970d2c6ab8ae8869717ecae7834b0642355c362858f1df622bc3a186f70dfe1c8c3408ae113e630a49a1434b8146276c1a54191944211e48cc86c51c124b245228fa517fe04cc35785ff03210786a77939522b5070612681f508ca0f8c0e0846704ba07d423281e102760c8c058813907a61d7c5e4958307810f4e70c81730c06023c88341e1a00607d421e80a322661c8c9ca83d28383290451b8a4f149a11e40e0842f0bea1b1409d80b10ebe07821f1d00303ea4424a7784670e464e5423c83d39d8603e41a58b70849b0f4c126848b21ee355c56d43d383ea0f4c1f18bbb1792497c5b943e383ea0f4c1f18bb916e2497c5e343e389160f8c2fa858f0d8a43dc3a28743175a1bfc39192f303822ecc5ce840b0f36337c2e88bb1250a49a45da43d387a62eec87b8bee87a710e423287bf09164ebc1f183d31772163c36280f90e861c8c39692a30e8a2ed45d886ff24d22eca245ca3f21ee293223cd68b29a911b655880f9187d0dee1bd8a3c8883243402f891687f3560c5d643f19e9240321f1cb6721ee2dc21e9c23b08623d9a1e7c4390f7e075a1e0cc5701ee2dca1dacd8f085a35b21d7c42b085e30ca1cac17114c50dde17583771b1d0dfe5c084750dfe14421bdca4f149a4bcc52041cf84a2073a1bbcb45153e345a1abcbc9175a23545cf434b8d8a0c6e2c7874286332ee42158bc686232fbc5e383f917510bde5a294a315610bae16e8d8f07ee34f216ec41107fe345a125c0b129c61b1412542c19b1e10ac6b6424ba2be092c3c58d08856f443c77041ab80a606aa14fc7151332229a14cc0b102c6499a14ac5271b6109b65af84111655078e549841115a507660228e2e83af00940eb419d8c02078c0ce41d780320044010814a8207075c08181d8849b2ee457394871499092e2f787a0847b15dc2c78a48846b1b147eb41f398062fcc46a8c00820b160c08241559e8e0d0c7f4413f88222a7a034c19500be03dc09f86010202167c0aa875703c601a40999399019625e417184110d2a523c806889b14ca239c63541d7aa1e474a034c60103c6040caa1859f0b7a11bc0f9829903ae4c9c469823502fe06c403483b50bd108d601580a502f606c20f9c1e307c2266416c938d264a14d462241038c9244ec996938d0532004c074837d0d2a040a0f1d0cb293a515c2de8013271a44ea0aad5430c02167c0aa8299053606740ec969721d2014c0eb8153033211bc015848d18b617a453d84b509661cca0ecc6010c9244ec0eb85c102b240f4a33837c83af06fc249804f020506fe074837d0d2e040a0cec60121965a5c2e0913b02b208d481e4155a65a1804b4b90e92196014c92582d902aa0b6a0cac0f7027e05d6300859f02e706043ca8bff200505b6aa185d90f261e3c1da893b0c4630da0b5cbd10e9e128a07dc3ab02b650bc300831f24f60d446c6836701f636bc9db40c39d4a056c3008c591e160dc41b5862108de08ac0618dfd0295040609f83ab01ee056c300805f02d604ec080846702af04ec3df84390756056ca1786010b3e043c3bb81570132024c0ce809f037e52c44a68bd122760f949f590f082af043c3df859f1086179c0bf8a7b100a2f441f0913b0dde0a8a087c7bf02b61804785837121de01fc23790b31bfa027c0df810f0515040607b80b50eae44940b685d1241e49bc080815682db17d43cd86c5102a251c53340b586e202d41b5416b88ce03dc09f813b00be1efc21c83ab02b618042cf816b015253e410f8a6f20b61ddc0ce94b082d7449407b815b024a10e43df813b275e0eac300816d02d6299a0b6c439075603dc0ad86c51f7a226c7af8ef705960b947be41258daa403432c812482d7163c07c929f1076483a0abc4312d3d055629a947e8297550c52f4125a01a1b4c647411f8d5229ea087d0e72a8600ac87883e507ce0c9c14f929082070b64171829b0e2d030e1ac8f4d0b8102d61ac968680bf02d40dd8037018600140818c4d021e001401b81030bea017c0618c4d2c5e047c1d78c350f1602d407b815b032a01e410f94f928261d5c0bd96212b4a312208fc005006e040c2fa805f01863134b178c35016a055c57b83a9032a21cc18180788207017c05a803724be29f4552405f816a06ec01b80c3000a040c626805f021f30941fb940f14c1040e07b859f006e02d40818601021e06040dd80c30f2a10f405193db2266127c391811f094e572c1fb940f159a513c2a9842f1582403a08fd5831591043e0b58103816a00dc9408a7d146902d601b80051882030c6c285832d462aca01bc103016a1eb41ff8037018600149798cf10dfe3072081c0b5006e030c081961b000a0ffc3d68cf10e0217d431d8c2d181e3bbc0a58bfc8207)))) (q (q (ReplayFast.packedGroup 6 0xc0c8b687d1236208845e8922111da2e7c5d18ba521021eb487080f301620bf418083bf20a90336034846500962c2411c915b29de531407987231e79029e034843d00ce119402581890a1217ec58495cf0f2a430c181887d149a029c52080cd043e081c190813503064f8434a868d229e5734022802b210202dc97540cd949a4bcc51e40a788ca1e540fa8a21161206248ad88cd29de531482b855b147a5a2c91e80b121f6477c522404b83f2012c0338069087a11943ca90c3060621b405380cd16e22f1c07c842f1d8e2abca4b810f043e4baa087cba9215e1d847e140cd814e01a421e846510da012c033810f087a1194436818106060332087cdf1087a028c8998723031a06a4ac7958306362f0c3618bbf09562822053c069087a119402580670f2a430c18183cf0212029c5b880f91d85029e033846500d210f43ca90c3079e0c0c436832929de400c02595cf0e46163c95287430442099c01593e71ed5012e0fc8a4d0c72019c034843d060611940c0886d0096290405380cd8276081c058813912c604cca7c40a7947a5a2c89f404b887a019c23281810a1221b443e95cf0f2a430c1819135079e0cac1948a3d00560264110828d026a060c0b5868d00962162034c06900ce0c0c232843f014e033408783191f41043e033843f121e24445dc830308ca071ca6287bf03ea0a6cb078ae725f23e847ab8bdd05e60bc482f8fa91d86316c0f68cb321f602c431f8e55243e4a845d440cd8c72029c0338069087e0c0c232858f019a23bc478810f175a45045ce821f254a4a5c391872d20c22ed4a09813312c602c40ae8147828e17942599080828f41c42b2862d21bd043e181846512aa061c10f8bd124422e72066c0a700d210fc06681f500ce0c0c23285f52a76043c046821f0b1e17d43c592a5252e1c8c83082930ffe504c5a6813302ba1af495e8ce3134a50c4340802b09623922087cb9f08563e82066c0a700ce01a421f830308ca071c3df81f52c1e163c12882ab11aa451c56c9517030d029e0348a4d147e11943c581f514424ce452280a714820c541bd40a7947e293443e843f00ce0c0c23281c70f7e583c46a905f147a06743648a6e80d301a40fc8067014e2dc45b38a3716d217d42c7878b08564bcc5b2808d02b602a418b8f651699029e0538a3f24be2902046c0b10c7e0232053c8e707f1023610f830308ca02c40d9875f286208d4458406980ce0c0c23284390f7e01a45b88b67146e17d42c7878b11aa2d94537821f0d7a4a9494b8b4d052501a6033830303f210e42328069014e02340f08bb8811b167c3df843900ce0c0c23285f5019a29bc10f810f02b61af404687570f36152482d87851fd90336300859f2a861efc47380f911e22e742c789bd0ec24c0c08e8bb5019601dc7d5947502d63e5c1f2819902b243c425985e90f1e46d43cc40a780ce0c0c0fc80690f7e0f3c21c80b10ebe029c5dc843101f23b1c7e19387294e113c3be40a781621d7c181846510d604cc0dc875f0efa3eaa034c06706061efc1e7843908ca293451f85f50f16235451e8a6f043e051c35e879b081606fc4834067814e019c5c38069032a32b2033c1e303ea029c0ec816900d229c40c480cd08ca33dc0c884671922019c1ff96171576393c65180b119063dda0f1c0a700d207640fc81e300be324460081f387fe01f20f1d003221205d4a7780b1001a1df49cf8c7722e245920ecc0a703b22e1405381f500d2062421d863908ca1e5467b85fb0322119c5bd914116ee081c033822b0b3e2ffc2ff90470daa023c72b41d988ce07e40538b6114720764ac18b7a83b3029c034910902ea2ddc058877d0eca0f4a034c0a700d2321c5c38cad000a44946014069814e01a40c681f903b205a4642818d03f205c4053816914e2119497c8c63193a02c4acd8ca301ae585c37f8c91298a119c7d382cf1d29076603480a716f22e1451c858f0c7217dc0b888dd031a47943c5859d257a473c84e918d0162411c09987570eba1d6435f959b0bfe0dfc2e04069814e076403480cd83ea05a4585406980d2029c23281f908822fd46008a51087203dc0f9878b0c02056c06187572c422fec993962d019a2ff2034c467014e0774220843908ca01a464281e188623e820ecc0a715aa28e45bc81f511ce2d820e7ca93027e2b4a0d4c1cf03ea2b6456e81a915d1073e5b88b7316ca4bcc5b4419d886e550c8418c37064e4c7a033c0671036434474391c126f506460f08b08814f06740c8816903ea11940538ad316be0204a4386c5049a35b423383e31611029e2338465032206740b481d9087e07d405381e303121e5458485fb040e08ac2cf8bff0bfe1b547cf83ff039e3e92115c465016204e493841e385ee0ffc7cf40a7887e07d4232932f298a255435b83cf0f7e550c873960f05360c9c4a781e30b3e08b48068c3718b6095c44d90f5014e08ac35985ff061e437a116c22d0eee091cacf889b21c21a341be41e388ca02c43af81e30ef23eaa0f1c22d11362564346953905c5076621f816903ea119c36280a31f3e3e94175826d03c6094c092808103b2093211ac1331ca1067623383af069606740fc819108ca09741f8813b064602c409c82351b1e315c53e8ad2846b1d7c70c81730c061b5411a43f185d63e7a1d7c19d03f20d2c232910902ea1df4a718faa8697) (ReplayFast.packedGroup 6 0x10d41d2818102ea1804ae78131005a03ec209859f01461e549ed900329de29fc86185530132072c0858ac108ce3ec2081c15929e1030e3ec836881271924b4b407d8b121cf2033c62725ae4682025ca47000a2b1a022c601219642d4a2b9696805b1fc4025807d00ce017c50f802d008a024a033c139005b012c03e8067005a024c061805f15a6030c02f8d8f03ea29f462b40c388ca3a9421a831f1cde0d44ae791d918aa5132049c04b00fa030c02f809300ce0c0c23281f9087e0b047d040c38272024e04981f5009601f402f8d6d1b1e497c62b4093805a3a940fa807d00ce012c181845f0f7e0f3c0619543114a00341e08ad3143e35b40158093089e4e1c08f407d821e01f4081804b122601160168067008a07e2087c04b17de040c0fa806880fb012c0168067060611945dd807d021e2ba2081c103027300b40ae81f8821f17f43084103805a442403ec04b03ea2dcc52788e7177500b6016804b00ce0c0c232807d07e22fba03ec103087a028c899872300ce1e5403e802d00960c0c232805f149e2eac574858f247a02c42cf8069031217ec09c916d17be17fc8dd91b117a252e203ec02d009607d40348bef05d6363c03e8c5680d3017c5278bc92b062dca016c103086a019c2328303021e07e40c4850922b62a8c0ee932f2b9e0eec1b9804b04a20aac22585fb0f2a53bca6283292186422c8208139143e4d0c61b8069005a19dcaee8fa1207621042194139800a293c2c78fa2821f040c21a806708ca060428481f50606573c025879510da53bc1e790c306521c8c04c81090efa0f040878ad329c652a2087c04b00ce0c0c23280f71226293c03492a48207040c08781390096019c181846502da052c5f78d6d072a2d7a0a5c14b03ba017c1ab8bbb03520c4c3c5817128a105b6051859f00ce0c0c2328439079e07e49979543263e531430c960f053605b2081c1030271052e0a583b518ad040e08181828297017c0a5410f80962eac0878d3c8307012c0fa814b021e315c1da8d3c82972eec5d58b73085a2f22081c0670606119421c83cf020504e602580b1026a457c5dd895b17dd04d65d5800d1a79033677f82a881531cec7d9408d812e518a025c04b00ce052c0c3805f011a02a4181821f04a20aac022846f1152277c55d83ff2c2e45aa054c08d0296019c181846503ea012c0c3805f043e03348d9813301510336046814b03ea012c0c3805f1a922ac45a292f91afe4ab4066408d830e019c0a5821f06061194046843d2b9e07e4801813b030221b41218207027253e40d281a127be3ffc0c181350d1a4f82046c08d03f102a61b894130eae006c8f788051a924bdc5a2408d8096061c02f814b00ce02a40ad808c8153087c181846529f202a43ab905b23de06fc03b8c3f2cf635fa0c3c14b030e057621b954303ea071c033821f06061194a6283cf0f7e255493e8a6f251e0a6c193960f032a0674324810b141a0814948815d1d02437a0cece7b1161061e0a5806708721efc0fc9109018602c42328a6f2a1a22c208fc4312905030e88487bf087211942cf860102b6030c53780a90eee047a0a5c14b0096019c18184650372017c16e81c903ea0ddc0c381bb033a2cac4c6918b1a66320c324858b1a590676025814b0372017c2328067060607240fa819c83930b7421e80a30f2a1fbc0fc886d1be207246118cdb1a2d07263b09401016218049ed896723de11b476241bfa3de2ac20dcc14b087a028c3ca87ef0e46012c033830308ca0f3c0dc856322b506e60d9843d2b9e1e5486181f910da0424194809901621df4a008c2315264ba4a5440998b3e02620d9c43d2b9e1e5486180f7000a167c0fc8131013326dc300802b27b602640ac8ce4833b1dec1bb4187839e28ca0a5c04b021e052c033830308ca0b747cf414b8096043c05180670606119421c83cf2a86052c0fc932f263e5314aec86190536583c0c3816d8216065411182211c5e05b453d8731033a42542cc92430a0506762ff84ab127659f20cac2850506570498582e2830f02c414c92e922862caa0a5c1f500ce0c0c2328439079e012c087810301621df40a592e91f85052ea008d090862308a087c0670606119402f80f7000a10e41e781f902071804aa1859f0146040c1118221021e047c0c3862303924fac0a5809302fe0a2c03981950bd1043e300859f033a043c3648186833b550c31181c927d6052ca7981958f1e316c14d8cec830f0f940c383e70536550c62d8a7b032a1ad43598fed051506561f383e52a8630dc845832f029605fca48411fa9621b342f3811e821f0f940878187805219c419a410f87ce0a6c1f295430cea316c19794f30295040e30080a3020619240878187050a2a0414641878c02167c66e881f29620664874410f813e4384146880512c253ca066c067043e11941b8813323fe02c40ae8067043e0c0c2328e8f21c2519c2a140a7a3d22882034d5430446088469b404b80d2019c1818465009603340538911008a0c447cf40a780ce01a402580cd014e0c0c232810f043e061a022c43d08ca0624103821f0a122c24ae7879521860c0c09a818327c21c4c34a868d229e5734022908127164baa0c3c58f254a1c8c4f980f325d605ae065811a821f01a421e80a32266019c066804b014e11942fd8b0904721e54861858f0e46062423295cf00ce)) (q (ReplayFast.packedGroup 6 0x5a5c2de87d702a644420cac79704862ffa0bac1810c02167c41683a7074a029c8aa808f030218042cf91cb25ae05d43ab8195033a0af418288152a162e420cec08f014e0e9c2cf86010302472c96b81750fa6065404780a7074a0e9c2cf860103024b5c3cb85e9096a45546a986690cce198c325903f235e00ac0988153054e16f45678529060a20545ca82550aee2e620cac08f014e0e9c2cf86010302472c96b87d902eb455432c864b0b3e2fc4b4b81a723aa391440a80c90a6a475c8fa40a78f2e19a433386650cb206043008e470c96167c053817520ce2fc4b4b87df02a6525467991cb105a12d48ea83971fe60e9ca4f82e282eb023c2cf860103021e5c2f484b5014e19a4333866302ea0b8c16d80bb005604c49c0418796fa0fb45bd418387ee32220bac59f0c0206043cb85e9096a20b433486670cca391c3258045074e0e5c0ba818302a652547f987b91a61060e0c0859f0c021e5c2f484b5239619a4333808f0c9616f4aa985231fe604bc9a241758c0206042cf882d074e1e5c1cb8509014e19943318e4705be0f5442a82a882d305a47e58fd30e6e3f520b4c1690e761ce47ec416984063f32053c715011e0604300864b0b3e029c16787d92d2e472ca6840a78fb21c540c086010c96167c5f89697239606aa047c08f0302167c30087970bd21acc3259325216a05645f880a700221f6433182e129de0aa2047c1690b3e18040c08011002a005c548864b264a42d40ac926b17e21dac053808f001e19d48d0904f0c620b84377817526d615820bac64b0c025534007859f096e4f6a0b4c64b2a9a2a442cc408f811e19d482786f305c1029e0ac926b0c9655342cf81810c02029c1d386d117e20e9485a9325211204e63ec859f0f2a2ffc1838592811f198c6a9850480d30acc77885a91ef500fe23287f1011e00fc016807900be2f2403483910522119c7ba4069807e023c03440f9ab362e4a047c93903f2119c01f87f129de24e40ba802d00f205a48018239086a0e940c08e7f2b9e1c8c95b813923c650ec0478a4f16e6244c07c958f17d249cc11482fd051e36d2047c03f005a01e407b808f0c02024c2e0840d1d2235820bac723005a1bdc38e88110dc61c6434b8093001a293c0b9c58f0e8105a61d2802d256e1fc40ba830902d105b623291a482070acc7bc40a78c02040a047c005152a392c612403f807e023c053815d805a112c0fa8140807f029c49c87c5011e02c4006803e814f023c016844b014e05043e2808f001a00b4053843d074a21b4058816d17120c7c0ae416d92c604cc3af92f329aa2e3440a94e703a62e42053c0a7011e02c43e2800d005a4adc01fc16d0ebe18e4435860d007e54441fe88f30e02163c3e48efb28864ffc3d487ab0d7e1b04781416dab562902053c08f0f8a00340b680a7087a028c8998723121105b621e80a322661c8c0b687c5011e0034058875f10d604cca73876717461c0403e416d82da0e940fc416d805a0c240fc87c5005a05b421e80a310da400c8998df1235a05cc30591171efd05ce0a592e70e3a405c20a416d811e1f1400694ef0e4605a448480a682d310d43be94ef014600b40c0886d20060ca48d686b507ce072c0b4860b10b63dfa0b4cacf25ce1b840ed90b726b2216483b8c7082bb1f14016805f171a2d8cac18a3a8247103c1fe8b9e82170f74471900681930af43b48ace811f00b406481690312042c1ce8c61011e28ec09d87950bf62b5c0918b930dfe26749ff8b95289e2e42091c6492b3a2ca2047c02d0192042c630839d03121f140478cf70722048c38e80ed1bd63dfa091c10b073a03242fd813b005a31840b486492b3a56ac56e8a410b162efa047c02d0192042c630839d02d21f1423385fb011e1c7407683911efd023e324959d0246023a085c0c902d200b40858b890ec206240fa8a3b15ae5104b138c3d02661e145c89327289e2e4c4ce8b948217032421d87c5005a05741d1816d0f2a028c2fd90c322660e44233802d08760e8c0c4850902e6042c38e80ed1efd042e324810b19721cca0b9c1c503860cdc8578e7d065a03ec0268f7e82db032421d815d0746573c0168af882bb032421d87c502ba028c8998465031210ec0168cf708ce17ec9ca9061066e197473e82310295057606484650321052e2ab8ace811f1b54047813d9e3a4efc9ac4139805a03ea08fd1e321ad03ee4ca8ace819307e407d8601030200b421e813b0f2a028c28091330e4603245b18a3b24b22e54a27813d1721032621e913320061e5430081810b3e1f1402f811f237647340ba81312006167c30093db00e60e9421e95cf0132259c064897c823f1f1402f8131087a44cc801859f0c024f6c03983a52b9e1e5409d8181005a29fc86389b502e602640e5810b0afa119c08f84111f61047e38e8c0514ea4cdc76540fb81f618040c0859f023e10f409d8795014646ec8998723047a4f4208fc0fb0c021f14016843d0276097405185012266047c9a8846725ce3dfc434887728bd047e801859f0c024f6c03981810f2a29fc21e813b014644cc9cf8553218e00b428083a52b9e39fc09880990396042c38e8ac108ce0af4a1d82650fee3f44b458ec9022633e2087c70127fd03ee3008181074a167c3e2802d00be10d407d8175021e028c3ca900329de06cc8dd81cb239a0f9a087c7c500be) (q (ReplayFast.packedGroup 6 0x24940da85830bde16842388a090ad227b44e784770d864e1209fc0af13fe00141aa8924827b44944d9413b918a02bc457413990fa02bc44c4125854a03b2082c30d1f6903e638c95da81ef19b401282a500e503b67bf82df006d02de16583e0816b046c43e4079816e48d442d836e80e70b841578037806e03b407c807901ee32ec0399401027101ce07b80b501f201e4076803719765a6458e84110ec225ac4b680a3015e05e42cf8601020a332421e83a520064f6c5418073197a33bc54886491462054c8f7802b099e335a082c079197610440578179197601e47218cd7087210c450d40f9824a03b205ac0f701da02bc0bc8c13016a057207bc03701da001407b8c05024a03b40578179007e001460388d500f103de07680af02f200fc07b803701f232bc98a8b110c02049403c915708224584099953f198a4c9c0a28cc281f34494076403781f203b40828cc9028200dc09f4105806e03b4002813d02ae01e409d8aed239e4c348c68757026602bc0bc80f7000a339c99385ff181e1bfc0824157815e05e407b80050c964494576918d266617fc673413d81da0014057817901f2301c3f8813b815e04ec0bc403781f203b40578179006e332400280f7180e391c09dc10100f10496057884e806f00dc07680af02f20eec09281f524be304a092c05f1c8e03da01bc0ed015e05e409e80ed02e204e401b813b02ae205407680af02f2056c1d5812506f100de3e280af02f200dc66b415781da02bc0bc87c502ad05c607680af02f2169c07b81f502834494609413b815e119c0bc40f981da02bc0bc803f0276050407680af02f200fc07c8cd70fe207cc03c413b81da03e40578179007e335c3f8813b00f22aec09c4141982604fe07680af028103e607680af256e05e2076cb99027e2e2c01f81fd016a04e40bc88e501f201e4a8e80ec81f328ec5cc813f171600fc0bc81fd016a07fc07c84470f6644cc18587230b1e551c8b68743102a2e4435e83a71e8a12ac0b8809f0c06125c274413f947604fc4738b62827f44a409f41719732112c07c8a3b24d21c8c3f9864d18161bdc0b9413f82f207d40a040f9972a28ec0c18b9901f204fc0f28b6281f328ec5cc8ad702f200fc5c581710fe201e484e91e5133a2e4407c8138828302d40a04183972a28ec5cc818308522d8a0c1d0cf027f2394229842508422e2c076caf9171902d60768b991476060c0d3817903fe391c03c8639027e02d43ab8e6d05862e3205ac3a102b6180478590ef06e202d49fe90b2827f03b45cc8183147604fc0d3c5f503ea00fc56b8b8b238e20540c3c46508ce18420c1c0ed173217d451d8b89030607d401f8ad717164af446a909d235604cc03c91f11721060e0768b8902f204fc0c18b8d07da11520c1c8e515f104fe0bc9129171503b6057800502f207d458e80ed197604fc09ec7f100f103b60028a83015e05e409e80ed18c2335c0c3818319dd061e64190e10eea01e20c1c1bb01ae1914b0b807910e204cc0ea40ed827a0014057817903ea2c745418cc9109633bc07680d7098a11941b6871d1d5504f600280af02f207d458e8a8319d204f4325858a827b04f4324800519d202bc0bc81f5163a162c541413d80f200145418ce919de03b406b85810dfe166438e8eba827302c40bc80af172d04c600c87950302083c104941f074252fc0c781b280331fc400c87950302507caa5844302620e9c0d38e470366083410481ab027202bc1828213139504e63ca81810032507c10681ab0fe20e9c0d3954b0886082447286c5295a0c1c09e4131874e391c0d9820d032a06ac8e84099a202061c057818280330064223899a811f367c0578be280331e5400c94f30302513c4db80a70f66023c325859f226626ac3ca80190302513c3d99133014e391c325873319721fc472380618f2a0604300859f00c101be0578bbf07da2e8a00cc019030226dc2cf860127b6023c3f884b303fa2bd422390c7210100660538e470b3e18049ed8795030226ec25b8a7f00de00648ad84471612077c0d190af17e100663ca86010b3e4f6c05384b720da060453f864b1afa1fc4723801929de0264399908b074e06a43718045060e132a00cc59f0c024f6c05384b700321e544dd89b70f66192c0e69187018e47dc09885051a8e167c30093db014e12dc00c87b30f2a26ec0e69187018e192c8fb81310a0a1dacb4b85210fbd04c63d991870f2a18042cf93db014e12dc836818114fe26ec3258d7d136e1fc40478e470cd613f486283370dea0e5c1d39605037246bc09c40998f2a0604a0f864b0c02167c0988443073225f45ff8241013107163258710837306ac723864b074e01141d280a703462fc43b5904f061a0b6a0d5ce470c960e9c0228181035606e416d41bf93fa001447d41b98f2a43b4aa541ab834606aa0d9c987015e23aa0d5c7d917e106a6723864b074e023c30087b9035206aca3e829f1a6106ae3e087b9014e192c10689b7033a413cadb41a9874e0e9418641a7927e02bc46f419d841a4afa053c1a7033a0c3405341a788ce029a0cec0a703020e9c284845b03fa0e9c1218b08832b10341fa8401177905d65fc80af16c1029e3cb86650cc6023c0c086011c8e167c053915502ea06541cc839723964b5c2f48db7096a06741ea9102833b19a433386010c96167c9738acf209a) (ReplayFast.packedGroup 6 0xaac94942f185562472175c2ab1fcd0b8e155960085c31edc01b42df8556238a16ec2ab2bc10b6e15592de85b30aac90b42d78556421a169c2ab28bd0b46155949a859f0aac24e42cd855647b213dc2ab04f50b2e15593bc858f0aac91342c585561c82161c2ab171d0b06155934e85630aaca0442af85564b82156c2ab15f10a9e15586da854b0aac41742a1855642b214fc855006d0a7615590a485370aac85f415782ae00da14cc70b006d0a4e16b803685230b4c01b4221844200da11bc2ab046d0a16165803684db0b4401b40e581ca00da12ec2cd006d095e162803684ab0b1c01b4253853600da126c29d006d038e0718036843f087c01b4233855608ca123c2ab0611091615582a084870aac38f40ef855603ba11ac2e3006d08c638980368447088c01b422f85b200da116c2ab0e3108ae719803684531c5401b421386b60d6403440e7a2fa039c0d380bb07cd082e06f8e0b055a379208fc89d023d081e5e38313177108160168037040e0ae407f8de501960812103c02d006e032c07f8e0b040b4b9c15e87dd23ad03fe016803708ca03fc34e93bb0fb2080e23391a483e73a4c1598f7281ff119c01690ad01fe1a641198051228a004432a80370162065c03440ff88ce00b401b81f32776196c32c865d01fe467c23281e481ff08243dc906701fe4df422f932c83e7466c0f9802d215a00dc233845f04061ee48a893cb03da02c2101c02d08ce4f2407641f3805a182c9ab81f30c2a119c07641f3805a08bc00980110462197432d860b23361ee40f98335086a4fc20f6c1ed283907ce3dc802d278d01a67c08069283907b693c82bf1b7d01a60348dbe83cb3e9c7ba82b51f3d078e53880051471019e3778144801b0034033419d801a06720a3c00d028d078600684f883bf00347f940ff801a03fa0eec00d26850766006885683ab003418741d3801a59f20e7c00d21bd07360068caa8393003467041bb801a34520dcc00d092106d600694e08367003479d41ab801a21d20d4c00d2481069e00690f0830700349394179801a46820bbc00d18b505ce00690fe82e30034841415f801a42020aec00d2109055e006904e828b003433a402b801a00aa0a0cfb31e520aec7e9413f9fa63ecc15f8e9e8247104c091413b805a052c01b4131867621641a2812b0262057a09cc02d0e3504c60cc8858824b0db47b0802d015e3d4a087d5811b2e15cc6d240f7ab8657dc55e40939c1e43746ec40918c924cc42e14027805a4efa011cacb004615dc2bd8ac680472b2c562858f1b590076049801d01ee261c01188c311f6001498a89228047007404980f70bea261c104820f11f6457c4fb818f0eae46ac09889ae803b00741dd80af012606cc01188d90846043a011c3ed015e040488f88ee803b04940578093041a009c00a8023041e007447a83eb11b2109c048813106a9049604986730412009c00a8661041e1dfc0d981671dc5043e05780930366416447a41018f2a082c107844703120e6a07cc7d91dc503de04991e681d70834104860725ce00da05ac2db159e00da049c02d006e02d43f8820d041e03e41f081010cde08243308093021e03ac07b8f3305621c647c1410f801a083410783e10ce619bc01380150046082c3308463048a0dd44d44101881e0fd44f14093841a0824016803725ce2b3c330866f0fe21c7c29a80b50ce64cc404940f98fe202d401680370ce60834104820f08ba2b3c22c9331068903de07580b5005a00dc1fa83c908c63fda075c0b5005a00dc1fa820d08c63e12049d1db2ade024c8b940b58fe202d44c0802d006e19bc1068661041e268438c87011f0502d60168037041a082422e8459232100a64538036804b1964235401f8c424c8200bc0ab292a1d4c3ef400d802e1fc400f800d015e249400289fe801b00a400680170c960092014c00d002e192c00f88db08de168423886012d2e05f43ab85e90f0a02d200fc01f015e005c006864b08de04e40149697136e1d5c4d9878b016b4dbc4ff4029801a005c32589d50276162c4f6402593aa04ec48191eb13fd007e8b388fe802f1fcc00b801f005a00dc336865f0e3e4da450f89111422104c6fa4017805a005c01280e701d5007e00b8029004a007c01f80b51226271c0029125126502d601f85f5005a00dc006846f0cda11c432f80b511e203e4075871f120a160ca9d8eef11da23841d480f7020222bc8c691a50d7a3dac13995e4820300b401b857509e621f2075c00d0cda197c07540f9802e009407340b5805a005c01280e7005a0034336865f016a03ae32480f8816b001401680370826005c336865f0e3e02d411b81011bea24a205ac02d01ed003605a87f3001a2444016866d0cbe02d438c813f001a00dc00b802501d6039c0bb846f0a7a1644087890281d700b4012801701d619b432f80b50e32119c092413f801a02d4489400d805a00dc05a800d143e104c46786710cbe1de43368719205104f62338ace816b04f43f880b511ee594447f40b5827e1fc409e84730b424fe44828029003e005c012879d122205dc47f846f0ce2197c894858311e22bd4466915b0e461dfc47680f30aaa1d043b280b50a1e40c209fc13d0fe223fc8b388da827b1fc405787b3028227c432680af13fe0014492969b027e15a409e4141815e27ec4ff8005124a04fc09e80af000a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbe005800302ca087c01686270c3a1f7c2cf836f16aa2fb4204830d1c291026204850f1c621f1c71444099b921f1c6e7436f8016000c0b2821f005a0c3404942eda15638c46e7803b11a21a0c28780e10126095c06f41658c4e18743ef816506de42ac6eb82ed057e373a1b7c59f16aa2fb45b78705081238aa0b2c6270c3a1f7c2cf830505da02c40b28b5485db42ac6eb82bf058337042d48dca82cb167c05780db1b52104c6e4400b8b46167c005869d0efd002e00582c102ca0bb2182cde11b9e074471642ed8b3e37647058dc5012638641a681d1174d0b062ee85d5058213a4182827505950b0613982c1059700b4186400b8bba1754824800b140e09b416084e88017000c24492d30bba175416584e90d26167c2d1877f0c4e187400542cb80060824815937d01be0b2c13b82650bba177c2f085d51ba60b9c6f742cba5a652ec313861d0fbe167c6ec8e0b1c2a48bc0498e19069a34ea001c0030c4a177430e85d50596150434c82ed09d2414c1cd8297013e037c50987f103fd0bb61768275048d0bb634c829701be370c37486c906dd0b2e00182ed0a5e124c1658275092b458c15a449385da14bc0268003041216942ee85d509d2125415a80bb092600aa24ac273048d124ea3b93c0891b037c14bcdc50566382a001c6250c3a000c2a08229006b00b43f94003805a141c25c82090c4e16942ee85e10c3a1754026829303be0ea404a84e9000641dc433800b8fbe1fca001c28501be09b4149859f0b4a076c1b283590346389471086830dba002c43088632142427c23d8003006a0a5c6de83c31b75002e917800a875300b40ff42ed8c4a177430e85d50a7214ec27284e304f60a4a11bc59f2b71084e7be82b31f6504e62338138840b160c2c78a4682730814016848902725a24016822f0d3208dc3ee87d909190816102968900590816244813905da00b410283a90426117c1f08fa126b607cc9a98fdc83e70ef40f94213845e00b41ac91f301622574109822e85db117c233802d091204e474c849306223a341768ea289271a6409c848908ce08ba09cc6e9091204e434c849188ce00b42328e951f3e0ae478f448f805a08dc1d48232891b08bc016933b00aa0144245c06901611226401802c88fb4b0c23c44779c2243121bbc477218a0ddc77387d5082911e6016846708ca464223bc7dd0a6e5a2211ec477047a15ec5f3440d85be065c2064477847a293203ac5e10bba169403a44739006457429b80b9207e1f541bb44718d32014411943db85be0f6c078c2df05c603c4122446f88162e82236cd5d1f590ece2978802832f065c00883b2889715ac8e4440b815e102c8b38b64881702bc20591291739102e0578a3d1752163c22581ff0816456ca62828f0146463c39180f305fa551c11c8b77074e2c22205c44b2ca2102a0d4c65b0351042e1ef810a88d74944a5e43cba70202d200ac65d00290ab608082ac80cf0834033407f875a01fa184c04d236d08be973822e85c3083c3a78144839319bc0e442bd9cbe0b820dcc3cb0611005600a81b8846b0af411a44639b2602bc5ec42b581be382c15a8e1488bb034c5e243f981ca0fe222dc20d0cc619ac3748c2088b32f7c0578d9880eb01d4015444f86b20b42214d03f065d021e0438a2e884f379470582bb1c2910465e584111b310ede1db87f7085238e21fcc22104690ede1fc8426863f0ee418f83b68883396472082bb1c9d0b5e06082d7056110fe114853c887b00145be428185020c3221dc1a707d10fee709863080cf1aa40334195832a102c1fd83ef174110e66aa8005175d10de55e8005148510ce7d38fa50e6a3ea2218d2dd092a0b5483b442f834207fa216c0af211d10a608a8e3487f3045c1fc44279cf23b22212c52b0a391066211841901ed108e2c185871579106620c83eb24d211f220ccd9f24d20fae1f58da50af62af21f5c58f0aee2ae2087c10f015e0faa121d0c50d2e090a20bc0af1759103e0a9802a881b0c2c2a0416f888a1f940b7440b973e02bc68643ff883202bc20b43f99d92044c74e43f59aee02bc5e343f38d3208b21f8c425085635da1e4c3f117de2f4c1f98bc684b7096c1e443f1815e35dc1ff8daa816f1a6405b400b8d06002a1f5c3eb17ce15cc5ee43eb8b1215dc5ec41a98cc613f40d443e3815e00146d543c987922ef41fe8bd487a70d7c1a991f8879f0fec6c743c988120fbc5e442aba63245ea073c2ab01cd047e155811e87830aac8cf43bf8556468a05bc2ab21e501e61558078806f02dc01b414b8556052a0e2c1c5006d042e155810a833b067401b40c98556032207dc2ab01f5077e0ef8036876b30a401b437d86fa00da14ac295006d075e0eb8036805b00b401b43af855612221d5c2ab205d0e9615590b687470aac8be439d8556475a1cdc2ab276d0e5e1558c4a872b0aac73e4391855645521bfc2ab24690deea7c8036837706ec01b4377855631d21bacc31006d065e155819686df0aac8c9436d93ae00da1abc2ab1e290d46155863286970aac9aa433585564192197c2ab10b50a8e15582a2865b0aac8a9432b85564452191c2ab15c50c86155953086370aac40843198556265a18bc2ab29110c562278036800f0aac003431185564952187c2ab27d10c2e15591e286130aac8b443079d6e00da182c2ab15410c0e155902485ef) (ReplayFast.packedGroup 6 0xd6c3ec95e306160242013c467005a03ec013832b845e08d4171c6e90fb20b62013c02d100603ec3a7820f08ce00b417180b5084e02ec01383df07ba45ec27e832a804f119c171802701690cae32d8631035219243bc42e385c616c423c42e3805a0b8c195847885c703ec3ec845f005a582416c40fb81f604e4171853709210b8e233802d075e08bc22d83df05c5116e07d83af08ce08bc374802d01ba0a8a1d7c47d01f50cae31786290c460f7419042bb85763f6a07dc46501f50aee79782bb1f7103ee23380b508b60f541ee8235017600b41bf837101f6119c05a8235017600b419583ae81f7119c01680fb29dd116e233813a887b011c169440f8552418c97842438a42090a204c42107e910065e3803f175a17d452088e716d21fc40fa8bc915ba471c46a8b7b030e2e7a1d4c33b01461fcc00e80af02fa44a42298455083a0fb42008bad038e2554a6286192bb2094c3078bb307522ec430191bb0f0a05dc897911b176d0ea699c856d0afd0e0656f8005169d0c6e0a69043000a0c6a0acc159081d0dbe41282a883b704a40ed436582ee1fba1a3c5970c1e166219ac0d3176d0c6e11d8bae861f0c3c78083491e6d0c3e19f833d1dd50c1611e80af07d50bb62ec811e85d7031484940a78ee21dac053814485af326c0578b84859710748998b50859300cc74d93928583082410680b4857314bcb4442979d6a3ac439a8eb28517179c2ec83a506fe06c212ecd6904b9099e053877e84cb1ee4175425d948603645e6422787420da20a6c43d193500d601a814d1bb60d246f3414d867e0cf46ea40e1814634c206ecdc51c160ae46f2408d879600ee37786e3016900d670d8de906863772017c02f250e288a017ca21000a28ca005c2610619002619a826c8007000c02a869f0012123c005400980060024150802d0015002600487c50fe6119c0168003005e00243e280550b3e257410486250b4a187404680350516136404b802b0176284c29f4035801203843808e14805f167c001895d0bba1754130826704ca0e04275852700160204016400bacb600260178009006a000c15080e104ea002c70a40358006135c01d8034801300bc01d800301ba00240a68035806a38220a6c5dd0baa13ac001859f12ba1a7c312861d061e02348b187d90a7d00262ee85d501ba13ac01780030b3e257434f82090c4a168c2ef861d00120a841878265011a458c22d853f028a0c6c35d40098006167c06e8035001243640a68e12801300bc001869f0b46167c3c083650c52257406e80351736189c312861d0a7e382c12e80df07d237646e28e0703a2002206ec02f0006136401d85e101ba0d9483b83a90006167c4ae85290a4e380c04040dd800600ec2d290f900060c2c01684d90bc2037201dc59f0b464dd2017c00300aa1a7c017848f00760c2c15081b9875a07fa0a6ce110e76385201ac59f12ba18942ee861d0baa1f84136853e805f0534313861d0fbe00d40dc802f056906e68b1808102cb119c7b8414d8b3e000c2ee85d50fc23822070c5dd0b3e175400187e1054202343648dc2811b167c06f82b521b20a5a01dc59f00062574313822b006900be23387f28017000c15086f700aa167c4ae869f0412168c2d285d5056a05346e2852901763844015808d00ce1cdc70b400987862f22001c00b00120d7c704800b000600241af84b904da095c14880df1c4a387c6e3803b1c41000e005800906b20d941af85dd0baa000c0b284e920a6002c004835f005e038415f8e1e82cb1a4c0dc40e1801600241af8e24805f002c004802f06be371a001c02f0012000c2388081829a3712001c5df0baa002c07085dd09d200bc14b80df0006089c1328dc5029a02046e1414d9c160afc70a40e1801600bc14b80df00120d641b280030c52189c31285a30bba18742ea827b0d26019c272937f0fbe1fcc124845f05ad00be00188028013002c2ee85d500120d8401784e901c2281c70440e1829a038400181651b8a0a5c15f80df26fe38520b2c5d50bba00bc2748275048e03820a6c00b1ba20022070c00b005a00241b085e1005e037683b81fe805f002c0048361005e414c704402f80121a7406e830f1c16385415a82bf005e371206ec00b00120d8406e80df04ae382206ec00b0012087c06e836101c251bc70440e18972371c7108e25007700ec341850f01c2234206ec02d061a382a040c3110d75002600480811c3100260048003100609b2040c0090006024c401802d1c16189c2cf861d05261f7c70a87c7058100be001937c8013002c25c830502ca0b246dc8dc51c32382c19d859f005e37647078a0f03a221244268b6f068e207440b8bc5029a053c1f78009043e03740408b82859305942cf80b10baa177418284e904ea0c32160cbed015e36a20b2c5d50bba0c142748693000612e417682c1000617542ee830509d21a4c049827521560b240b282ca85db024c8558dcf059205941768dd685930b2414882b301bd0c1600584b9060a414c1b7809320a6382c2cf8b6f09122f141f7825d01be0f0c2044489a0a60d1e1dd8e191bb2383c5078845106a0d1c204ce0706a638221b7c30520a6024c2cf80d2860b000c313859f0c3a1f7c0b2802d06de02bc1828489081236a46d082c10c4e18743ef80af01ae2afa204c59f08121f1c8558b548913373471581d11bbd)) (q (ReplayFast.packedGroup 6 0x7f4053822f016a005c10587b3082a14bc24b864d298a065407c87d9015a08bc1a583a51dc621641c1911903d207fc87e83a703c503e600b80a7041602d43d9822f082a070c292864d06620d2c07c80ac814f3dc400bc02d045201cc05a80e301ca005c05381050f6608ac0fe81ff02fa040400e815522661e5400c811726320c3439989c108d60e6c3074155805a02b4b0c807d02a904063d9802d0c9a040418683ad06ce504cad4812f1b0d040608081e1061905560c381551e1906e664480af16f5061e0c38ee9067e3cd20c3c34925f9045e32c866504cd045636c8d82820b029c00b822900e602d4016864d0a0e1f14082833b022e1ecc22387eb061a094408a8367282656a40e1860f0c622764b198523060a061c75e8edf1d823afc4ba8852830f1a8c0c38f1b1ea9061e10b882b100e061c7c982ef206d061e50c83df0e0d0456114802d020a02d40dc830c820b00b40fe80a7002e08a403980b5005a3b340f587b3088e1fac056822b2c32542401a830513b20c3a053c02d298a07f2035cf3f06923fe200bc22900e603940828117030e00740b390db2c3a005c01481c703523c5c053963a802f19340c38229002e00b408b8073016a041405680e502ce436c00e81df2c3a045412881d5015e1ecc00c83a9045645dc1fa82070ed639ac1f68a050fd21fac134806b1b4507560ea802d0f66006411584390eae20f20eac64d0452005c01680ad0b4e141c1fa8bd307ee1ecc00c822b087243e41898feb08fe3cca0c3c117026600b408c87570eea0d8c1ae85fb030e06946d38bd30c8217bc2d741a5800a21ac5b74187830e02bc5f591770bde46aa0c3c86b107a0cd208cc7b30455045e01681fc822b00b4114830d0169041609485a5045201cc071802d0f66183c4ec81fd024e169400d802d021a332c223848903fe0694995830513b902b6237840b000a348a03ecb49015e00141f88438809711b47ac40398f7e1bc2005c2a902ee43d2000c1871f6a3dc40fe8001001607fc0be804b086e02bc52685830072409c715901f0b32165430187e723750006056807d001607fc0fe8437015e000412881048003002c526818d0972141c0f1809f1cd2203c000901b1016120441180d10f763d2c10f8a3d0eca1832056c07d0072409c715902303fe07f40be86030fce46ec2688305203d01f60058039243207f421b80af00fa293202dc04d01ca0b1c05a400b9f6a119c05685330072409c08a8ed71ee2016c757800b1c56046480f85551d9a4b9408b9051018232cc45d8f4b0fce003c95a930f03aa12e428384d50082406a08bd0131ede0b947c7411580b63abc08980ad9cd20c3413e8ffc80b700e481390a91f1e002c7b782e520263b341738ed6801700e481393a11cd2119c0b280ad0016045476b81131d5e00e481393a11cd2002c08a8ed700b63d2caf490230cfe0c3412881ff031a0b2425c84c1233a166208ac6b5163e410403940ad88ce00e481393a11cd21ad480f8119022e3abc76b8e6721460e1c81184c3203e07fc7a2858f2bee022e0578bdc80733ed401c808b02ca095a045c0391f1e115c130811480733ed40b2802d007202b4045830c842b119c140411585d23dba056cf6f1d9a0bcc8094089809e0b0a01ccfb500723b5c233808907620bd47b7808b84d23ff2044c255054d00e676b8235022a00e423395e9093900e611a8039010f094422b40398072406c8118f4b1d5e08d40438e690226016c26081652c55021e11a849d04d6115a01cd023046a3ff401c8e6909b209f410a40399e9608d401c880b10460bd43dd8f6f04d2091a01cceaf02263d2c12c805b007202b411a808b011212e40c6846105ea3dbc13483b1085a021a1e6c4b9079904563918ad1022a39a476b90e30939045676b901f0a8e1c8c39c902308363b5c757901f022a406c29e8f270a1a41a4562441b8d223b5c17a841b1edd127617a8f6e89271a3c17042a785de3e3a0c3c4671f6900fe3f9818703fa200c32687bf038e242c01f91490631061e05781fd086e111448594c5055a035415382c71ee22d0a01fc4450bc2177c1789158805f00bc52681ff0fe2293c01f8a3f0f1617dc46a8b15147a061c51c42e3855e124c171822e8697082c1a54497817602e4105841489271f6415792c308f21fca187c30f1e1d0f3e016805f079d123e3009325036512260d181fe85f31cbc17c447d8e9a1dfa1b7c0c506dd104e008841288e7193420644718306473220fcfb1083e3eda166c529009e0b320fbd3f903ed116e34a822c882722248bd422d8dd208b21fecf71045d0f7e36c8f9487374dac0af435b84ee0e6a1acc76b0ee20512054c0a91f610b4e016841307fa1002109c2131d3d090e016804d1fde45749b8836a841f013434c847281f70d64ab04093812604bc0138243009a083c05c802b074600b2049c243005a009c09c80fb089e14dc77685350d32119c058809306ed090e3f882428207040c7d6424388be009c121802d07e602dc37291328487009c169835308ce00b41ad8055027214c41ac80fb041e0fcc05b839514261b942468243025e0ce40d381c714f6176487790b1075f37f40fc410382063a621adc02702720b4c1ad8359005a03ec23380b1142601a21adc649106d0b4e09c8027005a03ec169969505a20c2c233848b032e00b207dc2af0e9e) (q (ReplayFast.packedGroup 6 0x10da03dc13900f6009c1dd840908a504e663480170f66162436193390f0a42343f7408b8d86005a03dc07b0272022c0578017089a2ee203dc13900f6022c057801729de1c8c6238a4c827301ec00b9555088a29ec3c29338826b009c0579129175a2bd43918c4680f7009c04580af002e0fd499c878b00f62eb2045c027011610da080c44d0871022e0138f05029a005c04587bf038e111407f813901ee040453d85df068e04d431a80a7804e029c5e74135888a29ec3c9878f0bc653140e3911d01821efc00a855d01e2187c37982df0016055c0e290670eae18f48fd41018d86423205bc0270701022e0138bbd000a0fd200ac027088a071c3df860f09f6242c2ef85a50b4628740ee81830aaa0052037c1d90022103a00bc0b7015e005c8948bb0802f009c0ff8027016e04045b680af017e1ecc8c78723088e4864045858f2a8e026400b87310e5e06243ca8901074e2c248618239026a2efc21091372b4e0c0403780f3036a0dd40af4135804e242c7c894c48203459c05bc027179602dc6a680bf020204d400c91091b2a457c68d4135804e04d41aa8b6c8203009c09a8b6d1ade560c90c40b7804e2f2c09a912516d9022e013808b1b2d005e01380af028e02dc00b8bbf038e481c15688cd298a53bc3df84ef09e211bc8458bd708aa040401491872489005e01380af016e05345ef8af50e46551c04c9137004e1c8c3d983bb088e1e5405789010312051c1f7806f09ea0e7c10f802507321424210823908e206ec17d801717b60f1c1e2865317ad0536013965a828f009c23140ff804e07fa04cc027029a02648b381748133053404c912901fd0266013814d015e051c56a817d05ae1e5457a872301325314466915b032228e41868cb30fe606bc2c785e900321d0430e8e110dee410492290668133009c0a681b90842111c3ca817d05ae02bc2288099074245b41868b7f0c0607020a3c027029a063489480ff028e59440dc4147804e051a0a6c027029a2fe40a881b92b0629aa0a8c02716fa0544580815d01fe4424637915f193200643f9415d804e2df40a6912517f10546013814d17f206341aa414792aa0c7c0c8413d81660ffa09dcfb11c9e12f47d740438086011c11a4139804e0f8c5ea4135804e04f2091c235078202d208fc2e102b9043e01396a11a55042eaec88a28203009c208840508b103fe0138b79015e31f2078c027179a001404740e782f605440d840b7804e043a03cc027016e0cac03c82a1017e19343ec82df0a8102fe01387f280f3009c03c80b781da1f643f94091804e07f203cc0270fe602fc16f8091055e02dc112836101d61f643e980810c6203c40e38079034d02fe01387db0fe502de013966881230abc1858091016e192420640b7855e0c2c048847308260b6a048c0ed0fb20e5404895de8163009c104820d002d024e39787310369017e013844880af422c039402d85be0fa2013c02d00ae1194013845f00be0f843df895507ca07e4062809305160a943f740938922015e22f805f00ae0134104802d0f7e039a02bc46508ce00b43f8805700be0f8450991a480f315041d7917e80af119c049802d00ae01a61a991a480471654011405788ce01e40588057005a02dc18582d114260fcc444806880f301e405bc16d005901e602b802d061604e416883950121015e02f802d00ae117c049819707c1015e07f805f005a03b423280790396466c155919b05b6011c00786230f720b7407683d907ba0204196805728f20a8c33187b480f303b402f87b9005a0c2c03c843507ca02fcab080b6817f192c085832c816f00b4058909703d901e602f87b9005a0c2c22f83e50536419c32580b12ac207b2011c0231f9a3ec415f8e9c80bf017c2338465005a079403c9163005a119402f820280f3119c09d805f805a01e42338465012602dc3f8805e816f15c4171834480f31fc4091805f8272017c03c85350a6e00b41f986e5016e117c3f782ed060501e602f802d07e61b9434c822d075602dc049845f08ce04e408181010fde0c0c2ec8649023e149c088841e80bf024c232846700f2017c34c802d045a0e5409c836b06160244245405f8d3200b4116807907e61b9405b820900a202fc02f81f5005a119c0498699045a117c08181011f62014424683f30dca02dc09c87ef0bc6480409a81e9218a1924665816080bf00b405b8699045a0fcc37280790412014405f814700be00b4233845f020644cc1254147805a119c049845f020604047d88139047a48042f187ee817f119c016848d0126117c09c8425025202fc0fa81e902c2051ca5c4101805a0b4c1e781f3080102fe233802d08be040cb1880bf2266092c02f840103e627e203cc02d07e61a6411680b701261194233813905ee0ae429b810106d601e4ad9813519d611da09ac46713f20b4c1e78bef0aee2fa2091c4790126119423387f1027200b43748317030e192429882d9016200b41b481352216048ca0e4187805a0c5c06284670b62037414e809308ca18c422d8369014504060fa8093005a0bdc121859f041d030e00b80f90202119404980c28203040400b413d9b2e00145e540a7815e00146d24017802e0ff405387d50fb203e400b864d1ee2082c1a584151dda378c0fe94c503d607fc1d0807d26c5029e05380b4820b08bc29780b4820304f400b40f98fe2) (ReplayFast.packedGroup 6 0x8c0a5816500d21ecc03c87df0e120244104869902ee01ec001800701060c82003c07b0006082434c8177000e53140ca80ff02fa180c2f484ad028a1d54227835305b1008e0a5802f02ca01a4011869926fe3b9c24690c50102008c0a5816526fe123403486991dce431437387d5062216541248091038e463c0f8810281030b6c1db402382960594076802301820502011c14b02ca00bc1db80ed004618b406282c50491008e0a5802f02ca0edc2cc802309560204076806920f20b920a5c803005e05940a5852f041e000c708858d002d052e8b1816500d20ad40a487d30851052603482e6828f18940ba85388283059411a806901da0efc3ef82af05be45ec122866b01fe0e449ba82d90122071c803413b84f60372044c1a7218a0222077c1e701dd048e709839c8243149c86940ef83d207ac0af40db8bc2314a034c0690c9a034e01780cb8416161c0578205011d01a606980cb0fba01a40b2823480d30594325864d12ba034c3ee80690fb603ba034c0d30fba1f6c325864d12ba1f1400380db057e3f6c7e380cb1df207441a68749059201a47ce40db8c9a034c3ee80cb024202bc06d80f1055a4692090c00701a6032c3ee87db057e3f6c32580fb1f3a0d0412e82c881df032c13e968d057207b2069c64d1006059401787dd01fe188c30f8023023603cc04894390fd64472064ce9f1fa6143c7e240b98c06005a044c14502e20642042c07b0fd21342026c04d017d020e178824a80e3071c048404d846a013402780c8809b052c02688030469013611a8427009a147c9fc8090809b02d432682a680673a9c0a381131cb9001e0b280070066013402785350d2e43641ab80ef017202f4b44835102f2461a033c4e9002d017610180af17cd016e96180c2809b001c017804d21fa0b4c019868d1c160b6c1bb404d80660ecc003403380b6001c019804d0585016e003803300ba016c033852d065e024405c903f0fca0402033c803000d01760198495000d00ce05a8007054a3edc00080330e6a0502019c007074600cc220842700b600bc357805d04a23e7c04280712762005c1c584d080bb00cc04c826f1f3d00ce003805b016a0b347d78f2101761104017800122323d64044801701060b8c26084bf100645741bf80990a5a3bd4141805d00ce048c01995630cd61d1c3a7882107823e6441a83bb0639019e67d80fe80673d6405a868f00ce3edc35380010db23bd47d784691e421a1410081230efe558c019898f073e2084057865703f61e343d1405d9dea3c8415d85c3283a0d3c06980339dea01747908033016a0004ab18821104e433440e814f2c7e0524a0e8f9902421a3c3a780671f6e1a9c11f82f306e621749b041238d1e3c8419d8343255e3e62044c4b9223200047908685088200cc003805b016a0b347d780bb084e0b04401839706fe0a4c04c8507264e1b2c364847b012202fc0b9910527f220a4091821b06764c6202dc02f000e43f404488030586016c93483188113005c01790fd000e022409d426582f231920b9c17318ca02fa12ec35f2349040e013810281b31f7406e4007805e471400380d91c1620cc05f87d505b6109206cc02f106603b4060800700f202fc32682650fbd001e0178833000e03b416382b1005e53bc01f8e9701b209748968bb2800f00bc41980071c165a24017869910663b9c3ee90c505b707a4048429382ca065a025c04b02ca09b2025c2ed032e0a14149800105b61fac02542ed832e0bb4184800105b61fac163804a85db458c7b142e78f661f7a16dc2db1f6d0b8e72782e31f650b961ed832285c713047d742dd8fb202fa16dc7351f650b4e2738e63002d0a9e16f853881bb08bc06e839c850f025c00b424da9ce005a07bc20b053a077407b42398956005a068c2b1081e0934b09402f81220b4c057807b054e0a1c017824b088a53140be80d1147e44a416940d1851e03cc884879529de102c3918cb321f6034417e823907320e9ca0a8098854f59441694217a98a422c87a420b854e085c2c7820a83ff2b8405781fe81ef0a7483580f680fb0eec1e54027804e01f201fc027007d02b601380ac85b3009c69541f7804e07da16bc02706350b2e01382ca84bb009c12e42d3804e10da168c02708710b26013846e8573009c2174061804e01820cac02703290ab601390e48557009c1fa42a7804e108a12dc02704b50a8601383c8853b009c1f5429b804e106207bc02701ed0a3601391e6811f009c047428b804e45da143c02718850a060138b4884fb009c6b4426b804e2872133c02715e9092e013890a8287009c0a14247804e2d42121c0271d5908f60138c9a845b009c47d4225804e353a10bc0271b3d082e0138ab6840f009c5e74203804e36920ffc027169507f60138b4e83f7009c59841f9804e2ef20fac0271a7d07ce0138d7083cb009c59d41e3804e2f4a0f0c027175d07560138bcc8397009c56f41c5804e23f20e0c02711f106fe01383b88377009c69141b9804e2daa0cbce45050e02620c8c3270875001e003822e830f009c0fd41758b3e000c858416d804e06fa0b0c4e7002d05760138bc3015e35ca0a8c795031246ea0a6c09f002d024e3d99269012608aa0a3c1ef1da104e610f828c80f7009c03d87f28203009c88e81fe80f701ec09c80270202005a09cc02700f62bd43918017188e)))) (q (q (ReplayFast.packedGroup 6 0x45c4e8413f8c3a051a09dc3dd06dd04c6001843e824b000c1834123822e175a08dc00304b50466001822a822f000c11440a589720292081c4b90b2d03de25c860481eb12e424d401789d6005a078c4e3002d03ae272801681d3164400b40e189ae005a06ec4d9002d0366240801681af121400b40d589a6005a069c4cd002d027604e801681931b2400b40c5890e005a05ec4dd002d02ee2708016816f135400b40b589be005a04ac095002d026e04d8016815f17fc00b40ad895e005a053c4ad002d028e00e8144813f08940578bb2812707cc0578bc0810707940578adc8103105c0fa407b8cd60722034c19b037d00a6014809080c3054403d4029800a01a40c48029015e01740b680bf0f2a01eca278185007e457c056403f8f2a111c13587310e5e01ec00184f5036a055c8cd810101fe252491f81dc805300bc03480af01fe02444ce80f100f6111c01483a118ba03d41ae809680530244014854500d2111c66580ff015a028c8c78407066e01842a6402980d2151404880ff0f2a02bc017899d01e200fc8848217017e045c014406b8f8a000c383406980d6024403d800500d202bc04081fd109606140549142810301ac048807b000a02bc0b6817d0c06020415581c7007e11143df960f010608f416b84570d8a3d7c6f680bf25ae1b84369955a810702fc4aa844502fa01ec01480152c76569430c4081812201ec035802f01020014034842b016a026404f80690122001403d806b005e020421580b50132020c06a80af02da0eec0be8093017e1ecc1158757014e02b4b0c83131d9e07bc7f440a7815e210cad2818502664612049c3bb005e02bc04982a0810702bc048816d00f601ac1dd80830c06159c14e829b09561cbc05390eb09ca027c10a90b921920f2a053c29b0e5e180c0be8485090603dc0bb967681270fdc0dd8093043e0174061828f05fd020e048807b00d600bc08d8081815e03cc07e906b014d01ae057809100d61cb4053872302da020407f807b017e05f4a27878f0b3e17fc255804300061ecc88d815702ee0be4379963503d2461a040c0af012203c401780d7041601ac391807b0e5a029c2558e49000a06148af81bb01fe05f404180810249020e30187450d7a1b1404c904b075a26fc86980e91d550206048800500d202bc39a8081231a07f2040c7350dee02bc0488005030a03c401780d704161c8c03d872d014e12ac724864502fa180c0418081013e00b498584570191020e0be807b09565ac42b290690c4a18b4042911c81031cd437b87b309561c8c2748e3b08ea536c3ab87df0c3a187c2f485650fd238049a0829705e63a2a035c0d324461d0c36280990d7a0244034806b01fe1b1404c86bd015e0244078807b02fa180c04f95a5005e495c099966480d702fc3d9800300f60014057816d015a457c0c2859f0bfe446c32587df0eae1dac8e780b702fa027caa680e124ae00342dc837d00e606c413482eb010601ac040819d0199015e8918056816b08ecb0595450e4649a402e40a98eae025e05f808b80060462044c25504da030a03cc6bd12dd01a604880af05a1016e0548000809b1af4ae940459ed23e24174900a80471cdc7d4400d81fe257485985ff00aa1a7c9bc802d1c8e0114006802304e20b62011c02d00aa05d44ae90b30d3e4de4006804d2ad217fc1048069036237f40bd802b0046016c0764069805a082402a869f02ea257485993791c8e01140069569009a219c131806900f1020607781e9283501e6076819f0ed617fca748e4700061ecc1758081283600ac041806b033a0ccc8fc807881071bbc3f3819306b102063d980810fce15649cd94f3034d02063d9876b000601ac1ac819d0de6461c0f480798596017c7df4069a67e01a2035c4ad0f261aea034c19f1c8e011413195690412506c730802b28fe02f43e9918680b71f4c247404d8fb255a2021c7930bd100360cc895d20f6015434f9379216617fc0ba82090006010c00687df053205dc26d404392ba41ec02a869f26f242cc0ba800300860a4417340439c8e011417380030532100c1048019033217fc0bb94f3265500b602480ff005a1a7c4ae90b326f2391c04f8044805b03fc024804324061f64001802c808f01ac783404381fe010c16a81a117e1010e07f80490006010c016c02d06f9010e07f921d0c9648b2016c09f08ad008e3e982ea800f0d140988be48007001c0b28003004608d4021802d0466011c04f80fe808f05940018023046a001c13d808b027d00b60018165004608d434e80030291008e01180bb074a001a011c00302ca0ad400380690f6640fc1d240038046000c167402382ca008c1178699000e0d6c7ba8e9505663e7a001c079000e016c21e8699008e08cc3dc8165004603ac034804d0006027c04b84cf03ee069c0158325005901360268165004601a40458123042501e6003805b087a1a640238233009a059401180eb00d24dfc1a8848d0426022404b808a80b7059401180d8809b0594011800700d204ea011d2c3000e05940348803018614bc29a8525041e09ec00180170c52189c7078e1109760fea003c023000e013402d8802809b01343dc800702ca01a421380b500f21bcc038863080f3001c0b280b5084e013403487b9054501360038165009a008c00385b10186200a011c00702ca01a406e8234800f) (ReplayFast.packedGroup 6 0xd24789400b822e0024012812302ba13f432691c30e6604c434d80c309fe002c0484023805200bc16480090c9a045c00e80350046009413a827f0262048c89080c30d22189427e84ff02ba0aa402380c901b2035c17081cd0ae21d34abb803c808f16341e68046804700d4004811700a209e402586a90045012e01482c9006a014413c805f1f2e000c1118009022e04fc1fc864d003a052c0bc804b2632059c09491490e66008a02fc03500060144111802f0012007402f858d0192052c025909680bf00d4028827900123e8a028c117046a000c071864d022e013415e404b8c9a045c1ac8111246100d6004864d022e000c22b868906da00d407193c1057a1a3c15b86d3281608dc0b286ad0d5601a401140358012045c09890cb04690096001808880473e9c0118fa28037053408e4009811600247888098801300a402582c901161d5c004801b0c9a045c00187d300be095401a805101d201c403d85c500520b2435e87351e8600948e686ef0fd608dc14482eb013a053471782a880f73d04000833d1fc501c609a80358052022c3e9804b0592002400d864d006a0bac01482c90036012c2b880350006022c004864d01fe0e9c048895502aa07ac066405f8116012c00d864d022e000c11a83f90a3e017c038807b074e03fa03dc04b022e000c14a808b0036193492e8cfb263202444aa83ca80e3193400d808b0096045c11a800307f2147c02f87d32c3a18c40d195fe80bf00a43e982c90ae2587431881db2bfe024400c895503d60a047028ff680a3193408b8103079a4a6a025c08b0096282c08b800900060a14326805f0a8213f427d8cc1044205d434e82570036007408180b5029a0354143817700f617a4015812702c9012e08b800900060a14326805f0a8213f427d862d198208840ba808b0d3a007407f80510172012c051874d02ae0434048816f039d01460048003050a014402fc00300120a140ba808b0d3a064c05b80d901a603fc048817d08fa17a2019c0b90c0203d2004c08b0066002404c87572a15002606180330d3a01c4001822101ea014400480fe80a3193408b80828013030c34e8071248a1dfc3a6823700a2002400180c3044200743268179036600cc00d811726ee040c4ec85e929fe12cc3f784330876077c1d381c300bd01ee01482c902c63e5a028c1170c9a030c019807100f61a74001822101ea0074922817900a209b4041c54109f6040a028c02900e200cc07b85d50036045c07689d90592076c36181af00a101ee34e924526ed01c6038860101fd01c6019864d0ace1e92028cf091fc20cfc7fd4033806603fc05780d919b21f4c061864d02ca52742cf8117000600740a6815300960d6403d84fd0fce15040ab81de8097029c0648066806700cc021c0b901fd00ce00d803300e23c5a019c02901d200bc0618117000a010c099805101161d5c34e949d0f661dfc92282370e9a55dc2f490210592059c09489d901da09c420387ef012200cc1f681a503c5010e04580c3022e000c02180e50442115c0764043803a4c64061869d005e05dc3bf87d3000a03a4a2b804304e209cc20380290fde107416484530052078c5b78207072649640a181b902fa06c2021c029005e03a4061801b022e000c00e80ed0a520b247cb826307ae09dc025806707da02b40f1820703be49648fc81b880370654074808b0e9e193408b8003003617542ec80af016e1dfc84b80f9053e010c2a0862d019a00940bf40438116065400d80af212e03e42ea87d30276276200dc08b0fa606540748003008603e400d851f0106461c4ec95d91be21e543a783d50efe00943f7401b825e000c045874f008603e414f81950c9a045c11a854109fa006c096838502e64e341c78457013a0a2406484928037045c326812f0a82189402180f90116065407480030036178c063862d0c4a0f547a78a7a80371d3c14f85e90f2a0ccc9c6801b0fce04344fa809082e7007409681ab271904be04581950e9e03640b94043832a022c3268117025e010c2a080d9212d010e097817501161a740ca874f0c9a007428d84fd09fe05140539097008642d42de81ab2c7505d632681170c4a05d42a0412f81161f4c0ca80030a3e020c8c3909681070394071801d0c5204bc9c681df0f2a020a0cac08b03271d5ca96417f87aa09aa0b9c69b0efd05b61d0814d043e0c5407382350482077a09cc3ad0271026e04d816c8273053409c416d812a00aa0aec61f249d055e0bf816c826b068c07f412b9f1a0f0c7f2411d814e005a087c02903c503ee01481d4815700a416440a9822e02fa049d4ef000900b6078802d002d020e0d5816c800b0014040c18d01fd01be27d8156800b0aac0418005005e00a40fc9129010206043ca80bf00321ecc22e8091088e463c391858f2a8e1d0409a80990dee02e41d394e9218617ec099812b01f602ac0c9806f233601cc087911c800b047404980a9012200140fc802f29aa04d40a68098823b02440b98447005e01dc2c2811d01e603f406d815d035a01820c9c0a910d506469b78757030b2fc405f4173810244a40b9417b8c020564a744173805207e20b8c69b01e905b605685e882cb02bc06c85bc81d7005ca0b80ea82af08e42af400b841a002a0a8c003017d053e34b84308297045c1324027804e091a0a4c6370895051e33781a88283)) (q (ReplayFast.packedGroup 6 0x2415e87df0066007a009c1170c9a02c40048003000205a4009808b036a13f401d80330a71004e08b800102d200bc3988ee50d661ac40018001022e00a401780e300120ed4058804b01223844008c0ff0172074a000c0bf002603a400480110a5e009c160815100020264072808b0d121db4010802b0306024403480a4802700440a880010132009c29782c101fe147c29680e501c6040c05c80130056022c572910f2942008436993ab00721ecc3f781b325ae090c03a401381720244b21809501aa026c009815f01de16943f6402788ae000605f801102a2002429780e3043e14b401282bd00421db4082833b01621f1412880830a0e009c08186c3030601040008f2d1e523c8479586d926ee1a0c035866310ca016c09e40018d160864413882b0166201c02c80011fa60ffc9bb866300f9016638386d70db2016c1ff8fb680833f1c7928fc92aba1a1408a40278012054410f8011004a14bc071852d057a1f4c010876d020a0cec058825101ca020c28380870176032405e807701fe063418a81b302da093c01380590122021475480411ca502166f280851e45021e00881510012009409c80fe810705440034005a60a001203dc3bb023501de0ce800480e7075c00240278776009a038d295000901be884800480db456c00240658f72001202fc1c70009016e1dd82a880a70f9c002405186520012015c0090d8a00bc19d8151002203fc29782c101ca038c00385072b163f147e980b900ce1a0c056821d00563ca407383d3012100460a88011000e08c48a58051002202fc010c77300110046008802101fe02440a88007020602fc05c817d0162045c004864d024a0f442a0911d0c4a13f43f485e9014e06d2010c011012200843f587e503d6542405f402181fe02440a88007223a02a41e840118122090c0f480110aaa00843d980be80431fbc05f85df0c1d004612180ff012205f40a88007020600443df81d7298a0434029825326c9004607f810301724b94121809102fa054400380210f2a034402980a90021014e05c92e5021a014c05681b6804303fc081809103d2090c0be8151000e0084054914b0fde0d9405f85df028d008601380050172054400387e30fce101c9cd805300420ce400884251c4e037c1e18e1c802300840088151000e03b40398df708ae09c4139821f2cad014e05c810d00be02b40ab80670c3a18948988540805300a429e40398d561b3a014c00d0469004e032817d0141002e3968044800f01c4006802f00ee004c04c80ff00b600a407080d301ba02dc048817d08ea44a4003934103de07a4039820d0182002c099805303465014144806d03b205642d293db0669002e0be94e903620eb401c84530156009c4aa80bf2bb200242f4859500161e14325912f0669001e894809102fa001ca748453083a4564013400788ea04cc02981a3280a41bc0378007066901be0be818b088e057a02dc09102fa038406980dd016e0a34037828b29d20e9c0298289048201ec83d808301e6057c1c6822700b5020e2b3808302d601ca041c17d27b6111c2d281d880f703a404191cd04cd01be894802880b7063c055402981a6037405b8029006e043c048805b026a0eb4055878b225e06448fd405b82fa11d40d8813300a650148fd80078b3e16e40ad8007015500a6087802901c2034c06e80b708ea53a41d381810266014c1448091280a09048fd817b01de167c06280d900de17a42ca879100b63922003c33b000e2162009c2dd00e202dc06e80770132004c04880d3001a167c07f817d108617a40558795031e1d4481e8184802701dc04c809100e2149c34b80d301ba02dc0068121287a004c07f817d29d226fc0a780ab00f63b8ca08810a80f733d43ec888880df16d42db806e80ef01c407080dd001a094403b807a8107149c294807280ef021c006807101ba03841bc825101a602dc03b8e131bca09646dc407b88ae391203bc389291d01c68fe856708ea025c361875723c101be42c8371015501a68fe8103020e514a031c69b02e212643ba800880bf018c086405581920472006c055017e002400640558066015202dc6eb0d62051202ac00d017d00ce07f803300ee087c10880990d8a097a019c69f00aa00cc10f809706c2527416c4051823202fa025c58f0af60172023c443000900a6014822c808b00a4103403d80522faa01bc02903c100d601481ca804700a40e2401d8052070200ac0290371002e2a8930f0c62177c13540098012045c001801d005e008c00581691dca022c01b8035018608d4046908b01c601bc00a94ab021240640cb4037822e0024011800b02d21acc0178ee50c9a491406c81650b6603c201ac1170012008c005816900b600bc326800301161a7401a858f0fd63eec01e874f080e3e6c8e183bd006e001201ec01d022e0024011800b011600bc772864d028a00f43bf4035801200bc011800b1dca193408b801d006a0d6401ec0d9246100d601481170012008c005816900b60b2432680032632425c39991c30fd60a140f183e107da0012005c023005e002432681170006007422b80250262048c8e1912109fa057434d800b04e2095c1308035248a425c399811f15a200140958f8b0e6e011201ac13120120362005c029022e0024012812302ba04c4011802f0592002c92280d902821b0c2c68f51203a) (q (ReplayFast.packedGroup 5 0xc05f87b3021e0244aaa918e800b02fc021810f0f66000c3ca8091088e463c0c48723000a011403082390022036a002c0050b064c248ee80f3093e036c2f44003817e00240878037000617d43c58eef0132003c00587570f36588435e8006801700140078037021e002400585f51dde02643d98003001a1f7c32591fb12d202ac03f837b0266443405c814d00520092007c005006e043c00585830c6e1ecc00680450ca2008c00e8035231a473c95e859d0d7e1b043ab80310fbe192c8fd859b0eb616a409b85d3029241cc25286fb1002033c017400b800a1bdc006810f0b06002c3a0400d800a043c2c1800f0e46488c01b810f0bea02fc00b8015002600348cd8100802f1d5c8d540158fd6003a009c009021e003c008c7230aaa03fc8b680b9000a160c05f929d004d003e004810f006e003c015855d0f164ffc05f96210dee1d5c0ae400f806e043c00480bf0bea3bbc04c800301fe01e40034009800a127c0878009008a002c253400d801a00dc00780450013002411c400fa72e0052006c10f006e43dc05f80990006002403c8187000f02e40a680068013113401b4007802e001c0334005801e0042000c0010b1e001404c86c50011001600280ff01721b0c000858f00110016000858f002603fc048817d02a2114c20e80050d7a1b0c00d814d002e05842f18239015a00341358057037a2144027815e800b17d43a187a30e460012009c02b005208e40a8800701fe02e40a680670002163c35e80098e861c8c2299629083a00163c2826a80030004894828a8003000400280be800302440c48013051a00242108267000203fc8078fbb017e01ec1f6845701560e9c01f821f1612142402e80571cce03f476d4001805200ac00080db01fe02e40304013812244a4223828a800b44a4145804700ca44a4145828d001e000c00480730122017c038806d00a6001405580ff00a2006401e957f012602e404d8001282a02641d380551c460184845400fa252003c01080bf0102004c00c801f2ca201bc04980ab0e460e4c3b294d522da04cc126809880030004987402b800247f2014c0010b29009e000802c804b000407540218002027a00fc00116a9004e00081fe8023000407d400f8002023a004c0cb000302fc000802f001202c432681170026009429f813109fa057423a81b50eae003c35e8457019216348f0400f822e00043268013004a14fc0ae84ff238604c401780110b1a018c361800f00923ae47388113021a3b72008c1170002193400980250a7e0574058800909fa06d4053813101ae13fc312879300220242009c01f009a004a00fc0030002045c01480e30c9a) (ReplayFast.packedGroup 0 0x178001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36296 : (runProg 6 (evenMask 217) (s36296,get4 s36296 0) p36296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h28 h56 h60 h64 h72 h78 h80 h87 h94 h112 h120 h124 h127 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s36296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R Z7739 u28 28) u94 94),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4581,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1530,(R Z5203 u112 112),Z1530,Z1530⟩,⟨(R u107 Z2272 107),Z6434,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z158,(R Z3987 u72 72),Z158,Z158⟩,⟨Z1034,(R Z4807 u72 72),Z1034,Z1034⟩,⟨Z1768,Z5355,Z1768,Z1768⟩,⟨(R u49 Z2527 49),(R Z6934 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4154 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R (R u23 Z1173 23) u24 24) u151 151),Z4942,(R (R (R u23 Z1173 23) u24 24) u151 151),(R (R (R u23 Z1173 23) u24 24) u151 151)⟩,⟨(R u109 Z1930 109),Z5589,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2749 56),Z7242,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4426,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1387,(R Z5080 u78 78),Z1387,Z1387⟩,⟨Z2062,Z5723,Z2062,Z2062⟩,⟨Z2997,(R Z7576 u24 24),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7784 u94 94),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4733 u72 72) u78 78),Z921,Z921⟩,⟨(R u23 Z1574 23),Z5241,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2316 109),(R Z6542 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4025 u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1089 u87 87),(R Z4843 u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1789 43),Z5391,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6978 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1283,Z4979,Z1283,Z1283⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R (R Z7425 u24 24) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z602 80),Z4462,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1442,(R Z5117 u78 78),Z1442,Z1442⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5766,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R Z3076 u28 28) 60) u188 188),(R (R Z7644 u24 24) u28 28),(R (R u60 (R Z3076 u28 28) 60) u188 188),(R (R u60 (R Z3076 u28 28) 60) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R (R Z4757 u72 72) u78 78),Z970,Z970⟩,⟨Z1610,Z5266,Z1610,Z1610⟩,⟨(R u45 Z2336 45),(R Z6781 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1119 u24 24) u150 150),(R Z4868 u72 72),(R (R Z1119 u24 24) u150 150),(R (R Z1119 u24 24) u150 150)⟩,⟨Z1853,Z5444,Z1853,Z1853⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7101,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z474,Z4275,Z474,Z474⟩,⟨Z1314,Z5005,Z1314,Z1314⟩,⟨Z1994,Z5654,Z1994,Z1994⟩,⟨(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R Z7449 u28 28),(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2864 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4496 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1470,(R Z5140 u78 78),Z1470,Z1470⟩,⟨Z2205,Z6034,Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7664 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R Z4782 u72 72),Z1016,Z1016⟩,⟨(R u80 Z1668 80),Z5318,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2510 113),(R Z6843 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z272,(R Z4128 u78 78),Z272,Z272⟩,⟨(R Z1146 u94 94),(R Z4913 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1882,Z5467,Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z7160,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4340,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1348,(R Z5057 u78 78),Z1348,Z1348⟩,⟨(R Z2046 u111 111),(R Z5682 u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 Z2959 60),(R Z7513 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z747 u16 16) u143 143),Z4545,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨(R Z1513 u94 94),(R Z5166 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2234 107),Z6226,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u127 Z3238 127) 128),(R Z7692 u28 28),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4604 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1534,Z5211,Z1534,Z1534⟩,⟨(R u45 Z2300 45),(R (R Z6454 u24 24) u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z162,(R Z4000 u72 72),Z162,Z162⟩,⟨Z1039,(R Z4827 u72 72),Z1039,Z1039⟩,⟨Z1772,Z5363,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6947 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4165 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z4946,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨Z1949,(R Z5593 u112 112),Z1949,Z1949⟩,⟨Z2768,(R Z7252 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z557 107),Z4431,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1394,(R Z5089 u78 78),Z1394,Z1394⟩,⟨(R u56 Z2066 56),(R Z5733 u112 112),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7591 u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7792 u94 94),(R u65 Z32 65)⟩,⟨Z925,(R Z4738 u72 72),Z925,Z925⟩,⟨(R u23 Z1580 23),Z5248,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2324 109),(R Z6574 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4032 u72 72) u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1094 u87 87),(R Z4850 u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1807,(R Z5403 u112 112),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z6995 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4224,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,Z4985,Z1292,Z1292⟩,⟨Z1982,Z5618,Z1982,Z1982⟩,⟨(R u56 Z2793 56),(R Z7429 u24 24),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z607,Z4470,Z607,Z607⟩,⟨Z1450,(R (R Z5122 u78 78) u112 112),Z1450,Z1450⟩,⟨Z2175,Z5777,Z2175,Z2175⟩,⟨(R u45 Z3111 45),(R (R Z7649 u24 24) u28 28),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u87 87),(R (R Z4761 u72 72) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1619 u87 87),Z5283,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6806 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z244,Z4091,Z244,Z244⟩,⟨Z1125,(R Z4881 u72 72),Z1125,Z1125⟩,⟨(R Z1862 u164 164),(R Z5449 u112 112),(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨Z2664,(R Z7112 u24 24),Z2664,Z2664⟩⟩,⟨⟨Z480,Z4288,Z480,Z480⟩,⟨Z1324,Z5012,Z1324,Z1324⟩,⟨(R Z2017 u167 167),(R Z5658 u112 112),(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨(R u49 Z2902 49),(R Z7455 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z663 109),Z4513,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5146 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2216 43),(R Z6066 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3179 u64 64) u190 190),(R Z7670 u24 24),(R (R Z3179 u64 64) u190 190),(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1020,(R Z4788 u72 72),Z1020,Z1020⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5325,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6852 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4132 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u23 Z1161 23),(R Z4919 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1887,(R Z5476 u112 112),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z7194,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4348,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1355 u94 94),(R Z5062 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2050,(R Z5693 u112 112),Z2050,Z2050⟩,⟨Z2971,(R Z7525 u28 28),Z2971,Z2971⟩⟩,⟨⟨(R u80 Z752 80),Z4553,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1517 u94 94),(R Z5176 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6314 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7697 u94 94),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z7771 u94 94),(R u65 Z20 65)⟩,⟨Z883,(R Z4632 u112 112),Z883,Z883⟩,⟨Z1538,Z5216,Z1538,Z1538⟩,⟨(R u45 Z2307 45),(R Z6470 u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z167,(R Z4004 u72 72),Z167,Z167⟩,⟨(R u23 Z1044 23),(R Z4832 u72 72),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1776,(R Z5368 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2551 113),Z6967,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4172 u78 78) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨(R Z1964 u166 166),Z5600,(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨Z2778,(R Z7263 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4440,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1407,(R Z5093 u78 78),Z1407,Z1407⟩,⟨Z2076,Z5753,Z2076,Z2076⟩,⟨(R u107 Z3041 107),Z7608,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7821,(R u1 Z37 1)⟩,⟨Z931,(R Z4745 u72 72),Z931,Z931⟩,⟨(R u23 Z1589 23),Z5252,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6646,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u1 Z201 1),Z4056,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1102,(R (R Z4854 u72 72) u112 112),Z1102,Z1102⟩,⟨(R u107 Z1827 107),Z5432,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z7011,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z4245,Z455,Z455⟩,⟨Z1301,Z4992,Z1301,Z1301⟩,⟨Z1986,Z5626,Z1986,Z1986⟩,⟨(R u127 Z2830 127),(R Z7434 u28 28),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z615,Z4475,Z615,Z615⟩,⟨(R Z1461 u124 124),(R Z5129 u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2196,Z5826,Z2196,Z2196⟩,⟨(R u45 Z3125 45),(R (R Z7654 u24 24) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z4768 u72 72),Z989,Z989⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u64 64) u160 160),Z5296,(R (R (R (R Z1649 u16 16) u24 24) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u24 24) u64 64) u160 160)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6821 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z255,(R Z4102 u112 112),Z255,Z255⟩,⟨Z1133,(R Z4892 u72 72),Z1133,Z1133⟩,⟨Z1869,Z5456,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (R Z7128 u28 28) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z488,Z4305,Z488,Z488⟩,⟨(R (R Z1330 u28 28) u154 154),Z5019,(R (R Z1330 u28 28) u154 154),(R (R Z1330 u28 28) u154 154)⟩,⟨Z2026,Z5665,Z2026,Z2026⟩,⟨(R u113 Z2934 113),Z7474,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z688,Z4520,Z688,Z688⟩,⟨(R Z1490 u157 157),(R Z5151 u78 78),(R Z1490 u157 157),(R Z1490 u157 157)⟩,⟨(R u43 Z2224 43),Z6118,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3184 u64 64) u190 190),(R Z7676 u24 24),(R (R Z3184 u64 64) u190 190),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,(R (R Z4794 u72 72) u112 112),Z1026,Z1026⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5343,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4144 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u23 Z1165 23),Z4926,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 Z1892 45),Z5486,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7215 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4362,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1359 u94 94),(R (R Z5068 u78 78) u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2054,Z5709,Z2054,Z2054⟩,⟨Z2989,Z7554,Z2989,Z2989⟩⟩,⟨⟨Z764,Z4560,Z764,Z764⟩,⟨Z1522,Z5193,Z1522,Z1522⟩,⟨(R u43 Z2246 43),(R Z6402 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7702 u94 94),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7777 u94 94),(R u65 Z24 65)⟩,⟨Z906,Z4668,Z906,Z906⟩,⟨Z1544,Z5236,Z1544,Z1544⟩,⟨(R u45 Z2311 45),(R Z6486 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z181,(R Z4012 u72 72),Z181,Z181⟩,⟨Z1076,(R Z4839 u72 72),Z1076,Z1076⟩,⟨Z1780,Z5376,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6974 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z4192,Z366,Z366⟩,⟨Z1276,Z4958,Z1276,Z1276⟩,⟨(R Z1969 u166 166),Z5606,(R Z1969 u166 166),(R Z1969 u166 166)⟩,⟨(R Z2782 u120 120),(R Z7414 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z592 80),Z4447,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1411,(R (R Z5097 u78 78) u112 112),Z1411,Z1411⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),Z5759,(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,⟨(R u60 Z3054 60),(R (R Z7634 u24 24) u94 94),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z4752 u72 72) u78 78),Z936,Z936⟩,⟨(R u127 Z1602 127),Z5259,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2332 45),(R Z6736 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z225 65),Z4063,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R Z4861 u72 72),Z1112,Z1112⟩,⟨Z1837,Z5437,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7022,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z4254,Z466,Z466⟩,⟨Z1306,Z5000,Z1306,Z1306⟩,⟨Z1990,(R Z5638 u112 112),Z1990,Z1990⟩,⟨(R u56 Z2846 56),Z7442,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z627 45),Z4489,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1465 u124 124),(R (R Z5133 u78 78) u112 112),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2201,(R Z5982 u24 24),Z2201,Z2201⟩,⟨(R u109 Z3141 109),(R (R Z7658 u24 24) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z1005,(R Z4773 u72 72),Z1005,Z1005⟩,⟨(R u128 Z1658 128),Z5314,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2506 113),(R Z6825 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,(R Z4122 u78 78),Z263,Z263⟩,⟨(R Z1142 u94 94),(R Z4908 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1876,Z5462,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7143 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z4329,Z500,Z500⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨Z2038,(R Z5675 u112 112),Z2038,Z2038⟩,⟨(R u60 Z2947 60),(R (R Z7503 u24 24) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z4530,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨Z1506,(R Z5158 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2229 107),(R Z6186 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3195 128),(R Z7682 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z146,(R Z3974 u72 72),Z146,Z146⟩,⟨Z1030,(R Z4802 u72 72),Z1030,Z1030⟩,⟨Z1749,Z5350,Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R Z6889 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4149 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R (R u23 Z1169 23) u24 24) u151 151),Z4937,(R (R (R u23 Z1169 23) u24 24) u151 151),(R (R (R u23 Z1169 23) u24 24) u151 151)⟩,⟨Z1913,Z5497,Z1913,Z1913⟩,⟨(R u56 Z2736 56),(R Z7234 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u43 Z532 43),Z4422,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1382 u28 28) u155 155),(R Z5076 u78 78),(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨Z2058,Z5715,Z2058,Z2058⟩,⟨(R Z2993 u124 124),(R Z7570 u24 24),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),Z4567,(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112)⟩,⟨Z1526,Z5198,Z1526,Z1526⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6418,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3319,(R (R Z7735 u28 28) u94 94),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z7744 u28 28),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4592,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1531,Z5206,Z1531,Z1531⟩,⟨(R u107 Z2277 107),Z6438,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z159,(R Z3988 u72 72),Z159,Z159⟩,⟨Z1036,(R (R Z4808 u72 72) u112 112),Z1036,Z1036⟩,⟨Z1769,Z5357,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R Z6937 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4156 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1238,Z4943,Z1238,Z1238⟩,⟨(R u109 Z1931 109),Z5590,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2750 56),Z7246,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4427,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R Z5082 u78 78),Z1388,Z1388⟩,⟨(R u56 Z2063 56),Z5726,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2998 u124 124),Z7584,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7787 u94 94),(R u65 Z29 65)⟩,⟨Z922,(R Z4734 u72 72),Z922,Z922⟩,⟨Z1575,(R Z5242 u112 112),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R Z6546 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4026 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1090 u87 87),(R (R Z4844 u72 72) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1792 43),(R Z5392 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2578 49),(R Z6979 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4214,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1284,Z4980,Z1284,Z1284⟩,⟨Z1976,(R Z5612 u112 112),Z1976,Z1976⟩,⟨Z2787,(R Z7426 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z603 80),Z4463,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1444,(R Z5118 u78 78),Z1444,Z1444⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5768,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R (R Z7646 u24 24) u28 28),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R Z4758 u72 72) u78 78),Z971,Z971⟩,⟨(R u127 Z1611 127),Z5268,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2337 45),Z6787,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z4082,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1121 u24 24) u150 150),(R Z4874 u72 72),(R (R Z1121 u24 24) u150 150),(R (R Z1121 u24 24) u150 150)⟩,⟨Z1856,Z5445,Z1856,Z1856⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7108 u24 24) u28 28),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z475,Z4276,Z475,Z475⟩,⟨Z1315,Z5006,Z1315,Z1315⟩,⟨Z1995,Z5655,Z1995,Z1995⟩,⟨(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),(R Z7450 u28 28),(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2865 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u109 Z657 109),Z4505,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,(R Z5141 u78 78),Z1471,Z1471⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨(R u109 Z3151 109),(R Z7665 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1017,(R Z4784 u72 72),Z1017,Z1017⟩,⟨(R u128 Z1669 128),Z5319,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2511 113),(R Z6849 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,(R Z4129 u78 78),Z283,Z283⟩,⟨(R Z1147 u94 94),(R Z4914 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,(R Z5468 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z7191,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4344,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1349,(R Z5058 u78 78),Z1349,Z1349⟩,⟨(R Z2047 u111 111),Z5685,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 Z2960 60),Z7514,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z4546,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨(R Z1514 u94 94),(R (R Z5167 u78 78) u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7693 u28 28),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R Z7756 u28 28),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1535,Z5212,Z1535,Z1535⟩,⟨(R u45 Z2301 45),(R (R Z6458 u24 24) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z164,(R Z4001 u72 72),Z164,Z164⟩,⟨Z1040,(R Z4828 u72 72),Z1040,Z1040⟩,⟨Z1773,Z5364,Z1773,Z1773⟩,⟨(R u49 Z2532 49),Z6954,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4166 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z4947 u112 112),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨Z1950,Z5596,Z1950,Z1950⟩,⟨Z2769,(R Z7255 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z558 107),Z4432,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1395,(R Z5090 u78 78),Z1395,Z1395⟩,⟨Z2067,(R Z5738 u112 112),Z2067,Z2067⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7593 u28 28),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7805,(R u65 Z34 65)⟩,⟨Z926,(R Z4739 u72 72),Z926,Z926⟩,⟨(R u23 Z1583 23),Z5249,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2325 109),(R Z6586 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,(R Z4042 u72 72),Z194,Z194⟩,⟨Z1095,(R Z4851 u72 72),Z1095,Z1095⟩,⟨(R u107 Z1815 107),Z5406,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z6997 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z4986 u112 112),Z1293,Z1293⟩,⟨Z1983,Z5619,Z1983,Z1983⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7430 u24 24),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u80 Z608 80),Z4472,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1451,(R Z5125 u78 78),Z1451,Z1451⟩,⟨(R Z2176 u170 170),(R Z5781 u112 112),(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨(R u45 Z3113 45),(R (R Z7650 u24 24) u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z985 u87 87),(R (R Z4762 u72 72) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1625,Z5286,Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z6812,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨Z1127,(R (R Z4884 u72 72) u112 112),Z1127,Z1127⟩,⟨(R Z1863 u164 164),Z5452,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨Z2670,(R Z7114 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z483,Z4291,Z483,Z483⟩,⟨Z1325,Z5013,Z1325,Z1325⟩,⟨(R Z2018 u167 167),Z5661,(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨(R Z2916 u185 185),(R Z7457 u94 94),(R Z2916 u185 185),(R Z2916 u185 185)⟩⟩,⟨⟨(R u109 Z664 109),Z4514,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1487 u157 157),(R Z5148 u78 78),(R Z1487 u157 157),(R Z1487 u157 157)⟩,⟨(R u43 Z2217 43),Z6074,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3180 u64 64) u190 190),(R Z7673 u24 24),(R (R Z3180 u64 64) u190 190),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,(R Z4789 u72 72),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5340,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6857,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4138 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u23 Z1162 23),Z4921,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z7196,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,(R Z4350 u112 112),Z512,Z512⟩,⟨(R Z1356 u94 94),(R Z5063 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2051,Z5696,Z2051,Z2051⟩,⟨Z2978,(R Z7526 u28 28),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z753 80),Z4554,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1518,(R (R Z5178 u78 78) u112 112),Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z6350,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7698 u94 94),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7772 u94 94),(R u65 Z21 65)⟩,⟨Z894,Z4644,Z894,Z894⟩,⟨Z1539,(R Z5217 u112 112),Z1539,Z1539⟩,⟨(R u45 Z2308 45),(R Z6474 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z175,(R Z4008 u72 72),Z175,Z175⟩,⟨(R u23 Z1056 23),(R (R Z4833 u72 72) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1777,Z5371,Z1777,Z1777⟩,⟨(R u113 Z2552 113),(R Z6971 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,(R Z4184 u78 78),Z354,Z354⟩,⟨Z1255,Z4955,Z1255,Z1255⟩,⟨(R Z1965 u166 166),Z5601,(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨Z2779,Z7278,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z4444,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨Z1408,(R Z5094 u78 78),Z1408,Z1408⟩,⟨(R (R Z2096 u112 112) u120 120),Z5754,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7619,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,Z7834,(R u1 Z38 1)⟩,⟨Z932,(R (R Z4746 u72 72) u112 112),Z932,Z932⟩,⟨(R Z1595 u63 63),(R Z5253 u112 112),(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨Z2329,Z6694,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,(R Z4857 u72 72),Z1103,Z1103⟩,⟨(R u107 Z1828 107),Z5433,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z7012,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨Z1302,Z4994,Z1302,Z1302⟩,⟨Z1987,(R Z5627 u112 112),Z1987,Z1987⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7435 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨(R Z1462 u124 124),(R Z5130 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2197,(R Z5830 u112 112),Z2197,Z2197⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7655 u24 24) u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z4769 u72 72),Z992,Z992⟩,⟨(R (R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64) u160 160),(R Z5298 u112 112),(R (R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64) u160 160),(R (R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64) u160 160)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6822 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z258,(R Z4104 u112 112),Z258,Z258⟩,⟨Z1134,(R (R Z4896 u72 72) u112 112),Z1134,Z1134⟩,⟨Z1870,Z5457,Z1870,Z1870⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7131 u28 28),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z489,Z4308,Z489,Z489⟩,⟨Z1335,Z5027,Z1335,Z1335⟩,⟨Z2028,Z5666,Z2028,Z2028⟩,⟨(R u113 Z2937 113),Z7475,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z4524,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,⟨(R Z1491 u157 157),(R (R Z5152 u78 78) u112 112),(R Z1491 u157 157),(R Z1491 u157 157)⟩,⟨(R (R u43 Z2225 43) u171 171),(R Z6130 u28 28),(R (R u43 Z2225 43) u171 171),(R (R u43 Z2225 43) u171 171)⟩,⟨(R u128 Z3185 128),(R Z7678 u24 24),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,(R Z4797 u72 72),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5344,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,(R Z4145 u78 78),Z300,Z300⟩,⟨(R u23 Z1166 23),Z4929,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 Z1898 45),Z5488,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),(R (R Z7228 u24 24) u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4363,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1360,(R Z5071 u78 78),Z1360,Z1360⟩,⟨(R u56 Z2055 56),Z5710,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2990,(R Z7567 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R Z776 u111 111),Z4564,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1523,Z5195,Z1523,Z1523⟩,⟨(R u43 Z2247 43),Z6406,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R Z7703 u94 94),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7778 u94 94),(R u65 Z25 65)⟩,⟨Z907,(R Z4676 u112 112),Z907,Z907⟩,⟨Z1545,Z5238,Z1545,Z1545⟩,⟨(R (R u45 Z2312 45) u173 173),(R Z6498 u94 94),(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩⟩,⟨⟨Z182,(R Z4016 u72 72),Z182,Z182⟩,⟨Z1077,(R Z4840 u72 72),Z1077,Z1077⟩,⟨Z1781,(R Z5377 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6975 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z4204,(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨Z1278,Z4960,Z1278,Z1278⟩,⟨Z1970,Z5608,Z1970,Z1970⟩,⟨(R Z2783 u120 120),Z7417,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,Z4448,Z594,Z594⟩,⟨Z1412,(R Z5100 u78 78),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5761,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R u60 Z3073 60) u64 64) u188 188),(R Z7637 u24 24),(R (R (R u60 Z3073 60) u64 64) u188 188),(R (R (R u60 Z3073 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z941 23),(R (R Z4753 u72 72) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1604,Z5260,Z1604,Z1604⟩,⟨(R u45 Z2333 45),Z6742,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1113,(R Z4862 u72 72),Z1113,Z1113⟩,⟨Z1849,(R Z5438 u112 112),Z1849,Z1849⟩,⟨Z2626,Z7023,Z2626,Z2626⟩⟩,⟨⟨Z470,Z4272,Z470,Z470⟩,⟨Z1307,Z5002,Z1307,Z1307⟩,⟨Z1991,Z5641,Z1991,Z1991⟩,⟨(R u56 Z2852 56),(R (R Z7444 u28 28) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4491,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,(R Z5136 u78 78),Z1466,Z1466⟩,⟨Z2202,Z5986,Z2202,Z2202⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7661 u24 24),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1011 u24 24) u28 28) u148 148),(R Z4775 u72 72),(R (R (R Z1011 u24 24) u28 28) u148 148),(R (R (R Z1011 u24 24) u28 28) u148 148)⟩,⟨(R u80 Z1659 80),Z5315,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,(R Z4124 u78 78),Z267,Z267⟩,⟨(R Z1143 u94 94),(R Z4909 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1877,Z5464,Z1877,Z1877⟩,⟨(R u49 Z2687 49),Z7146,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z501,Z4330,Z501,Z501⟩,⟨Z1342,(R Z5042 u112 112),Z1342,Z1342⟩,⟨Z2041,Z5678,Z2041,Z2041⟩,⟨(R u60 Z2949 60),(R Z7504 u24 24),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z697 u16 16) u142 142),Z4531,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,⟨Z1507,(R Z5159 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2230 107),Z6190,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3196 128),(R Z7683 u24 24),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z147,(R Z3976 u72 72),Z147,Z147⟩,⟨Z1031,(R Z4803 u72 72),Z1031,Z1031⟩,⟨Z1754,Z5352,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6905 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,(R Z4150 u78 78),Z309,Z309⟩,⟨(R (R (R u23 Z1170 23) u24 24) u151 151),Z4939,(R (R (R u23 Z1170 23) u24 24) u151 151),(R (R (R u23 Z1170 23) u24 24) u151 151)⟩,⟨(R u109 Z1918 109),(R Z5501 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2737 56),(R Z7238 u28 28),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4423,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1383 u28 28) u155 155),(R Z5077 u78 78),(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨(R u56 Z2059 56),Z5718,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2994 u124 124),(R Z7571 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),Z4568,(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1527,Z5199,Z1527,Z1527⟩,⟨(R u43 Z2251 43),Z6422,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,(R (R Z7736 u28 28) u94 94),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z7745 u28 28),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1532,Z5209,Z1532,Z1532⟩,⟨(R (R Z2294 u112 112) u124 124),Z6442,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z160,(R Z3997 u72 72),Z160,Z160⟩,⟨Z1037,(R Z4811 u72 72),Z1037,Z1037⟩,⟨Z1770,(R Z5358 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6940,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,(R Z4160 u78 78),Z341,Z341⟩,⟨(R (R Z1248 u72 72) u87 87),Z4944,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1939,Z5591,Z1939,Z1939⟩,⟨Z2754,(R (R Z7248 u28 28) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z554 107),Z4429,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,(R (R Z5083 u78 78) u112 112),Z1389,Z1389⟩,⟨Z2064,Z5730,Z2064,Z2064⟩,⟨Z2999,(R (R Z7588 u28 28) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7788 u94 94),(R u65 Z30 65)⟩,⟨Z923,(R Z4735 u72 72),Z923,Z923⟩,⟨(R u23 Z1577 23),Z5245,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2322 109),(R Z6554 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4027 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1091 u87 87),(R Z4847 u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1802 43),Z5395,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2579 49),(R Z6980 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z429 u137 137),Z4216,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z1286,Z4982,Z1286,Z1286⟩,⟨Z1979,Z5615,Z1979,Z1979⟩,⟨(R u56 Z2790 56),(R Z7427 u24 24),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z604 80),Z4464,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1445,(R Z5119 u78 78),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5769 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R (R Z7647 u24 24) u28 28),(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z4759 u72 72) u78 78),Z982,Z982⟩,⟨(R u127 Z1614 127),Z5271,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2338 45),(R Z6794 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,(R Z4876 u72 72),Z1122,Z1122⟩,⟨(R Z1858 u164 164),Z5446,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7109 u24 24) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z477,Z4280,Z477,Z477⟩,⟨Z1316,(R Z5007 u112 112),Z1316,Z1316⟩,⟨Z1996,Z5656,Z1996,Z1996⟩,⟨(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),(R Z7451 u28 28),(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2866 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u109 Z659 109),Z4507,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1474,(R Z5142 u78 78),Z1474,Z1474⟩,⟨(R u43 Z2213 43),(R Z6054 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3158,(R Z7668 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,(R Z4786 u72 72),Z1018,Z1018⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5321,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2512 113),(R Z6850 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,(R Z4130 u78 78),Z292,Z292⟩,⟨(R u23 Z1159 23),(R Z4915 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1885,Z5471,Z1885,Z1885⟩,⟨(R u113 Z2712 113),(R Z7192 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z509,Z4345,Z509,Z509⟩,⟨Z1353,(R Z5060 u78 78),Z1353,Z1353⟩,⟨(R Z2048 u111 111),Z5687,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2962 60),(R (R Z7522 u28 28) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z749 u16 16) u143 143),Z4547,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,⟨(R Z1515 u94 94),(R Z5172 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6302 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7694 u28 28),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7761 u28 28),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4624,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1536,Z5213,Z1536,Z1536⟩,⟨(R u45 Z2303 45),(R Z6462 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z165,(R Z4002 u72 72),Z165,Z165⟩,⟨Z1041,(R Z4829 u72 72),Z1041,Z1041⟩,⟨Z1774,Z5365,Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z6959 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4168 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z4950,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨Z1956,Z5598,Z1956,Z1956⟩,⟨Z2770,(R Z7257 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z565,Z4433,Z565,Z565⟩,⟨Z1397,(R Z5091 u78 78),Z1397,Z1397⟩,⟨(R u56 Z2068 56),Z5741,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3015 43),(R Z7594 u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7818,Z35⟩,⟨Z927,(R Z4740 u72 72),Z927,Z927⟩,⟨Z1584,Z5250,Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z6594 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4044 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,(R Z4852 u72 72),Z1100,Z1100⟩,⟨(R u107 Z1818 107),(R Z5410 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z6999 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,Z4989,Z1296,Z1296⟩,⟨Z1984,(R Z5620 u112 112),Z1984,Z1984⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7431 u24 24),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u80 Z609 80),Z4473,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1453,(R Z5127 u78 78),Z1453,Z1453⟩,⟨(R Z2177 u170 170),(R Z5818 u112 112),(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨(R u45 Z3115 45),(R (R Z7652 u24 24) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R (R (R Z4763 u72 72) u78 78) u112 112),Z986,Z986⟩,⟨(R (R (R (R Z1647 u24 24) u28 28) u64 64) u160 160),Z5290,(R (R (R (R Z1647 u24 24) u28 28) u64 64) u160 160),(R (R (R (R Z1647 u24 24) u28 28) u64 64) u160 160)⟩,⟨(R u109 Z2363 109),(R (R Z6819 u24 24) u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z249,Z4096,Z249,Z249⟩,⟨Z1128,(R Z4887 u72 72),Z1128,Z1128⟩,⟨Z1864,Z5454,Z1864,Z1864⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7116 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z484,Z4292,Z484,Z484⟩,⟨Z1326,Z5015,Z1326,Z1326⟩,⟨(R Z2020 u167 167),Z5663,(R Z2020 u167 167),(R Z2020 u167 167)⟩,⟨(R u113 Z2921 113),(R Z7459 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4515,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1488 u157 157),(R Z5149 u78 78),(R Z1488 u157 157),(R Z1488 u157 157)⟩,⟨(R u43 Z2222 43),Z6086,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3181 u64 64) u190 190),(R Z7674 u24 24),(R (R Z3181 u64 64) u190 190),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,(R Z4790 u72 72),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5341,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4140 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u23 Z1163 23),Z4922,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1889,Z5482,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z7200,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4352 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1357,(R Z5064 u78 78),Z1357,Z1357⟩,⟨(R u56 Z2052 56),(R Z5700 u112 112),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2979,(R Z7531 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z755 80),Z4556,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1520,(R Z5181 u78 78),Z1520,Z1520⟩,⟨(R u43 Z2244 43),(R Z6354 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 Z3250 127),(R Z7699 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7774 u94 94),(R u65 Z22 65)⟩,⟨Z904,Z4652,Z904,Z904⟩,⟨Z1540,Z5220,Z1540,Z1540⟩,⟨(R u45 Z2309 45),(R Z6478 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,(R Z4009 u72 72),Z176,Z176⟩,⟨(R u23 Z1057 23),(R Z4836 u72 72),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1778,Z5373,Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R (R Z6972 u24 24) u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z4189,Z357,Z357⟩,⟨Z1266,Z4956,Z1266,Z1266⟩,⟨(R Z1966 u166 166),Z5602,(R Z1966 u166 166),(R Z1966 u166 166)⟩,⟨Z2780,(R Z7399 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z4445,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨Z1409,(R Z5095 u78 78),Z1409,Z1409⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),Z5755,(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7620,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7835,(R u1 Z39 1)⟩,⟨Z933,(R Z4749 u72 72),Z933,Z933⟩,⟨Z1599,Z5256,Z1599,Z1599⟩,⟨(R u45 Z2330 45),(R Z6719 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z213 1),Z4061,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1104,(R Z4859 u72 72),Z1104,Z1104⟩,⟨(R u107 Z1830 107),Z5434,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),Z7013,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z4247,Z460,Z460⟩,⟨Z1304,Z4995,Z1304,Z1304⟩,⟨Z1988,Z5630,Z1988,Z1988⟩,⟨(R u56 Z2841 56),Z7436,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4484,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1463 u124 124),(R Z5131 u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2198,(R Z5855 u112 112),Z2198,Z2198⟩,⟨(R u109 Z3137 109),(R (R Z7656 u24 24) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z4771 u72 72),Z993,Z993⟩,⟨(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64) u160 160),Z5301,(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64) u160 160),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64) u160 160)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6823 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z261,Z4114,Z261,Z261⟩,⟨Z1137,(R Z4905 u78 78),Z1137,Z1137⟩,⟨Z1874,Z5458,Z1874,Z1874⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7135 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨Z1336,Z5030,Z1336,Z1336⟩,⟨Z2032,(R Z5667 u112 112),Z2032,Z2032⟩,⟨Z2942,Z7476,Z2942,Z2942⟩⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z4528,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z1503,(R Z5155 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z6174,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z3186 128),(R Z7679 u24 24),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1028,(R Z4800 u72 72),Z1028,Z1028⟩,⟨Z1731,Z5346,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6871,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4146 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1167 23),Z4931,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z1899 45),Z5492,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,(R (R Z7229 u24 24) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z530 43),Z4364,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1371,(R Z5073 u78 78),Z1371,Z1371⟩,⟨Z2056,Z5711,Z2056,Z2056⟩,⟨Z2991,(R (R Z7568 u24 24) u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z809 80),Z4565,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1524,Z5196,Z1524,Z1524⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6410 u28 28),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7782 u94 94),(R u65 Z26 65)⟩,⟨Z908,Z4688,Z908,Z908⟩,⟨Z1572,Z5239,Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z6502,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z183,(R Z4020 u72 72),Z183,Z183⟩,⟨Z1078,(R Z4841 u72 72),Z1078,Z1078⟩,⟨Z1782,(R Z5385 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z6976 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z4206,(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨Z1279,(R Z4961 u112 112),Z1279,Z1279⟩,⟨Z1972,Z5609,Z1972,Z1972⟩,⟨(R Z2784 u120 120),Z7419,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4452 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1440,(R Z5115 u78 78),Z1440,Z1440⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5762,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R Z7639 u24 24),(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z954 23),(R (R Z4755 u72 72) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u127 Z1605 127),Z5262,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2334 45),(R Z6752 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R (R Z4863 u72 72) u112 112),Z1114,Z1114⟩,⟨Z1850,Z5441,Z1850,Z1850⟩,⟨Z2628,Z7047,Z2628,Z2628⟩⟩,⟨⟨Z471,Z4273,Z471,Z471⟩,⟨Z1312,Z5003,Z1312,Z1312⟩,⟨Z1992,(R Z5645 u112 112),Z1992,Z1992⟩,⟨(R (R (R u56 Z2861 56) u64 64) u184 184),(R Z7445 u28 28),(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R (R u56 Z2861 56) u64 64) u184 184)⟩⟩,⟨⟨(R u45 Z631 45),Z4492,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1467,(R Z5138 u78 78),Z1467,Z1467⟩,⟨Z2203,(R Z5994 u94 94),Z2203,Z2203⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7662 u24 24),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1014 u24 24) u28 28) u148 148),(R Z4776 u72 72),(R (R (R Z1014 u24 24) u28 28) u148 148),(R (R (R Z1014 u24 24) u28 28) u148 148)⟩,⟨(R u128 Z1660 128),Z5316,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2508 113),(R (R Z6839 u28 28) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,(R Z4125 u78 78),Z268,Z268⟩,⟨Z1144,(R Z4910 u78 78),Z1144,Z1144⟩,⟨Z1880,Z5465,Z1880,Z1880⟩,⟨(R u49 Z2688 49),Z7158,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z505,Z4331,Z505,Z505⟩,⟨Z1343,Z5045,Z1343,Z1343⟩,⟨(R Z2043 u111 111),Z5680,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u60 Z2957 60),(R Z7506 u24 24),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨Z1509,(R (R Z5160 u78 78) u112 112),Z1509,Z1509⟩,⟨(R u107 Z2232 107),(R Z6198 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3198 128),(R (R Z7688 u28 28) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z149,(R (R Z3980 u72 72) u78 78),Z149,Z149⟩,⟨Z1032,(R Z4804 u72 72),Z1032,Z1032⟩,⟨Z1755,Z5353,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6911,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4151 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R (R u23 Z1171 23) u24 24) u151 151),Z4940,(R (R (R u23 Z1171 23) u24 24) u151 151),(R (R (R u23 Z1171 23) u24 24) u151 151)⟩,⟨(R u109 Z1924 109),Z5587,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2745 56),(R Z7239 u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4424,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1384 u28 28) u155 155),(R Z5078 u78 78),(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,⟨Z2060,Z5719,Z2060,Z2060⟩,⟨(R Z2995 u124 124),(R Z7573 u24 24),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),(R Z4570 u112 112),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112)⟩,⟨Z1528,Z5200,Z1528,Z1528⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6426,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3322,(R (R Z7737 u28 28) u94 94),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R Z7748 u28 28),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1533,Z5210,Z1533,Z1533⟩,⟨(R u45 Z2299 45),(R Z6450 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z161,(R Z3999 u72 72),Z161,Z161⟩,⟨Z1038,(R Z4826 u72 72),Z1038,Z1038⟩,⟨Z1771,Z5361,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6942,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z344,(R Z4164 u78 78),Z344,Z344⟩,⟨(R (R Z1249 u87 87) u120 120),Z4945,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1943,Z5592,Z1943,Z1943⟩,⟨Z2759,(R Z7251 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z556 107),Z4430,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R Z5086 u78 78),Z1390,Z1390⟩,⟨(R u56 Z2065 56),Z5732,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7589 u28 28),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7791 u94 94),(R u65 Z31 65)⟩,⟨Z924,(R Z4736 u72 72),Z924,Z924⟩,⟨Z1578,Z5247,Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R Z6570 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4028 u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1093,(R Z4849 u72 72),Z1093,Z1093⟩,⟨(R u43 Z1804 43),Z5401,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2588 49),(R (R Z6992 u28 28) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z4983,Z1287,Z1287⟩,⟨Z1981,Z5617,Z1981,Z1981⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7428 u24 24),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z605,Z4469,Z605,Z605⟩,⟨Z1447,(R Z5121 u78 78),Z1447,Z1447⟩,⟨Z2155,(R Z5774 u112 112),Z2155,Z2155⟩,⟨Z3105,(R (R Z7648 u24 24) u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u87 87),(R (R Z4760 u72 72) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u127 Z1617 127),Z5275,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2339 45),Z6800,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z239 65),Z4089,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,(R (R Z4878 u72 72) u112 112),Z1124,Z1124⟩,⟨(R Z1859 u164 164),Z5448,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u60 Z2648 60),(R Z7110 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z478,Z4284,Z478,Z478⟩,⟨Z1317,Z5010,Z1317,Z1317⟩,⟨Z2006,Z5657,Z2006,Z2006⟩,⟨Z2893,(R Z7453 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z660 109),Z4508,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1475,(R (R Z5143 u78 78) u112 112),Z1475,Z1475⟩,⟨(R u43 Z2214 43),(R Z6062 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3176,(R Z7669 u24 24),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,(R Z4787 u72 72),Z1019,Z1019⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5322 u112 112),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2513 113),(R Z6851 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4131 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z4916 u78 78) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1886,Z5473,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7193 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4347,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1354 u94 94),(R Z5061 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2049,Z5691,Z2049,Z2049⟩,⟨Z2965,(R Z7523 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z751 80),Z4548,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1516 u94 94),(R (R Z5173 u78 78) u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z6306,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7695 u28 28),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7770 u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4628,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1537,Z5214,Z1537,Z1537⟩,⟨(R u45 Z2306 45),(R Z6466 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z166,(R Z4003 u72 72),Z166,Z166⟩,⟨Z1042,(R Z4830 u72 72),Z1042,Z1042⟩,⟨Z1775,Z5367,Z1775,Z1775⟩,⟨(R u113 Z2550 113),(R Z6962 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4170 u78 78) u112 112),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4953,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1962,Z5599,Z1962,Z1962⟩,⟨Z2777,(R Z7259 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z4435,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1400,(R Z5092 u78 78),Z1400,Z1400⟩,⟨(R u56 Z2069 56),(R Z5745 u112 112),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7601 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7819,(R u1 Z36 1)⟩,⟨Z930,(R Z4741 u72 72),Z930,Z930⟩,⟨(R u23 Z1586 23),Z5251,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2327 109),Z6638,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4052 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,(R Z4853 u72 72),Z1101,Z1101⟩,⟨(R u107 Z1819 107),Z5431,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7005 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4236 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,Z4991,Z1299,Z1299⟩,⟨Z1985,Z5623,Z1985,Z1985⟩,⟨(R u127 Z2827 127),(R Z7432 u24 24),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u80 Z610 80),Z4474,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1456,(R Z5128 u78 78),Z1456,Z1456⟩,⟨(R Z2178 u170 170),(R Z5823 u112 112),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨(R u45 Z3124 45),(R (R Z7653 u24 24) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u87 87),(R (R Z4766 u72 72) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),Z5292,(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6820 u24 24) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z251,Z4100,Z251,Z251⟩,⟨Z1131,(R (R Z4889 u72 72) u112 112),Z1131,Z1131⟩,⟨Z1866,Z5455,Z1866,Z1866⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7119 u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z485,(R Z4296 u112 112),Z485,Z485⟩,⟨Z1327,(R Z5016 u112 112),Z1327,Z1327⟩,⟨(R Z2021 u167 167),Z5664,(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨(R u113 Z2928 113),Z7468,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z679,Z4516,Z679,Z679⟩,⟨(R Z1489 u157 157),(R Z5150 u78 78),(R Z1489 u157 157),(R Z1489 u157 157)⟩,⟨(R u43 Z2223 43),Z6094,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3182 u64 64) u190 190),(R Z7675 u24 24),(R (R Z3182 u64 64) u190 190),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,(R Z4793 u72 72),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5342,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6867,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4142 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),Z4924,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1890,(R Z5483 u112 112),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7203 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4361,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1358 u94 94),(R Z5067 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2053,Z5708,Z2053,Z2053⟩,⟨Z2982,(R Z7535 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z758 80),Z4557,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1521,(R (R Z5185 u78 78) u112 112),Z1521,Z1521⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6362 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7701 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7776 u94 94),(R u65 Z23 65)⟩,⟨Z905,(R Z4656 u112 112),Z905,Z905⟩,⟨Z1541,Z5235,Z1541,Z1541⟩,⟨(R u45 Z2310 45),(R Z6482 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,(R Z4010 u72 72),Z177,Z177⟩,⟨Z1067,(R Z4838 u72 72),Z1067,Z1067⟩,⟨Z1779,Z5374,Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R (R Z6973 u24 24) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z4191,Z360,Z360⟩,⟨Z1267,Z4957,Z1267,Z1267⟩,⟨(R Z1967 u166 166),(R Z5603 u112 112),(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨(R Z2781 u120 120),(R Z7411 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z4446,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨Z1410,(R Z5096 u78 78),Z1410,Z1410⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),(R Z5756 u112 112),(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,⟨(R u107 Z3045 107),(R (R Z7633 u24 24) u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,Z7837,(R u1 Z40 1)⟩,⟨Z934,(R (R Z4751 u72 72) u78 78),Z934,Z934⟩,⟨Z1601,Z5258,Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z6725,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R Z4860 u72 72),Z1105,Z1105⟩,⟨Z1833,Z5435,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z463,Z4248,Z463,Z463⟩,⟨Z1305,Z4996,Z1305,Z1305⟩,⟨Z1989,Z5632,Z1989,Z1989⟩,⟨(R u56 Z2843 56),Z7438,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u45 Z625 45),Z4488,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1464 u124 124),(R Z5132 u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R u109 Z3139 109),(R (R Z7657 u24 24) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z999,(R Z4772 u72 72),Z999,Z999⟩,⟨Z1656,(R Z5305 u112 112),Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R Z6824 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z4116,Z262,Z262⟩,⟨Z1140,(R Z4906 u78 78),Z1140,Z1140⟩,⟨Z1875,(R Z5459 u112 112),Z1875,Z1875⟩,⟨Z2681,(R Z7141 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z499,Z4324,Z499,Z499⟩,⟨Z1337,Z5034,Z1337,Z1337⟩,⟨Z2035,Z5674,Z2035,Z2035⟩,⟨Z2946,(R (R Z7502 u24 24) u28 28),Z2946,Z2946⟩⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z4529,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨Z1504,(R Z5157 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2228 107),Z6182,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3189,(R Z7680 u24 24),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1029,(R Z4801 u72 72),Z1029,Z1029⟩,⟨Z1742,(R Z5347 u112 112),Z1742,Z1742⟩,⟨Z2522,Z6872,Z2522,Z2522⟩⟩,⟨⟨(R u23 Z306 23),(R Z4148 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1168 23),Z4935,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u45 Z1904 45),(R Z5494 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,(R Z7233 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z4421,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1381 u28 28) u155 155),(R Z5075 u78 78),(R (R Z1381 u28 28) u155 155),(R (R Z1381 u28 28) u155 155)⟩,⟨(R u56 Z2057 56),(R Z5712 u112 112),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2992,(R (R Z7569 u24 24) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z4566,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨Z1525,Z5197,Z1525,Z1525⟩,⟨(R u43 Z2249 43),(R Z6414 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R (R Z7733 u28 28) u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R Z7783 u94 94),(R u65 Z27 65)⟩,⟨Z920,(R Z4704 u112 112),Z920,Z920⟩,⟨Z1573,Z5240,Z1573,Z1573⟩,⟨(R u109 Z2315 109),(R (R Z6534 u28 28) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,(R Z4024 u72 72),Z187,Z187⟩,⟨Z1088,(R Z4842 u72 72),Z1088,Z1088⟩,⟨Z1784,Z5388,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z6977 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),Z4208,(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,⟨Z1281,Z4964,Z1281,Z1281⟩,⟨Z1973,Z5610,Z1973,Z1973⟩,⟨Z2785,(R (R Z7424 u24 24) u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z597 80),Z4461,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1441,(R Z5116 u78 78),Z1441,Z1441⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5763 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),(R (R (R Z7643 u24 24) u28 28) u94 94),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R (R Z4756 u72 72) u78 78),Z960,Z960⟩,⟨(R u127 Z1608 127),(R Z5263 u112 112),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2335 45),Z6758,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1115,(R Z4866 u72 72),Z1115,Z1115⟩,⟨Z1852,Z5443,Z1852,Z1852⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7076,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨Z1313,Z5004,Z1313,Z1313⟩,⟨Z1993,Z5653,Z1993,Z1993⟩,⟨(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184),(R Z7447 u28 28),(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2862 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4494 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1468,(R Z5139 u78 78),Z1468,Z1468⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7663 u24 24),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1015 u24 24) u28 28) u148 148),(R Z4778 u72 72),(R (R (R Z1015 u24 24) u28 28) u148 148),(R (R (R Z1015 u24 24) u28 28) u148 148)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5317,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2509 113),(R Z6842 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,(R Z4126 u78 78),Z270,Z270⟩,⟨(R Z1145 u94 94),(R Z4911 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1881,Z5466,Z1881,Z1881⟩,⟨(R u49 Z2693 49),Z7159,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4332,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1347,(R Z5049 u112 112),Z1347,Z1347⟩,⟨(R Z2044 u111 111),Z5681,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 Z2958 60),(R Z7507 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z746 u16 16) u143 143),(R Z4536 u112 112),(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨Z1510,(R Z5163 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z6218,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3209 u94 94),(R Z7689 u28 28),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z152,(R Z3985 u72 72),Z152,Z152⟩,⟨Z1033,(R Z4805 u72 72),Z1033,Z1033⟩,⟨Z1756,Z5354,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4152 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R (R u23 Z1172 23) u24 24) u151 151),Z4941,(R (R (R u23 Z1172 23) u24 24) u151 151),(R (R (R u23 Z1172 23) u24 24) u151 151)⟩,⟨(R u109 Z1925 109),Z5588,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2748 56),Z7240,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4425,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1385 u28 28) u155 155),(R Z5079 u78 78),(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,⟨(R u56 Z2061 56),(R Z5720 u112 112),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2996 u124 124),(R Z7574 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112),(R Z4572 u112 112),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112)⟩,⟨Z1529,Z5202,Z1529,Z1529⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3323,(R (R Z7738 u28 28) u94 94),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36296 ok36296)
