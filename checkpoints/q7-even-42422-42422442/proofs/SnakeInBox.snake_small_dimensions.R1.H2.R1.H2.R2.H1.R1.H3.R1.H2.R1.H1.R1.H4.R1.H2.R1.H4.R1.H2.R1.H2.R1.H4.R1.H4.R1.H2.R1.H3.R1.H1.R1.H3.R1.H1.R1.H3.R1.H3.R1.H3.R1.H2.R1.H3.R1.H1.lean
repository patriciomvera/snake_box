import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32213 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 6641584550441164013584) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 954862083492184116) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 15570763880) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 927848735286345744) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 6641602569237720039448) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877828) (lf 122608164356138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718443) (lf 936852087592583204) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 878307491057238046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 864793387331960860) (lf 11879686289) (lf 11879686289)) (node (lf 6510223377) (lf 6125057699778824273932) (lf 6510223377) (lf 6510223377)) (node (lf 16846250171) (lf 8707908134668730171440) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 954865381221548067) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703145) (lf 7600833269868454576168) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 8707628896098669903892) (lf 761931) (lf 761931)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 7600869285471334072336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 1144016568389992506) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 17181425726) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 837759151089598488) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915728511147) (lf 7600896311467144855576) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443753096) (lf 8559919828922833928200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1657385143260282928) (lf 9002803832771928522790) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114910844559497) (lf 878307491728326696) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213615283) (lf 116554675683356) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 7010528436916257636364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141304358985919) (lf 1153055656971763762) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 119309428007049) (lf 954868679756505152) (lf 119309428007049) (lf 119309428007049)) (node (lf 105016045559987) (lf 7822284270745919422504) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 9002866873271107174420) (lf 2056403) (lf 2056403)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 7822347307946563190800) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940559313576148996) (lf 14966423564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047028777) (lf 828753601907441700) (lf 7047028777) (lf 7047028777))) (node (node (lf 24740957888523) (lf 107213658325020) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 756691601501437980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513037) (lf 6494001586253917896712) (lf 15906513037) (lf 15906513037)) (node (lf 958517) (lf 1044936280029069354) (lf 958517) (lf 958517))) (node (node (lf 15944596496403) (lf 878304193461829676) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447603) (lf 774706003769131038) (lf 103916265447603) (lf 103916265447603)) (node (lf 12617996333166321254422) (lf 140749837533196) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3252619) (lf 1062977068025610344) (lf 3252619) (lf 3252619))) (node (node (lf 12550660251) (lf 1144030864524427348) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 7600896322462261133356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1040479) (lf 96768163708966) (lf 1040479) (lf 1040479)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 6198817661073102192664) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181895) (lf 14161576004) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 8560081973902582349860) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794827) (lf 116559171977244) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071953479747289230) (lf 1144006672784883740) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532684431) (lf 1153055654153191432) (lf 131405532684431) (lf 131405532684431)) (node (lf 25233883224) (lf 855785096081817648) (lf 25233883224) (lf 25233883224))) (node (node (lf 117108257235077) (lf 954862082686615587) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 7822284265248361283614) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 1153051256509267982) (lf 6510288981) (lf 6510288981)) (node (lf 3522833) (lf 1153052362329145452) (lf 3522833) (lf 3522833))) (node (node (lf 87421577519247) (lf 774698303697944592) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956091) (lf 7600896326860307644468) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 104465416306736) (lf 1876131) (lf 1876131)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 7822176171160722800656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028272) (lf 7600923351756606799930) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 12752224318) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 107212048171024) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 7822194189957278826520) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1044957720908464176) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976937) (lf 140750106165284) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175854089) (lf 954870333990141982) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766697) (lf 1144016568389681180) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027399313) (lf 828752500785184780) (lf 14027399313) (lf 14027399313)) (node (lf 208915397509228) (lf 1153051258790969392) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671546503) (lf 102265520914490) (lf 10671546503) (lf 10671546503)) (node (lf 105565532881064) (lf 6862999535715749363752) (lf 105565532881064) (lf 105565532881064)) (node (lf 1007699) (lf 1153018271562596372) (lf 1007699) (lf 1007699)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 7084387473004291375120) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9445602264933595545776) (lf 9371846814931498893376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257863) (lf 130855843250256) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 900827138058944536) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125901) (lf 7379562404179991855128) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 96766150443016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13651140117478999998514) (lf 1153025969352065062) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 936845489248256140) (lf 954855490918711336) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1089970077883973778) (lf 6641584558137745408030) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 6567833600744187363340) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099733975230) (lf 1044939579503476798) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7969822186296669536392) (lf 105559559266368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001394393267) (lf 900812290893873192) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056347) (lf 91270471270436) (lf 2056347) (lf 2056347)) (lf 3277107))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 1143993478645809168) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369576645) (lf 122608164175892) (lf 15369576645) (lf 15369576645)) (node (lf 128108541542600) (lf 6494019616045590200356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887652990688889487364) (lf 107214463729692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468647) (lf 864777994168942620) (lf 16040468647) (lf 16040468647)) (node (lf 1062970472298791108) (lf 828759097586614280) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 134706483601589) (lf 936852087995236394) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190542357) (lf 107213927219244) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 7379508364282998194206) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 1153029266142167052) (lf 2023641) (lf 2023641)) (node (lf 3326211) (lf 140753327587436) (lf 3326211) (lf 3326211))) (node (node (lf 1279038238836817932) (lf 684626310076760080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557187765) (lf 7379562415175108132908) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826975) (lf 134151559610406) (lf 1826975) (lf 1826975)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 7084261376612771282968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 2097235) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 828760198977306660) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 10939531292) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 900814488306286620) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1153002877862707212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 140749837828144) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 98962489376803) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 7822320294045380313118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 12617678868) (lf 6510288969) (lf 6510288969)) (lf 3375385)) (node (node (lf 999903581552459918) (lf 900799095143366672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341791) (lf 7379562419573154644020) (lf 4228341791) (lf 4228341791)) (node (lf 1892515) (lf 130853695766576) (lf 1892515) (lf 1892515)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 6862963493724590800912) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028272) (lf 7600959380553625829434) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 15839232108) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 774702701744513048) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 7084360455804573614104) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 122608701374532) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 1153049058962374692) (lf 7449944113) (lf 7449944113))) (node (node (lf 10035389090457605750796) (lf 107212987695134) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 1144019866924613660) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679955) (lf 1153011673955860492) (lf 679955) (lf 679955)) (node (lf 208914994790492) (lf 1062950679075455026) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330573011789929414664) (lf 1144021520219095098) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845361676440) (lf 9371756729744811786280) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007643) (lf 1153019371074240532) (lf 1007643) (lf 1007643)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 9371783738148436525072) (lf 1384489) (lf 1384489)) (node (lf 1153027620096901296) (lf 9371900858127027437632) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 134155988795496) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 83569326448664) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 9371810764144247308312) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513099) (lf 127552476479496) (lf 15906513099) (lf 15906513099)) (node (lf 16577880243) (lf 828759099868315690) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 92369916264488) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 7822176178857304195102) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 8560081960708442816524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105598) (lf 140753059119208) (lf 2105598) (lf 2105598))) (node (node (lf 2080612379) (lf 109964249792584) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276699) (lf 1144006672785342504) (lf 105015911276699) (lf 105015911276699)) (node (lf 794717) (lf 12349374500) (lf 794717) (lf 794717)) (lf 3506485))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 810731499300290584) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369674949) (lf 11811840048) (lf 15369674949) (lf 15369674949)) (node (lf 128108541313192) (lf 7010528450110397169700) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95117487743109) (lf 107214866432028) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419495) (lf 86867861291036) (lf 16040419495) (lf 16040419495)) (node (lf 1062970471896088716) (lf 103366442156040) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 134706416484532) (lf 140750106214442) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 83417800140907063963435012) (lf 878304193998700596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 7084387480700872769566) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 1153055654421626892) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 1153055657777070142) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 6862873421732043227152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787683500) (lf 900814489917128748) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1585320401457348688) (lf 12617859114) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 878294295977984016) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520700901422022666) (lf 711652310450946072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 1004399484933111844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892973) (lf 103366442385444) (lf 892973) (lf 892973))) (node (node (lf 113809185431687) (lf 139651063988252) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477613) (lf 1144008871808172060) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 97865930522636) (lf 5436465225) (lf 5436465225)) (node (lf 1007675) (lf 1044938479454978096) (lf 1007675) (lf 1007675))) (node (node (lf 954862087250813060) (lf 1144013269854748707) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 927828391100006430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 6493992585651732906004) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 319523) (lf 6198817656675055681552) (lf 319523) (lf 319523)) (node (lf 11732696719620923932702) (lf 9371810779537410097204) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1990851) (lf 12617924658) (lf 1990851) (lf 1990851)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 774698307187736592) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 7822347331036307374138) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443547813) (lf 114361960628286) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 810737553325326360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 810731502253277208) (lf 59926672416781) (lf 59926672416781)) (node (lf 7969930299079227113608) (lf 140752455336016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315529777) (lf 846770199574429734) (lf 7315529777) (lf 7315529777))) (node (node (lf 97316511015049) (lf 837761893560287267) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959840787) (lf 1144024264971190300) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 6494019602851450667020) (lf 1728659) (lf 1728659)) (node (lf 1720444884026638398) (lf 1098981675117740082) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462613) (lf 900827140743299136) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104751532957909034) (lf 7822257249148155150376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056413) (lf 1098979474081218580) (lf 2056413) (lf 2056413)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 864770299735310352) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 1144024264971386952) (lf 1614019) (lf 1614019)) (node (lf 860263) (lf 17181818990) (lf 860263) (lf 860263))) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 7822347312344609701912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906513093) (lf 6493992579054663139336) (lf 15906513093) (lf 15906513093)) (node (lf 958579) (lf 9002803834970951778346) (lf 958579) (lf 958579))) (node (node (lf 12013723795) (lf 810742495423397932) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 6862963501421172195358) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 729159) (lf 1153019370537369612) (lf 729159) (lf 729159)) (node (lf 17249059008) (lf 1044939579771912254) (lf 17249059008) (lf 17249059008))) (node (node (lf 2080595979) (lf 116554675683363) (lf 2080595979) (lf 2080595979)) (node (lf 102816351084699) (lf 7822230229749414133804) (lf 102816351084699) (lf 102816351084699)) (node (lf 761885) (lf 127554355527716) (lf 761885) (lf 761885)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 927825091356753944) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 1728700) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 6567833613938326896676) (lf 8255266859) (lf 8255266859))) (node (node (lf 774698310208405636) (lf 109962102112284) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040386703) (lf 837761893560287260) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 140750105935880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783975) (lf 828760199782613040) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190675) (lf 900818892459933748) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859493557) (lf 837756398552432670) (lf 134702859493557) (lf 134702859493557)) (node (lf 1630359) (lf 17181032462) (lf 1630359) (lf 1630359)) (node (lf 3293453) (lf 1153051260938453072) (lf 3293453) (lf 3293453))) (node (node (lf 10551960982613777399830) (lf 7822104113566684741648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565801316524) (lf 9371900847131911159852) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892581) (lf 17181261866) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 864770297587589136) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550774955) (lf 6862945483724127797272) (lf 12550774955) (lf 12550774955)) (node (lf 57729259986953) (lf 1044957720103157796) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1098979475154960420) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 837759151492251678) (lf 10671480971) (lf 10671480971)) (node (lf 3288670225) (lf 927840484519739420) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 114358605185036) (lf 5436465169) (lf 5436465169)) (node (lf 17114816755) (lf 140750106263600) (lf 17114816755) (lf 17114816755))) (node (node (lf 204823) (lf 864793393975787578) (lf 204823) (lf 204823)) (node (lf 170428463464486) (lf 6641602578033813061672) (lf 170428463464486) (lf 170428463464486)) (node (lf 14564270233) (lf 9002749779680795328532) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 1368227) (lf 7600770206279531741200) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9371846808334429126708) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1540280) (lf 1876069) (lf 1876069)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 6862945479326081286160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866527) (lf 9371900851529957670964) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 15839199340) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 954852740864573456) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 6862963498122637312024) (lf 15772115115) (lf 15772115115)) (node (lf 99135164195684672269221896) (lf 116011094638640) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718439) (lf 1044938478649671716) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 900827138461597726) (lf 1187857) (lf 1187857)) (node (lf 12953460905) (lf 900822184887795740) (lf 12953460905) (lf 12953460905)) (node (lf 14027448521) (lf 6272631652368769122316) (lf 14027448521) (lf 14027448521)) (node (lf 1144052310303654074) (lf 9003056039848619868208) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10671562903) (lf 954865386523361338) (lf 10671562903) (lf 10671562903)) (node (lf 106115288703129) (lf 7822194198753371848744) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 9002776801278559600660) (lf 1007709) (lf 1007709)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 7600959383852160712768) (lf 141300197728433) (lf 141300197728433)) (node (lf 6912794663) (lf 114362363281476) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 837753098071392280) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 7822257240352062128152) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1152998479547695112) (lf 1663051) (lf 1663051)) (node (lf 1657385142991847472) (lf 1153018272770555942) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 792713258540826760) (lf 900827139132686376) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133603213598867) (lf 1144030862041055260) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 8707628891700623392780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304358953199) (lf 104466222612542) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559979) (lf 864783493874843688) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 1153035863748902932) (lf 1728667) (lf 1728667)) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 9371873810140984098832) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 122608164110348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 846768000416923684) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559941) (lf 94568939094044) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879669903) (lf 774706000279355420) (lf 11879669903) (lf 11879669903)) (node (lf 15906611397) (lf 828753600028393480) (lf 15906611397) (lf 15906611397)) (node (lf 7852564533) (lf 1062950678538584106) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 954857689941966892) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 9371720695450234617886) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 1044938477039058956) (lf 1777875) (lf 1777875)) (node (lf 3260675) (lf 1099005865044639848) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 1144030866671910996) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 7822257251347178405932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778271) (lf 12349390886) (lf 778271) (lf 778271)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 6346391613663047041048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6912794631) (lf 15570108499) (lf 6912794631) (lf 6912794631)) (node (lf 15906726059) (lf 8707655926492527198244) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794823) (lf 116553870237724) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176731369614) (lf 810742494416699420) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 78074720927756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206715971502168) (lf 1044936280431722544) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 117110136316053) (lf 954862087988478004) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 864777996316704798) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 90169885884436) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 1153055660864077932) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031887) (lf 810727101253779472) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 7822257255745224917044) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 114361021104176) (lf 1925351) (lf 1925351)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 756683908678221840) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 7822284280641524072506) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 13154877508) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 107212584484888) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 774702705234247704) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 12617973843) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976913) (lf 1153025969217847332) (lf 7449976913) (lf 7449976913))) (node (node (lf 26939175837705) (lf 86867861331998) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390276241) (lf 900825483422728220) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912791167120) (lf 846766899294666764) (lf 114912791167120) (lf 114912791167120)) (node (lf 208915397509212) (lf 1153055656837546032) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 711652314142883974) (lf 107214866743354) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105565532881048) (lf 7379508369780556333096) (lf 105565532881048) (lf 105565532881048)) (node (lf 679963) (lf 828760197903564820) (lf 679963) (lf 679963)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 7379535378184181071888) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231151800) (lf 7822347334334842257472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 17181573200) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 927848735823216664) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 7600923333064909127704) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695947) (lf 12349145096) (lf 1695947) (lf 1695947)) (node (lf 16577896691) (lf 8560226090190170095654) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256136) (lf 954855485616971816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929061900174174208146) (lf 6862945487022662680606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 828759097855049740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445881521099197104318) (lf 1098982775032021054) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878684850667656) (lf 107215269396544) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 103916399583387) (lf 7822347321140702724136) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956932425629850) (lf 93469494558756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309875))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 711652306021744664) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495621) (lf 14966620196) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542568) (lf 6567806592340562624548) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743115) (lf 102258473984028) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040468623) (lf 900806791724777500) (lf 16040468623) (lf 16040468623)) (node (lf 990906280788394124) (lf 846773496096096264) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 134705544077493) (lf 1044938479052324906) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 837768490630152227) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 7822230222052832739358) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 1153035863212032012) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 140753461805166) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 6198790635077291409424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557187757) (lf 7600923344060025405484) (lf 106115557187757) (lf 106115557187757)) (node (lf 12986944728738600517712) (lf 17181229094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 13745036271623) (lf 734170311808974864) (lf 13745036271623) (lf 13745036271623)) (node (lf 8560118009301034123400) (lf 7379409281792660979736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 2097247) (lf 13490512007) (lf 13490512007)) (node (lf 9224444023324234301610) (lf 846774597486788644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431691) (lf 6442999836) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605737) (lf 927836086473162780) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092016033906830) (lf 90169349013516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1040507) (lf 855787295105073200) (lf 1040507) (lf 1040507))) (node (node (lf 954862087250813074) (lf 98966986031156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 900806793335734302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794713) (lf 134150351650836) (lf 794713) (lf 794713)) (lf 3408153)) (node (node (lf 999903581552427150) (lf 954842291477118992) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 7600923348458071916596) (lf 8523341883) (lf 8523341883)) (node (lf 1990891) (lf 134152230699056) (lf 1990891) (lf 1990891)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 7084324422609508073488) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369008) (lf 7822320309438543102010) (lf 21475369008) (lf 21475369008)) (node (lf 15906676933) (lf 15973449838) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 774708756306296856) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964941) (lf 7379508360984463310872) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 129757338894444) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449747505) (lf 9003074047650059616292) (lf 7449747505) (lf 7449747505))) (node (node (lf 10035389090457605750792) (lf 774711505823563816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 6494001588452941152268) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 1098979476094484530) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853262868) (lf 900825483422728227) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 103366442254356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 7379562399781945344016) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 1144019866924875840) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 17181769832) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 89620398997528) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 7600959361861928157208) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415693) (lf 134149546344456) (lf 14027415693) (lf 14027415693)) (node (lf 16846315699) (lf 846773498377797674) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 92365419733032) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 756691605259616286) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 8707655913298387664908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249059008) (lf 1099008063799459948) (lf 17249059008) (lf 17249059008))) (node (node (lf 1946378251) (lf 954876383787122766) (lf 1946378251) (lf 1946378251)) (node (lf 138001528610995) (lf 6862999537914772619308) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321693) (lf 12617809956) (lf 6510321693) (lf 6510321693)) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 837753097467166744) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295801989) (lf 14966718512) (lf 14295801989) (lf 14295801989)) (node (lf 128108407095464) (lf 8707628904894762926116) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9731940485) (lf 105557411520540) (lf 9731940485) (lf 9731940485)) (node (lf 12819193999) (lf 1144001175226662940) (lf 12819193999) (lf 12819193999)) (node (lf 1062970472298741900) (lf 1044936277747367944) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1103514964915290292) (lf 1153035865225297962) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 7379535385880762466334) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 96766553096206) (lf 2023647) (lf 2023647)) (node (lf 3293449) (lf 1153035866970128452) (lf 3293449) (lf 3293449))) (node (node (lf 1279072873654419468) (lf 7084234350616960499728) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105565801365684) (lf 7822347323339725979692) (lf 105565801365684) (lf 105565801365684)) (node (lf 1585320401457315920) (lf 114360618450986) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473729))) (node (node (node (lf 40134926016521) (lf 878300893047848976) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380184383522) (lf 9371657641756916432920) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1646665) (lf 116011094540324) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 855785095276511268) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671497359) (lf 756694358199435294) (lf 10671497359) (lf 10671497359)) (node (lf 3288702993) (lf 837768490630152220) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 12349177868) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523833459) (lf 1062952877964492848) (lf 8523833459) (lf 8523833459))) (node (node (lf 1237015) (lf 1144013272338382900) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 954849988864278558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729113) (lf 828752501322055700) (lf 729113) (lf 729113)) (lf 3375389)) (node (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 7600959377255090946100) (lf 12953575611) (lf 12953575611)) (node (lf 1990819) (lf 114361155321906) (lf 1990819) (lf 1990819)) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 9371720687753653223440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 927843784262795322) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 127556100358206) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 810731500307120152) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 9371756720948718764056) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 76974940848136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047094321) (lf 828759099599880230) (lf 7047094321) (lf 7047094321))) (node (node (lf 114908697059465) (lf 837761900606865448) (lf 114908697059465) (lf 114908697059465)) (node (lf 7718002739) (lf 954876376337989660) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 6567806579146423091212) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 140750106279986) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462601) (lf 927848738507571264) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 837761896110571560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 140749837598740) (lf 1810587) (lf 1810587)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 9371810759746200797200) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 954876377143345230) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 17181868148) (lf 860261) (lf 860261))) (node (node (lf 7453250302387237781643) (lf 89620801110044) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 954846690329395224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027366541) (lf 846766899026231304) (lf 14027366541) (lf 14027366541)) (node (lf 7852679221) (lf 1153018273038991402) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013756563) (lf 837764092583575587) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 7084324430306089467934) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 729111) (lf 103366442188812) (lf 729111) (lf 729111)) (node (lf 2105536) (lf 1098982775300456510) (lf 2105536) (lf 2105536))) (node (node (lf 3959676955) (lf 116559172075604) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 810742497369554988) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 129753378816036) (lf 1810645) (lf 1810645)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 954846689523630104) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 1827004) (lf 5302198343) (lf 5302198343)) (node (lf 7181262891) (lf 828759099465662500) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 109964249595932) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 900812289282998300) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 1153025967338799112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654554599654) (lf 8707664940288851722288) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 117108257235091) (lf 900818886352986164) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 9371783745845017919518) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023575) (lf 1153011674090078222) (lf 2023575) (lf 2023575)) (node (lf 3293455) (lf 1153055658985029712) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399822) (lf 684626314640162832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1144008871808598060) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 97868346441776) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 864770297789153296) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234443) (lf 7379454317788934766616) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1098994318561935396) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735147) (lf 140749837729828) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671480967) (lf 864777994168983582) (lf 10671480967) (lf 10671480967)) (node (lf 4362477585) (lf 954862082686615580) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 129751768203276) (lf 6510223433) (lf 6510223433)) (node (lf 17114816747) (lf 1153025970023153712) (lf 17114816747) (lf 17114816747))) (node (node (lf 188435) (lf 878307492936286266) (lf 188435) (lf 188435)) (node (lf 170428463464470) (lf 6862963506918730334248) (lf 170428463464470) (lf 170428463464470)) (node (lf 119311240331416) (lf 1153011674492731412) (lf 119311240331416) (lf 119311240331416)) (lf 3522845)) (node (node (lf 1400995) (lf 7822131135164449013776) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 7822347327737772490804) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 12752191550) (lf 7047258181) (lf 7047258181)) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 7084306408210998558736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 1144013269855109172) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 16376070260) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 954870333050617872) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 7084324427007554584600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 122608164405296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718415) (lf 1062952877159186468) (lf 17114718415) (lf 17114718415))) (node (node (lf 9346855575561) (lf 927848736225869854) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879653521) (lf 954865381221548060) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 6493992581253686394892) (lf 14027448465) (lf 14027448465)) (node (lf 8255348845) (lf 1153049059767681072) (lf 8255348845) (lf 8255348845))) (node (node (lf 10268893319) (lf 954865381221621818) (lf 10268893319) (lf 10268893319)) (node (lf 101716973658265) (lf 774711501327269928) (lf 101716973658265) (lf 101716973658265)) (node (lf 761883) (lf 846773496901402644) (lf 761883) (lf 761883)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 810727104206766096) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 7822320312737077985344) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 17181474884) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 878304192119652376) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 837753100017549336) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 78074452492296) (lf 7181295691) (lf 7181295691)) (node (lf 1657384043480219696) (lf 1044936279760633894) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 936828446616682632) (lf 927848736896958504) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 837768498751226002) (lf 139646433230876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704738771093) (lf 9002776796880513089548) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358887615) (lf 134153036562548) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972861642219094152) (lf 105559559241763) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399648939) (lf 9371810772940340330536) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056395) (lf 1153051256911921172) (lf 2056395) (lf 2056395)) (lf 3195187))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 954842292282884112) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940565910645915652) (lf 14161182740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 8560036937906308562980) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 24740957921293) (lf 107213926793244) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468651) (lf 810734797835190300) (lf 16040468651) (lf 16040468651)) (node (lf 15906414733) (lf 8560036922513145774088) (lf 15906414733) (lf 15906414733)) (node (lf 7852433461) (lf 140749837778986) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944596496389) (lf 954870334929666092) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 6862999530218191224862) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827033) (lf 1062952875548573708) (lf 1827033) (lf 1827033)) (node (lf 3285391) (lf 140753059151976) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 139648916504672) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 837764095133827116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827023) (lf 12617826342) (lf 1827023) (lf 1827023)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 6641539518842936737816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 15839518828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 9002803831672416895012) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961376916589078724614) (lf 116561319460892) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731336846) (lf 837764092583575580) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 81373255860236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 25233784920) (lf 1062950678941237296) (lf 25233784920) (lf 25233784920))) (node (node (lf 117110136283269) (lf 954862082686738484) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 9371810767442782191646) (lf 134702859460757) (lf 134702859460757)) (node (lf 729173) (lf 97866467393556) (lf 729173) (lf 729173)) (node (lf 3227925) (lf 1153055660998295662) (lf 3227925) (lf 3227925))) (node (node (lf 999886538786652302) (lf 837748699420655632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 837768493180338228) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 127555160834096) (lf 1990887) (lf 1990887)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 9371702673355143708688) (lf 95119098552453) (lf 95119098552453)) (node (lf 21475369022) (lf 864793389479493690) (lf 21475369022) (lf 21475369022)) (node (lf 15638241477) (lf 13960183888) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 878288798956634136) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416811) (lf 9371720692151699734552) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 127555697705043) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976881) (lf 8560226089090658467876) (lf 7449976881) (lf 7449976881))) (node (node (lf 44533509398541) (lf 89620801650718) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 954868679756480540) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 7010501415318493364236) (lf 696403) (lf 696403)) (node (lf 208915397443676) (lf 103366442500146) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1253401) (lf 1144016570873266234) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 7822230227550390878248) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007691) (lf 846774596413046804) (lf 1007691) (lf 1007691)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 7822257235954015617040) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231151792) (lf 927847082797678656) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911047) (lf 129757942218856) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 954852741401444376) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 7822284261949826400280) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 12617580552) (lf 1925323) (lf 1925323)) (node (lf 16846332147) (lf 1153051258119880742) (lf 16846332147) (lf 16846332147))) (node (node (lf 936845489248239752) (lf 954870334661230632) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1089973376418857106) (lf 7084306415907579953182) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 846773496364531724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881518900173848766) (lf 140750240546878) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 972878684850651272) (lf 1144021520621748288) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001394393259) (lf 954855486422417448) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 96768029491236) (lf 1810525) (lf 1810525)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 756688302966538264) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 14161362986) (lf 125908377215173) (lf 125908377215173)) (node (lf 1049465172316979368) (lf 828755800930730020) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731940491) (lf 102265520603164) (lf 9731940491) (lf 9731940491)) (node (lf 12819194023) (lf 927828389891653660) (lf 12819194023) (lf 12819194023)) (node (lf 1062963874826322060) (lf 8560081958509419560968) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 134706416615636) (lf 1062952877561839658) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190509573) (lf 837768497676632116) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460787) (lf 810734800788160542) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023635) (lf 1153049057351761932) (lf 2023635) (lf 2023635)) (node (lf 3514795) (lf 140753864458356) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873654468628) (lf 6346364587667236257808) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399665325) (lf 7822284272944942678060) (lf 103916399665325) (lf 103916399665325)) (node (lf 12986944728738600517712) (lf 96768432144426) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 878285499884830736) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 2097375) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 8707664933691781955620) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 13087014940) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288703017) (lf 954857684640038940) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 93467883945996) (lf 1712209) (lf 1712209)) (node (lf 1007731) (lf 882808892869345328) (lf 1007731) (lf 1007731))) (node (node (lf 7822230218758660702340) (lf 98962489499700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 9371846796239801221150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 17181081620) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 79171279880208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 7822284277342989189172) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 17181311024) (lf 1925315) (lf 1925315)) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 7379472327789397770256) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421881) (lf 900822186498523194) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676901) (lf 16376103028) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055082509) (lf 7600869289869380583448) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 134155385405556) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726417) (lf 1153051257985663012) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389090457605734408) (lf 878296496611885096) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3959857203) (lf 954873077803057180) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 8560036924712169029644) (lf 1728707) (lf 1728707)) (node (lf 1720444884832075870) (lf 140749837844530) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1261056275853262856) (lf 900825489529700416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576115755) (lf 7379535391378320605224) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 855785094202769428) (lf 1827037) (lf 1827037)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 954873078608461896) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 130857722298476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 83569326710808) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 7822320290746845429784) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906463941) (lf 17180983304) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 7010555475006696325162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 107213658783784) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 9371702681051725103134) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 1153018271025725452) (lf 729171) (lf 729171)) (node (lf 17249059008) (lf 140753327554668) (lf 17249059008) (lf 17249059008))) (node (node (lf 3959660571) (lf 113262784675918) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 7084360466799689891884) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 104464611000356) (lf 761941) (lf 761941)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 864774695634042904) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377182341) (lf 1507411) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742795) (lf 9002776810074652622884) (lf 7315742795) (lf 7315742795))) (node (node (lf 11611021453) (lf 105564055535644) (lf 11611021453) (lf 11611021453)) (node (lf 16040419471) (lf 774711497837576220) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 140749837500424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134705476960436) (lf 9003074050948594499626) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 83418980840616371454885892) (lf 878307492533633076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 7600896314765679738910) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826967) (lf 114358739402766) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 1153051260133146692) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 7379382255796850196496) (lf 1302559) (lf 1302559)) (node (lf 105565801365676) (lf 927836087681400876) (lf 105565801365676) (lf 105565801365676)) (node (lf 876647) (lf 129753781469226) (lf 876647) (lf 876647)) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 837759150552727568) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 6346436649659320827928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120453701) (lf 122608164306980) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1044936279626416164) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 878294296917508126) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 864790088797028380) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223439) (lf 12617613324) (lf 6510223439) (lf 6510223439)) (node (lf 8523833403) (lf 1071960077219250224) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 1144013269854871604) (lf 2080579607) (lf 2080579607)) (node (lf 4228276263) (lf 9371900839435329765406) (lf 4228276263) (lf 4228276263)) (node (lf 14564368585) (lf 846766899831537684) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 417827) (lf 6862900443329807499280) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 7822320306140008218676) (lf 106115691405471) (lf 106115691405471)) (node (lf 1597603) (lf 134152364916786) (lf 1597603) (lf 1597603)) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 6862999522521609830416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 954865382027067450) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 129755123646526) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 878300893584719896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532859376786292748) (lf 7084387477402337886232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8560262138234951729288) (lf 6124949611188743929864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657385143260479568) (lf 846773498109362214) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 97316510998665) (lf 837761894164414504) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319405306755432466) (lf 113256140750876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 828755799320117260) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358985975) (lf 1153035865762168882) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 101715094446217) (lf 954868679756480547) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957843482) (lf 9371783751342576058408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056415) (lf 1098981673104474132) (lf 2056415) (lf 2056415)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 7822320286348798918672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 9371900865823608832078) (lf 1663171) (lf 1663171)) (node (lf 860233) (lf 6272640672762163413028) (lf 860233) (lf 860233))) (node (node (lf 1155085) (lf 107212987154460) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9371900836136794882072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611409) (lf 8560027915313891016712) (lf 15906611409) (lf 15906611409)) (node (lf 958565) (lf 8707664936990316838954) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 837764099630121004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 7379472335485979164702) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 680007) (lf 1062950676525318156) (lf 680007) (lf 680007)) (node (lf 3162371) (lf 140750240579646) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 116554675683395) (lf 10671579283) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 9371756731943835041836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 83569326391320) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912811079) (lf 12751364158) (lf 6912811079) (lf 6912811079)) (node (lf 16040960235) (lf 846773497975144484) (lf 16040960235) (lf 16040960235))) (node (node (lf 43431850270731) (lf 113262784528412) (lf 43431850270731) (lf 43431850270731)) (node (lf 855780697633505422) (lf 954855485616750620) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967751) (lf 8560226073697495678984) (lf 131405666967751) (lf 131405666967751)) (node (lf 206715971502168) (lf 1153019372953288752) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 117110136283283) (lf 900827139937992756) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 7379562407478526738462) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002143725928598) (lf 1098979473678565390) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375377) (lf 1153051262549065832) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613777367054) (lf 711647907975233552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592315) (lf 7084387492795500675124) (lf 4362592315) (lf 4362592315)) (node (lf 1990885) (lf 12349472816) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 878307490117713936) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772000427) (lf 7822176175558769311768) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 1004399485067329574) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 855787294299766820) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706439) (lf 864780749256523806) (lf 13892706439) (lf 13892706439)) (node (lf 11879686313) (lf 98962489376796) (lf 11879686313) (lf 11879686313)) (node (lf 53331750363153) (lf 134149814779916) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114816699) (lf 1153029268558086192) (lf 17114816699) (lf 17114816699))) (node (node (lf 253975) (lf 900827140340645946) (lf 253975) (lf 253975)) (node (lf 170427658059798) (lf 7084324435803647606824) (lf 170427658059798) (lf 170427658059798)) (node (lf 778333) (lf 6494019607249497178132) (lf 778333) (lf 778333)) (lf 3359007)) (node (node (lf 1466531) (lf 711647912404434960) (lf 1466531) (lf 1466531)) (node (lf 140200686117023) (lf 927840485727911988) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 13154844740) (lf 7047258149) (lf 7047258149)) (lf 3490133))))) (node (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 7379454313390888255504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 7379562422871689527354) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 2097336) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 89619862126608) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 936845485086998576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696983758) (lf 1098981674178215972) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854093) (lf 954852741804097566) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 102261024309276) (lf 12953460881) (lf 12953460881)) (node (lf 114912858284177) (lf 6567779557548658819084) (lf 114912858284177) (lf 114912858284177)) (node (lf 1711434936395595868) (lf 9003074054247129382960) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10671546515) (lf 954870335869190202) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 9371720700947792756776) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 8707655917696434176020) (lf 680011) (lf 680011)) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 6912548903) (lf 9371756716550672252944) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 900825485033406528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 127557308317776) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 878307490654584856) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884139) (lf 9371783742546483036184) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302214667) (lf 90169080578056) (lf 5302214667) (lf 5302214667)) (node (lf 7852679219) (lf 140750106181670) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674638247921714299016) (lf 954855485616750627) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089973376486105250) (lf 6346436652957855711262) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 134705007206549) (lf 1153014972490792972) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204578824383) (lf 17181409464) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972878684850667668) (lf 105564055797824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 7822320299542938452008) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 1153055654958497812) (lf 1663131) (lf 1663131)) (lf 3227955))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 9371900831738748370960) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295834821) (lf 950349691261059092) (lf 14295834821) (lf 14295834821)) (node (lf 128108474212521) (lf 1153012775078117412) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 80999653353768227677749252) (lf 98966985670684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637135) (lf 837756396002066460) (lf 11879637135) (lf 11879637135)) (node (lf 15906611341) (lf 1153012773199069192) (lf 15906611341) (lf 15906611341)) (node (lf 7852433461) (lf 882808892466692138) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 94568939520044) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 7084360459103108497438) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777863) (lf 140750105968652) (lf 1777863) (lf 1777863)) (node (lf 3293443) (lf 1099008064067895404) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 139651063988320) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 9371783753541599313964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089183) (lf 114360350015526) (lf 2089183) (lf 2089183)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 6862900447727854010392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893181639) (lf 16376291444) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 1153018272636338212) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365067) (lf 6442737692) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176328683662) (lf 864785690750451740) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 828743704692031500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 206715971502168) (lf 1098979475960266800) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 810731505810817156) (lf 954870335466537012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 7600959365160463040542) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 12349243412) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 999903581552459926) (lf 864770297587531792) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956063) (lf 9371783757939645825076) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 129754184122416) (lf 1892547) (lf 1892547)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 6641602564839673528336) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 9371810782835944980538) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 15570796648) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741897609229) (lf 6862999526919656341528) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 17181696184) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944145) (lf 1153035864822644772) (lf 7449944145) (lf 7449944145))) (node (node (lf 44533509398537) (lf 86867861594142) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751733905) (lf 105559559241756) (lf 106114751733905) (lf 106114751733905)) (node (lf 942163) (lf 8707601870102859120652) (lf 942163) (lf 942163)) (node (lf 1711434936395595868) (lf 1044936280565940274) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1261021641035644936) (lf 1144016568389754938) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532782744) (lf 810740298346299432) (lf 105565532782744) (lf 105565532782744)) (node (lf 614427) (lf 9002812830075578630164) (lf 614427) (lf 614427)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 1035920284480454790) (lf 837748701971038224) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1153027620231119024) (lf 954868680561950784) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 130857453863016) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 864774697781821464) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663115) (lf 114358336749576) (lf 1663115) (lf 1663115)) (node (lf 16443662515) (lf 6567833617236861780010) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812111379) (lf 92365419511843) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 7379454321087469649950) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 7010555458514021908492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9408965512754617893054) (lf 140750643200068) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9371900844932887904296) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 97867541135396) (lf 6510321749) (lf 6510321749)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 774702701744455704) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 14966669354) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 846770199440212004) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11610988683) (lf 102259078152220) (lf 11610988683) (lf 11610988683)) (node (lf 11476983951) (lf 954849988058529820) (lf 11476983951) (lf 11476983951)) (node (lf 1062970472298791052) (lf 1153018270757289992) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 134706416615604) (lf 1098981674580869162) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 837768491234181172) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9371756724247253647390) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728663) (lf 1153051256375050252) (lf 1728663) (lf 1728663)) (node (lf 3547567) (lf 1153049060707205182) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873654468620) (lf 6641512492847125954576) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557138605) (lf 864785692898099244) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457348696) (lf 12349423658) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 107212047613968) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 7822131139562495524888) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 1004393987374891044) (lf 13893165191) (lf 13893165191)) (node (lf 893035) (lf 1153019372147982372) (lf 893035) (lf 893035))) (node (node (lf 9731956871) (lf 139648916504604) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 94564442800156) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007723) (lf 936852088397889584) (lf 1007723) (lf 1007723))) (node (node (lf 954862087049461892) (lf 107214464090164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 7822347315643144585246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729161) (lf 6272631656766815633428) (lf 729161) (lf 729161)) (lf 3490073)) (node (node (lf 303139) (lf 1143993478645252112) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 864790090944610356) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 12349489202) (lf 1925283) (lf 1925283)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7822194185559232315408) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 9371846811632964010042) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 2097340) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 810731499300347928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 7822230218754297856024) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 17181409363) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726385) (lf 1153055656032239652) (lf 7315726385) (lf 7315726385))) (node (node (lf 79724190736521) (lf 810740302842593320) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717953587) (lf 109957605818396) (lf 7717953587) (lf 7717953587)) (node (lf 1990867) (lf 1153012773467504652) (lf 1990867) (lf 1990867)) (node (lf 1720444884831944766) (lf 855787295239290930) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1261056275853246472) (lf 900825483422752832) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11584834533905444192282) (lf 7600896320263237877800) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810635) (lf 1062950677062189076) (lf 1810635) (lf 1810635)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 7822284257551779889168) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 9371900862525073948744) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 17181802604) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 107212585041944) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 900803494800850968) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906463885) (lf 6125057697579801018376) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 8707655929791062081578) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 810742494416699427) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 778329) (lf 828760197366693900) (lf 778329) (lf 778329)) (node (lf 17249059008) (lf 140753864425588) (lf 17249059008) (lf 17249059008))) (node (node (lf 2080595987) (lf 1144027568137027662) (lf 2080595987) (lf 2080595987)) (node (lf 138001528610987) (lf 7600869300864496861228) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 114360215797796) (lf 6241820701) (lf 6241820701)) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 900803493189877784) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 1827000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 1153014974101405732) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988677) (lf 107215269134364) (lf 11610988677) (lf 11610988677)) (node (lf 16040583335) (lf 810740295393411100) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 1044938476770623496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114783987) (lf 1153051258388316202) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840616371656237060) (lf 900818886352863267) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 7822257243650597011486) (lf 103916265447573) (lf 103916265447573)) (node (lf 2023623) (lf 134149948997646) (lf 2023623) (lf 2023623)) (node (lf 3244301) (lf 1153049061915164752) (lf 3244301) (lf 3244301))) (node (node (lf 10551960965571011592206) (lf 7600743184681767469072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916332548268) (lf 954857685445673004) (lf 103916332548268) (lf 103916332548268)) (node (lf 106994141370981130044981282) (lf 134151828045866) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 878304191582781456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 6641584554839210524696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120453641) (lf 950367284521107492) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233580) (lf 1062950678135930916) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892722831) (lf 878300893987373086) (lf 13892722831) (lf 13892722831)) (node (lf 4362477609) (lf 900818886352863260) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 107761535320076) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266875) (lf 1098981674983522352) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910023) (lf 1144021519816441908) (lf 1677910023) (lf 1677910023)) (node (lf 4228276247) (lf 1144001175227203614) (lf 4228276247) (lf 4228276247)) (node (lf 14564368537) (lf 8707601874500905631764) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 1351843) (lf 7084261372214724771856) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 900818887963639860) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 17181327410) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 7379508356586416799760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 9371900854828492554298) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274535) (lf 130854635290686) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 837753097467224088) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532859376786243596) (lf 7379535382582227583000) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8560262142083443769480) (lf 6493884492663606050824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1657385143260479536) (lf 8560081975002093977638) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114908697043081) (lf 878304193193394216) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 1144027563506122780) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 846770197829599244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304358985967) (lf 1153051258925187122) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 119309428007061) (lf 954868685058244672) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104749883086422042) (lf 7379562412976084877352) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826971) (lf 140750106034196) (lf 1826971) (lf 1826971)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 900799096754339856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1144030862041153620) (lf 1613893) (lf 1613893)) (node (lf 860201) (lf 6494001601647080685604) (lf 860201) (lf 860201))) (node (node (lf 15944059559947) (lf 92369915805724) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488486540) (lf 1143997876692320280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832771213) (lf 1153011673687425032) (lf 14832771213) (lf 14832771213)) (node (lf 958549) (lf 103366442434602) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 837764093187670060) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 7822194193255813709854) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 581655) (lf 1098979473544347660) (lf 581655) (lf 581655)) (node (lf 3227907) (lf 140751448539216) (lf 3227907) (lf 3227907))) (node (node (lf 10671579275) (lf 116561319559252) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 7379535393577343860780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 17181212708) (lf 778319) (lf 778319)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 1143997876691763224) (lf 128104984289417) (lf 128104984289417)) (node (lf 6912860231) (lf 13154017348) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 7010555471708161441828) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789811215) (lf 116553869975580) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369638) (lf 92365419511836) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 1153051256106614792) (lf 131405666967695) (lf 131405666967695)) (node (lf 25233883240) (lf 103366442483760) (lf 25233883240) (lf 25233883240))) (node (node (lf 99516071190661) (lf 927848737702264884) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 7600923336363444011038) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 140749837549582) (lf 1777753) (lf 1777753)) (node (lf 3457297) (lf 1153055660595642472) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572064459407374) (lf 756683904920027152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 7379535397975390371892) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 12617908272) (lf 1876163) (lf 1876163)) (lf 3260741))) (node (node (node (lf 92919001325703) (lf 900827137522073616) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 756688306724732952) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 1044957720237375526) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735119) (lf 882808892064038948) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892837519) (lf 864777994370547742) (lf 13892837519) (lf 13892837519)) (node (lf 12953460909) (lf 1144013269854748700) (lf 12953460909) (lf 12953460909)) (node (lf 5436416017) (lf 17181016076) (lf 5436416017) (lf 5436416017)) (node (lf 16846315707) (lf 1153035865627951152) (lf 16846315707) (lf 16846315707))) (node (node (lf 188423) (lf 927848738104918074) (lf 188423) (lf 188423)) (node (lf 170428463366166) (lf 7379472340983537303592) (lf 170428463366166) (lf 170428463366166)) (node (lf 761939) (lf 846770198366470164) (lf 761939) (lf 761939)) (lf 3408159)) (node (node (lf 1351717) (lf 6346436645261274316816) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9371873829932193398836) (lf 12819325087) (lf 12819325087)) (node (lf 7852630117) (lf 13960151120) (lf 7852630117) (lf 7852630117)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p32213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ec2e78b7b205720641ee902aa0e32b5485e8b8521622e1c2de856b0b6642fc5bd85cf1026214c3ba8851036a1bc483850bf8b7a0ff42e486fd0382425c84c8fed03d205cc8378a752122051c5bc83c91f2142f656a90b1170e2df485d8b7b07aa0f742028e08a1772df42e48403038242ac7f681e90ab60e3c83780f3059627fc85cc2fb1bb942de1ee840ca16b172437e84032156156c39d8728a16342c485a8b84a0e30734385813f0d6e1afc83850b58b82172448989150ad616cc2e788111032205442f881b10862174423876d21660f6c1f58b7b0382425c7f681e902e6153c0c4818714ea03cc07c90911ef206544ff8021027e052435b807117062dfc2278530a16717043758716a16317245be83e521062dec0e090b107fe079a858c183071e0ffc6fd50af87ca170482bc56b0b66415a856c5c903820fd407981e8a15717242018f828a5f058c29750a98ade429e31e86e48b9715a427d85caa14b03d47cb50a381620082850c147039906460388190a13f0fe4215509d87d61c5a84dc60f0439425e2e49096a10f1bac8438f70a133154c2ad909787ea3e0a84ac0f71f2d424e42f885d2045407e2d9901e8f0f407c0ba881d03b21f643c347b990861ee2848c5b30ada407c847c193211b2054845c8430ed942263e6903790be40da843cf8d204140ae815840ca10b214c428870ca1071bd480e50818f9a1f5442f881b0efa20640ec85850b9d41fe7fb81d8a03b0f9480e90229fe73fcc42e507d8b920ffc7c1507b8b920ffc7f650798b8e0ff40f385a90e5140f681e877ca0ef1bec37c85f6a0eb145c37c86b4a0e7217c3be8f84a0e341ac5c1506f8b8e1bf4201872ea0db03d4272506b8a2616ec29750698a2614ba295c4470a55419e0be9016a0cb182433b506389461342830c0bd039d417e0e780bd02454176289852aa0b7206c40c5059826e0c9282bd02f0b9d41560bc8192a0a706d40e65051839a3fbe7ff876a814306c40ba8fef03b1027e04f80050141413e3be885f209b1f34207464d8c4a1824326504b8b8e037c5c084010d0a1cba824c6810bed411e18a8f1aa08b1a0434185f6a0870524803c50d200d4106378870a9e2f0c5478b503f8b8240ea81ec85f102140de2e09036a077173c81cc81110be40de42e8716a06b206c3bc81cca06706fc07381e4a0630c540d647f98ace14343fc47bd8fb21ef2817c40d205b2064815c81b0fa940a6408902790be2172812c6eb204717041f28716a04317041f78716a03f15b42e7501d90ba217c3e6840ca03706ec37885c302fa0c541f4839b0f82214c3bf81d8a033214c42850178b860f7c0dd81d8a02b21543fd8522a027204c7b950118ffa206c42c870a8ff7210c3fd500f8a1a15842918fa11ee54036428885310c11fe629181930ff2214c3b5500b8b821bac7f8885110a6218438b500988021ca2803c5230ff6210c3bb81cca00b1c2c2e787f78fee2142801c6b70e151e1640d8784a0030c546f74fff90a61dd27fec6e11ff7206440d88469ff30f8c7c28ff7881a3fd63be8ff390be1f327f8c6eb0e153fbe0e6877d10be1dca7f6c1831f053fae0df81e6840b00d41024fe98b76111c29647918ae60652319c0770f22212c3a846318c6618c42ae406583f218cc0324fe78bd617bc09d832a9fcb211c7f1c81b0edd3f8613c83d88c2f185c29486d49fbf198c05782a9050902de05b85aa9fbb185c3674fdb814e09d23c6c76710521e32222c43308893f667dd87889faf07f41a386af06513f5625b84c70b553f4e01f816688d711ac0104f6983fa3da27e8c5750ab93f3e304864a9f9b182c325406580ca08ba7e5c1c51f93070c010473d8e7a000a7e3c1c307813f1630a8676898707dc0228361044512d626184b50b553f0e3b187a390961e8a3b8c1950e9f1d3c3b847db83ee0104158821a8f331e6442587da9f83212c3c84fbf83ee012430d8220904f1894325474b8f3e13862eb874b104d018621d806109c218b42384fbd8cae09ca3d4c65f0cc216aa3aac6af0d9d09c6052828b04e11d163a287a88e733eec3aa47258e4a1ce27ddc84b0f311e963c98597909a1e92269c5bb09911336269859709991d6640787589f731abc1954fb783ee012430d821e8f1720ec3c548238c0600c410440b98cd202e414247418e82208c2eb405583e601541144fb590be1df27d9c60d0c913ec6028861f04513ebe13582630c1e19227d6c0b90b553eae30586cc9f53210442187d0908b18f431f8b2e8fd7211441987ea8ca718f45a446518ca617643284cbd847608cc65e4fa79f1607b4250c1bf0041126e250854709353e962bc81a89f4715e40d54fa190263e7e42987f89f3b1dd43fbc85310251d363a687f69f37101460f4f99870a058c0d44f978b8a119c255850309c93e5613c82fd05c53e4e37e872a9f230b541e14f8f8e2e3e363c2881b10cd06b60da839a834706b42a581a2877f0eac05b8284877b0efc2d483bc9f17061c0de81ec9f13083c32382649f0f182c3244f858b8606c47bb4f838382079a7c0c3dd1eff0c541bd4f7d8aae152404a849c9ef70c5419e4f798ae61b827bbc3e31ee13dd60d281a7011e0e227b9c5bd0ac216bc2e74f7182fa07627b7c5bd0a0215b42e94f6d8ada172a058c0ad016216aa7b5c5ef0bb601141114f69826e0ca27b3c1ef0409) (ReplayFast.packedGroup 6 0x5f40ecc5c303b1464e2b685cd8b7a173209cc3470d5e04e4194452b8aea16ec29551918306079a38cc5c10e313dde2e18f76a28715e48a14feb8b923faa82cc1fd20b13ee60fe8fb89f27171c7c9422383ee088a110c1f70441115e21c84568d6b145c35a43bf83f60efa09ec519027908760fb821c843f07dc10f421b83ee086a117c1f9045d14ce28985328a5b144c29645318a2614c2272c5c509c911c621d8470850b07ec14244e78b8a139a271c5c509c513a62e284e889d71714275472f8b8e1cba395c5c70e550cae0fe832a865b07f4196432983fa0ca2192c1fd06490c9e0fe832683d717240f541e58b9207920f3c5c903cd07a62e481e88e53171c394472d8b8e1cb283ac6d720e93f7e0fd8fde817307ec05c4f8b8b923e2a8c7c181034907b62e481eca31b075c2c784d6a25b119c283849e979713d489680f71795462e0bc8f6d8ada16f40ca908d1ed91dc63b8881ca3133fdc3705187806e025a8c2c5e50c95460e0bc837ea3031714233855ca013171c804517f866e39c28bec1a70356056c85f50338b9240ca80ac6c7202945ee17c86a2a2f316e48295177836227fa80ac50d0b7240528bac7fd10b12cee59d813f22e706c40e651718dd616e438550058b7a401280ac70b029e40528b7c5c70dfa402280fc5bd203d1b8e86086e281cf039c076c0ed0041433e2b985b9219d45b62b99120a25716e4895516b8b72137c5e788198ad618fc40c85cf8b7a173a8b4c5bd1ffa173a8b3c559093d45963789066a1fb05d487e51638ae601d432191618ede06528afc6eb0b721b04370883f10a3214c428870aa2bb20fc36e515b8ae61b928acc5c302ea07628abc5b70292414a8aac4ef2261446631f82f72231454e27d86a2a13707dc84d440987ba10228a8c13f20d1453e42188410dc9453628284c88fd3210c3f4514ba11a063a8a4c7d10819451e40e90530ef71f643bd51458b6e05240c78fef20a5450e0c18091034945060d88f70a27f1b9481b883ca27b16f437a85cf212620423d3c83b0f4d44ee2de901f1022217642f885d12271bd448951098b661bd40da83ed207f40fc29d8f8ea073170481c85caa0631bd41f59030a0c71a7426a866d20c541b62e484670a0e41b240cd109103144e60698020a26f15ac2d990ba8a431434290510b830617241ed80f303d51db6885876c8ff3051c2db86c50ff144d62db81490ff144ce7ff87ce8edf44243b7513188b61212897c6a51082210c41750078b6e401a896c4fb09ea2f247cb8bcaa257053c80351298f720dfa3a3c003101e1d1a893c5b303621e1e2e18786a24b05d40c950738b8641c48398810a24701bc0ca4f718b860fbc7b847759026214c3ba81cea243190c372511f827e02f40e5511d8932446e2ac81a4a2331b9488bc8412217210c88547fd90361ff23b0c7d90ec11fc642f87f0832f00dc06c418f832e14ec0c751158b22160c0e651138a1a15940a786c50b6e148a295c5130a553fa62898fe8a223190c2b7807308b613cc242510f8fae104a881d103082544361f2840c906320cc418510b8fa2104a7f6c4030b8e3fb2884c81b108e1b927c1c5c91f0529d62b38a74a20f060c2e481e50356069c0738159217d441640c881b0faa104a881c6e5048a0652880c56b21ff18fc37250fd8de243ba87dc149039941fe2e1907e8a5f144c29750f9820a073a86fcff1202f1b847fad0df10a10f7e1ef8175081a3fd480b50f786223be287ad0190f9d43ce2dc8147214243c67f78192a1df0fb47c7c5c11f1d3f962b98fe4a1db430437050eb8dd6439a867c50d0292433a874c16502ba0082873c6c120cd43960da90a0a1c712ac2d5503b8b7a16c4375903a9fcb064c7f286e0a1c3053c2db86c5200d437e429883ea1bb1de440d8858a1b71bc486cc6c10e153e3e7c781d8a1af194470750d58aee069a869c5990b360f02868c50d219f1afc29150cd8b7215cc35f9042a1970d5c1c84ff39fe6103a864c13f0399431e2bb906aa18b02447d150c38d121c1a860cf9f107d42fe04180790041421e3789010a0cf16f42b585b120091ede1bd839b0f6e1f0642987c08f6b217c3da50578d022e12825c3e907f638827fbd02710792e1e22d880190be20042a04b858dae1b642fb4b8387c63fdc8334b81a05a10425bfc59120412df631e8e008faf1f643eb4b7b90ca1fd641987f496f301c40ca4b278d6e0db256ac5bd20ad1df617d841289bf2b5426f8b270efa2e142af85c30b66173c40c881b108e1b94370863d0d7e2dfc2ba8b8294eb05240c9477d8efa2e124ffc5c307de421a3becad51ff22df40be81b10b8615ac2d985cf1022217c3be8f7103ae0fbc1f480db170e2dec2e386fd14ea27fc82580df0aae2e0434284ab09d529d62b585b30b9e206440d88470dc22de435b86bf14ea2e0c84890bd827e41aa5bcc6e50dc218f435f86c116fe2e0c5bc809102c642c61c181a2a13b1b0437050718ad616cc2e744df95aa41c426f8b84922b05e42db81490d7e1fe2489c5c12139137e2af854b0a92150c2e48913122a16f42d990b1212e2dec0da90bb170e0ff40f381eb1fd6166c2d385a9037a173c39788130de2214c3ba8851039a073c385870d027e02f435b86bf0cda2e0c2998575099e114c26f802101da142a85dc5bd0dea0fac81d50b18b6616f45be90af170e)) (q (ReplayFast.packedGroup 6 0x3e3438c526f8d8e4102936c3fb0d0a1cb2935cfb523f549a62ad81eca4cf0fa40dd88111f6a4652932c1bb07d24562931c61524c3010411146458c8a191c2fb525f8456098a92ed2591ee5496e4048f78a4b33fec7bc4ffd9ffa3dca92bc06f1ed9495637e83c08b1f037c2c784d8a4a70a0c1e1525181be075a925c815211620443da81790326065409f80692495493e1818428a3f306ec8fc524d9ee620544049090a4970db41359249862608941be51db8d823de28c5c17923b51f2e037918a8f1f1f2c3c7524783620762922c6d11e9943be0be90ee8dc71b8c28f52438de21f82920c6e30a4548fe363814f1b3948f636e923b8fce211a8b5d16b03ad1b9e2b786e6a473182c7c392378bca1b3a91ac17d03ad1f1e1cd87c710b548ce25784d0a4633e742e7522fa0b6173a5e7c6ad0d9d02ae05580d897931bf43974bb588ce138a59dd03310812b9e40486e0890b121459d8bcf179204fc0b18ae7176a16c42b586c10b9e48ae40991a99ffe40648d44bc9979e16c42428b3b0aee15ac2e78815101248ac5e4863d245b41ac35b86dca457121459d85771fd148a682d85d0a44f15242ad81a4a44b156c0d3522381e2008222bc4570c26133a910c1ed243f03e407d8020a43b205490dc8090db9195632a87e0a43340f42e65217811e068a90ac66d09a1484e04781aa979b151c2ac81a896772f3c59d8bc909f62f342b085af0b9a484640a920f901246e2906c6790e59482e2ad81aaa413060c0d5516b8a7e135a59dc4850af22f3c5e685af0ac22b9c8b580950b9e204c7ff8f9f22262ed41c281ab0346060c59d520785a20a041318211004148162848499024e112c901c0cd004147ee1f481bb232945f634284e28b1f163c0eb508f8cf21cba5e5d08d1f792a1603891ba9427155c2754485950a2b9c5e58a13179e14047de881521161fa44049203179a15b42dd917d179201c431e84850a7e47ec847517d950a2b9c5e78fbd102a20249018bcd22fa14aa901ca8515ce2f2c5098bcf0a023ef4900c815211647fe0bc8a74a3fb3e7c86851fb8dba04fc8e251f987da45628fbd1750e0d2dee26a8b7b0e291fce84587f2a3eb156c0f351f38b6a052c3638522a38b15c435b8533087e471424151f1817a13428f7c6eb23c947b60088166a3d710148f4c6fd0e51479e3fa8782a3cb19fc38a51e38c6e12728e6c0712399478601f80d8a3bf163438a51dd85020f0a7b8c08d089e12625bfcfb5204e2dfc7b851db8d8a052c7f251d990c240648c651d78ae6457a8eac6eb0b721afc80890cea3a71bac38a51d1a0423fdc7bc47e38a1a127c24d8459087e1f8c7cf851ea39f01c42b891cd8c7a1dbe3b791baa39707040f651c9802e059a421c60b1f0e179436647f38f021fcc42151c78e7a1e228e2c53f0329470e0078098a38319b435051bf8dea1c5a8a8c6b722a146f625784caa37705e40ca51b98d7e1b9a8dbc2d90e5d46d63088676a36705d40d881d6a36316bc35f8f731f42147a8cfc5b30b9e06c44088fb503ad2f2e5e78bcb233d46be8138714906b1ed47bf474d89aa1a743a68834a11f2a142b6908ea33f2a145e7919f201e20542b6850920862f228d6c187004146ae2d384eaa353445438546d5860a048a368c6d50bba1b428d3c6bf0b6a46968768522a347163c26b51a18bfa3d9a8cfc73b1c5546762d786bf0b9a3e84291519b830e04f23f2c747100d19ee33d87e5100d466623c8800a32720248ad518d8b7241028bec6b71ef143f639e8762a143199414250918d7e3de2840c0490c36088a838cffb0ba51b9e31e86e6a0c720442e950439012429a807c5730ba53f6e7ff88209f7b16cc8c94fa79f4e03227d8c4ab09c93e9e39f87569f3300e401e852c997b1adc42fc13f0a61214e0228530909b1adc3368706909716fc83148438b7e4632420c57722f920ee2de9090907316f484040a18b86028241bc5b7208520ce2e48fa6905306ec87e48258b5e403a411c56b217520862dc90a0840b181c102481f8b7a41c240dc1f11fb518063008444901f08e465e4271847a3ec20f9c1f304e120360f98fbc901707bc41147d98aee3e620edc5c303b5174e2de85d2863b07d418e422983e208a213ac1f304e909de0f9827684e707cc139444188661102221c433088508260f7820889af16fc26b45238a1a148a28fc50d0a3d17462de85d08e2f170438b41df8b86077a0ebc5c303ad07762e181dc8e2b170438a471b8b821c6a26dc5bf09b513562df84d489b316fc26c420783de081a101c1ef04051f1e3ec87c68f671f643d945939036164a3f3c81b0fcd1de640d87788fdb206c3f6473f90761cfa3b2c83b0ec9201642688048fbb21343ee475f90661d7a354c8430d51150642185409013210c42047af90861eba3f7c8530fdd1eb642987ac8f43214c3d0480390be20223f0c85f10051efe42f87be8f971f2c3f047e5901e1f923adc80f0eb51d4e40787528ecf20a43b345d79096175a232c84b08c91cf6425873c8d5320e43544809906e1aa22ebc81f0bad201e41285d6900b20842eb4593901a164a401c8090b251fbe40585928a8320142a047e7900e15023f1c8030a8112a63f784a888cb1f8c23247e58fce11923a4c7e508c9000e3a480028e871d0c001473f8e7e000a877c6f5037643ba2e5c5bd0b95465e30586cea32b) (ReplayFast.packedGroup 6 0x402414182790cee1844304852b17ee18f47075009877a0f0c09d83290bba17ac33b80d505713ff61f78e088e9f3ff43a7884907020e1c54c857300061b8437286b70c7a14ac5fb4ffd870228941c38a9902f215cc0c9813f07023ff46028bcb060625bc4b58003085a38846438b4d07d22f947c986fd20120f2c340854917762e143388e370c2241aa7fecbcb070225bc4b58ffd0005415e1f7927122813fde37586e11fee1c527fece2107de2d34643c76301cd2f2e1c083f907f60fcc5a68c0521de2f9253ac8050a15201e27484e70ab2169c0f648058aea3fa23f7c54920d11d8e18783f901e64c640f487630a96166c021c03f008614b2073d31101ce128698881eb03d206242504763a6224c64079818903d2048c0df808500411d265c2872c8e0b03a4077802080f7021403d80208d2b010496e4003a1c20e040018ffd1802245457e45c1979629d2253d077025f1ca482b872a8007000c9268ffc80073ff42b685b10b9e3ff41c090e102f225944b0856d0b7a204440a87b51012422c8538f790dca2fd435c86bd0c7206540c9812f0b1a128c2c3880108b2014c2e08c0300062fec281917c8007014c012817912ca258425284a7100a138400187930fdd04be1c090e11ffa15b44b0896502f2204440988151012429c7bc86b90d7a1b9431c908b20322fd40ca8193004a3ffc3f887b50b6216f4118934b0bae201c40287510ec61e4c34a880100a61d2403b84f5025e42142c887050fdf04c49a6470582aa1d1c05f81ce825f1c1434487ef09b204bc06e87468d2b0e0487085890a7a1c3433886890d2a1a5c5dc84d506122fec2818c86a69b09c41be534ba03216c4377866f0e194d262b685ce9ffb0e04870838715322a5c24a86bf1ff94d1e2e5850109ea2a4c4e790a515294d160e081e8a687152c2ac849ca683142424d533f9ef23fec80f40f188de03c427252d7882a4b5a99ecdf11ad20cc46d9533b82fa4ae648987bd25714ce616a81eca66f244c5ba50e1870e125487093358d8245a62d89168a66737c42108df6a62306f40c381e6a5cf1b1c41252cd8f1e11028cdc1bd2335462e0c39096a1e31b847fa8710a1c343841c38a5d21c2462c59050e1a59a0e1c24a90f1036205f487990e115754b362d98387092a1b048b450f1870243c421086d1254f1b0470a50e582f24392878c38721e24c4424a9333254e0fd45388a6f0b664b32953d2e7254e2af2973c4950d8a444c0a787ff25ce1ecc7bd533387fa0fdc5378a6725fb1b1495dd113029e4aea878c381070e4bf498d90f0a65f204c80f50f1a1e24c3c997533182f219ea872c1470b664392997c495265d4a9e8188aa2a1e3125436890f10dfa1ca484c8b73254e29ba878d331028e1b046b550e5a1e24392998c49515762a8c2d992b2a65f457c55e532d8d6e3f92995c27907794ca60be91fb03ae2a3c06f8f930d0a2a52993c5a50e554c9633f8718a647070c19453218d660ca28d6c18923594c7e07981e8a06340c43e08861122546962b291a4a63b16dc966c14f25994c6e0a785b70aca1b048d24b8782fa2e1a98cc3f9262f03cc0f553158a92152c83c523ba4761b92989c3fd0e514c4697e930f828e35b2952c57325494c361fc81eaa61716fc5c350ed8d7e43b2984c1091bd94c1e31e8bf8a60b18f4719530387964b12542c57315094c062b9806923754bfe07f81e8a1db43b428f52fd870e0e040b552fb8d8245922c9c59310b14be62da86bf2023404429152f7850a0b5437d872ea3e73d6c78e83331d1d1d5e3c58756a10f159c2da86c7210e47ca95dd2bb1ef54ace36092b2a5eb16c441152f38d821afc60052eda5da4bd49798eb2a5eb0a2414a8d1ea5e70a3c69652ed9cba4bb472752f185120a5c76652ef85223bca976c28b1a15349614482951a494bae02292e98c32088a24ac56b09294b9e55292db15454b967fb86e4892b15942b98aba89171254245855ca5c718a4313855ca5c316bc29152c9a592385296fd0130b994b7630a82b504454b6e2d791a4a5b305e47bf52d78836385a96ad1751fe1474637586c123a1462636086eb23121c5a969d05b0b994b4637092cf9ff61732966c6bf23494b2e2b992a6a59337c41998db2a58f16142c18f8ea58b0fcc961c27907854b0613c82b8a57f0c2416047bd8f7a21a28d3c565234d4af60bc8fe4a5771ff43d852b987d63dfa95bc54b03cd4ad67fb8912a567405c86d52b1a312244a956d2ad107e4abe35f85650dc14ab680c86bf2319354e0da8ce38b72073a652cce3194a042c6a952ab8a021742954c5b30ad648c28b9c5b322e520e61f1817d10721032953c5b10d82496692c85cea54b422c8dd52a3828e064a81bc6eb07da46348068716a02740dc4084fa19f42444a0b8cfff202505ae0b8800902d54a860a4883aa53f03fc7cb529d82f220ea942c5b7250a3dca94dc6bf0e1506ce0d98746a533463433ed0190efd19ee0a3883a8b83170481388010e2a19fc33e867aa52f010406c5295816a0082254c74109514a4e1878428a52312ac07f84eaa51f13840358002a51b0c0c9255201a4023dca945c6eb20293f163318fc4a51345e4943cf9d203d4a164098fff22e54a0e19085f6a5031adc92d527f96fe204293ec7b50ed149ee21e85aaa4f31afc83352778c321b3293ad2670b9d49ce2d785cca4e3))) (q (q (ReplayFast.packedGroup 6 0xa247784d439d06350c14a8ef0a6bf18fc26f535d807202729adc373026e0cb296bd35b25ae347c1488d0aa5af0a4c96b535b9a8a3a141478ecca6b300140088168a49f0e049275357846e08ec72e529387024a4a9aac63d13614d4e0e385aaa6a3185410f534d87020c242145347936213c44da4ed1872a3b42984c76110394c1e183842ca5bb186410e47b38d8a1eca96bc29b1c9d4b3e001838ca1cb03bc1c650ada432075a83cc3e91df53a4e05891e09ccb06d489547b3a226053c3ff87b3067d395672a8e93051a399281ac3331b4d3b6e7338d1105323a5275ed2cf0dc939b6044807f0041396611e8e3e84a7094c10d47b1867a40d43d84e4b9c96396476d82891cd9396614682911cb13abe00b816e9c973af475782971c9541262b590e4a08702c402180d89a5341740b74d1b9e26362c19b8e689a0f346c68382891a51346e147828b1cb1338e68d8eaf052a392a340c6150439189e01f816e83a7002c0068b84839307242c281d28977189c36d4465892e098424c40ef89760e1c1c0846514ca03bc00185b10ad64d343404c878b6231462b585ce8d034d1c2e644658d0203bc001838108ca278c32989728ec70ff4073473d8b7614ca340c0ef203e205423283810d0215b4001873d0aea410c50f473d81de05e441d813f267e1adc83580028d0303bc25d800307021a042b6901f102a422c0bc819500e23fa45a4468181de4cfc35b8179107604fc00186810a9641aa340c381000603bc2b6901f102a422c0bc819500e24cfc35b883b027e204c7ff868120d2166c96b81e68d03425c2d985490aea2f7c0da882319c62fe40859079084210946ef46538ada13f403885d3211a46ea232c17908c911e6022853288cb03bc2b684bb00060e042328ac5203e205440486e50ca615d42dd900888cb11940778003070e0e041fe93112632152c3b186810e7a11e25ffc045009214b23b1c46507fa166c98f473d801a1d8a340c5e1001617cc0b386cf20d111e698880e702ce10e446485330d6e4cfa232c30f01de15b425d8003070208c4340873d08ca46ec8458815203e11e239ec179239a20ec845847997fe2b12232c1030ada11945628bff10121b94232856d08f215fc2e78811204e1cf25ffc863122642b4579447982f215b42de854108f225ce7f48af688cb00940bc856d0b7a407c4088815204e2024372873d0a8210d430e805308f201dc3a891ef08c91cf62c487150d223142340c17901de15b425d85bd00060e045a7897712e62bfc80f88151012422c37281950d021504634841b190d1a0623c8fe917f112ee0778003070208c42b584bb02fa16c43409049258e173c40888151f6a202484586e5239a065431b802506062bfc0d8814103ae4b749838103009e01a44b8897508e615d4896807717fe1cf43a852dda612289a824c68101de0e1c1c092c715351a061c08387209203bc2d884bb0ad6000c2e79071102220545498fb5101247ec3728a8f0c6e0fdc34081b114a11a068fd8a8f0dfa1ca42ab8f930aea227444c871325ba273c3408093170a113424e504981de16c40be84bb0ad616f4001851b0702173c40888151f6a1ed484591fb03ea47340ca858b07b64d4480485990e5612ec001851b01de16f42b5817d0b62173c40a908b032a20447da87b503ea47342c583db070247ec9a89009060641229a8c5490aea1ca437e934fa0e22f7a824c0030a3603bc2de856b02fa16c42e78815211606544088fb50f6a07d48e6858b07b604fc40486e50c6e1b8435c86bd0d6e12ec2cc87290a921b5c36c853108724d3c0fb861b20914d3e034802523f605f41188267044a0df4098831d0f461e241038dbea58f05f42b583ef258e4d2e93f85ce8b1700948ac81dd0b1606c40dc81b7009e15040aa843521f91cf6070873c8977109421080ef00060e049a78ddf1fd24d2c838817d0ad616c42e788151012422c7bc91cd032a1adc09f806915ee16ec0d8853303ae036c0848a1f025612ec09150099012422c80450718ad613ec83890a69fd315d42958fe90d6e4af609f92bc83eb07c40fa837c84e73eec139534f81de15ac0018387070216c42e7934d902a202437090a90d6e14ac549534b8ad61e047da880910221b9434d85d2a653161c26a52dda6522a6a962c58709ad49c63428f92a39b15cc0c950098ae640247bc517d83d6169c2ac84eaa0ef20248545009a2a2064a14ec0c505e619c414e4ffd8d5e384e30886ce9797417483b906881df000c1c3838101de2f2c54c81790ae62bf4709813f239a20145fb4e138b72064c3b58fff22f2074c5f280c507962eea5e5c0ef17960e041818ddf1c2640248c581c3169a3ff460286fd258a0bcc5dd50098702000c1c38a9906062f2c0778e132012377c1798bbb04f20ef43a78fd721c1384e5e58e0907020c0c6ef8be507d22d3498883251be20dd41ca8dc51ba2093c1688e0f0d22384a870d06920ba04dc83bc04702cd40262b98575239a2fda3a7c5990b360f0a077cbcb070225bc4b58003144a321c5a6874f084203bc5f28fc987d23822077c3810e9e0c0c512842101de19b43388bbb04f2035415f40ef87020c0c5e5800312d625bc5128c87169a1d3c2108ffd180a1bf480482571c221a54096812301de03a483b92c5041a3f2283bc6150cee17ac7b585bb09721b3c29950099c22) (ReplayFast.packedGroup 6 0xdec1bf86a702621e92319c1f100a218ca3d2c31d0f4a07c2a34c7cf0b2242122cbc7930b2e0c72a33c73b0e5151962f094638be61b3aa30c041281948de2ec92368f8f1f1c820545f8bbe17c436746318c6208ba36dc5e70be21b6c8c7545d8bbe179c324545b8d7e300a2f4c5e10bd2192aa2cc5e10bd207e40fb864904c9515e31f8e32a8ab409c38c545385da3c12a28c6f507da44faa27c5db0bc6192aa26c0450441512e31f806f18dd5126049826aa88f0114911544584160dca9add35b06d5510e1fd8730a883176c2ee8702a87f04dc19552e58e2e18fc972543d817216aaa1dc663050950e61f483ef184150de10582b8a86b01bc31f876ea867082c95f4cb98c7e32e2a18c137068a0ca2a17c137078150b62b290d0a857000ca14c303084d509e30a8220a84b176c2f586ce89af037c26b54238bb617ac3665421944a0be45c7541f9c7237b43488e32a83b15142d5541b8b8e02e405785ab0df60a12a0cc6110c2614caa0bc2ff084d490e2e19242a82b15942b78c34a827406c5cd52238c2a088a075c0eb2445504607b812884ff09fc1e1540f8cda0afaa06c6190441502e8b18b6aa4b7496c42a540990121ee47bc837b280f1adc189836c88df11bc275540584f20b8a7e8c5c508ce3f42a01c27905bd50061fb8f92a7ff1fdc82053f1a7e2213a9fec2891b7d46fe1f691bea7f70fdc8f453f981ea07a29fbc0db09d54fd637592dea7e7186436753f1a04e42ca7d6c5c70dfa3eb41e153ef85fe10a2946c63725194fb60fb8368a7d703bc13553e98ae6065437280690c6e09aa9f3c21306e54f96892908d26914f8e7cc81a4a7c33fd436f53df881a41fc3e78591203243629eec2f705de137a897d12f0dc94f6e822872ea7b30bdc17884dea7af0bbc20953b587c23fcc9da4c6f8ae631ba912c6c10d7e2fb28c7c43b0a2a1572783c0cb01a2008276ac57702b6463a371c5650dc53ae618f8ef69cab395475c829705123b5275ccf0705223ae277bc18102793bb62a4922480cf06140334d859dda3bdc28e8d84a237151c88d539b81224e9c9cd516f8e7645ba9eac8610f820e6a9e9c8e111ca0082660c63d19814f460b193cca79f1b0480552438376490a1ccc56507314f361c29216a7970dcc1b486af06594f260c2808103494f1e04a838503454f161ff934496f719fc5bd53c385e2102a9e0c6d706514efe35f900a89d303dc34284e8a77b17a40fc81fb0bde1a1c16f4a7b8c7e18f453d53bb8b664d2a97bc0b525ed4a8e0bc92a2a77315cc891534d8ad2429a3b7c5730edd358e1c08d62a5df0f3c9a651b1830e07927b8c28925dd200e2ba8f708d5315848d846018ae646ea287c50f1005094e28786a8840b00ec12941ef83de0812017c02f0c014ede0c19096a5d70d9c97553b58dea0f8438b53b386260e7c13782bf06920af2942c14f25094ec62e584fb102e20c43524fd18a263f4226ac4ef08b613529d7c1c103c94eb60c181ab206642fa9d0c4390876179c2ef857527414eae1f98426a7531b0435f8966a74f179c2ef864aa0231b1c80852d3a5a6216297cc56125f14e961c18426a7470f6c21353a1892e1264049864aa73f1afc7af539d879e10c2730c3fb085d39162848e60999b10e42f885df0aee14b482e81630d9d33168ba870887331afc1cc4cb7812a4e6a454c63d1151203e65b8ccd101e391411f8cc4a73710e421d857909394ad61da85aaa3ef3a7c76182971d613a7e14482911dc9398621c843b1acb02442bc84989a7b34ac69e828d1a39333665b8ccd1cc208d474f4d6384160c2413648379aca0ccc6b143998b6a47dc2914351879a09e415d835107790e5e1cc8591072d1c462b388368d430bcc35047098e12160c38846a18ce21a828cec56b233949fe1f49126a46b037c91a4c95a4fe1742642c5830b221e1a640c573256a1b9263acc8518ea3202648c3f31fbd31266248c950a3a3242138c6bf174107c60f88270a733047c06c539783f60a142f6802098eb0a2463a4c939926321414b8c74a6a301049a84c4f9896314c1448c4ea72b010410f4c659896319414b8c52a7231a9c18e4c4398864e4463a539384820a5426f5391852a32123b2c7650f354e3e0dd9158a71b183c12d8c7d8076087a128c25118f94e2e1f18ac2a713167c2ce92c2a70f0d14834537da6fa0b729c1cb0507d62c8a9c0c62f045d4586315822e991306d48664c7fa7064e045b24c7d8c5631e602e822e98e3195c13a4c6f82ea4582387c70f18e231bc1208c7e98e308ec1198c788e1f31c4644823718f919667c6871a8b27196432d85930e1d4e161c084268eaf1d5c063538387de0fac5a8462180a218829c0c3e9181d4dfe0538274a6fb18bc34342738cae09cc3c446218c4208a29bdc6730bed072e0d885b303954de62e885d30b0214e426b52738ac249ca9bbc5b10dd6404e80985d0a6eb1dd42e85373804e3d9a9b8c02d1ecd4c7e1fc931ea6df116c27784d6a6db13d426c536b860e109a059c135016600829b4c5690ba5486e2b7863d24354d9e2bb808302c206929b2c5b3205e173a71acd2d1cba0a6c7794e2f8c7e18f45d44de99c6a37a434b8e2ea6c718f446d53618016006406c4e598c7e2e9a660c63f15b532e631e8b8a996f32e4120823b048a32da65cccb9048608dc6604cb99cb232e2765cecb1d06)) (q (ReplayFast.packedGroup 6 0x3e5a274c46709d11aa60fe81fb0779154628494a488eb1fac85441d7817a072a0c9c1510b86154428686bf0aca064c39d81d702fa11d42828509185a309c22d863d247911d62b286bf0b6a14343548c270c7a1b74371883d100211d471546a98aca1afc2da80910af21f8a0ebc1930e76075c0d885510aca1afc2da851b02a23dcc3548e3b102610fc3688fff1f3e406483090d1027e4f34384866d099a1424a2b47e38fc618dc36e94bf107e04fc8fe41d7832615442b285b502a2075c4258b0b2422172a425c6bf012243b20c9c151032629542a885650d7e2abc39d9499263a45944098a91153a406470b8709079a19c4242455182a2170c4258551185e15aca4c8811102a202439d8c69173e309427d8e2b0a0a2e1c6154b9f985e15ac28480910af238ac27a8c2b225a2b9e31b86e48aa305442e185bb0aee333439d8551269a16e4573856f173e4c145f786c102fa1b8431e90f1107e19b43389019090a1c2c06a85892476116ca3a8c2ca60b15bc0a8948f28c638ec91c9304a8c752644088fb5036216ec35b86c120ba254c22893bb232a2fc41ed86fd025d2e7e39d93d129b92b9e6138b9f0ad64f44a4c8be9102a1b045735457a9ba2e7e3289457173d4d362a8815103ae15ac2d89463102a20249a68b0a8aa314242a854638b9a172c276855116154d06404856f0db91546402816102c614ac9a085510c16518aa4fc0f11f9515462bb85bb0a2620142238091293e056c24c855108d602c425794c89097064c0a88aad03260544a758aa90ade16ec5578a550b6206c4a4c88111026205440b8fb50fe2409c7ff87e91062418439d94dd0c7a13ec7198e2b0a0a2aac22d91ef226212045588069087e212c33c8305024637b406d868d03b638dc1ed946b0db21cb2a75c19302a2201409f8aaf14aa15aca4c94e990263ffc8b954bfa23652fc24c54e785c6539602f822ea9c7184c308905ca9c31b0471d54db807e05a2965c06922613fbe180812288ef45e47f791248327064c0ba81510b861cec63484770a0a14246168c2708b618f43b7c573247511de0c981d703621cec0a88e2b08ee4334617447798d205d42e185731fd2309c31e84770edd3ec61058279079a0aea36ac80506be14aa0ebc151161d064e0c981b102ea407c4088fb503ae204c7ff85b30ae6418439d86d491a714147d846d581b6407c40a908b031a065470380690daa0e3a2c5c2011b61064ea6d857329322054845880910223ed40a888d302ea170c0c98195027e4b2c8488f79258e2c3435b858b162216ec83483db0dfa1524a3354db82a20634a6d8b00a9bf1adc29854dd8ca24c12a6dc1bb14aa53661f48786a50f4a1c6a9511d8bc619da608c4fb09ea3042876c5790b6215ac8d390ed25a204fc21f84ed2239521e2f081f70be6521aa6bc663077d3d1e3388f46a9ab2164a69d05b190d53463828122a99f17bc33b54cd8cda34f414982991d61532e35f9164a02316d480854c98a12111c26554c7810a048aa62c85920b6172a3c3c5b10f0d4f962d893e4a95f20c434f4ff58aca16d435f86e11fea4102890c56f22410b860dd817d1f6a1ed43df81df06fe0e7406d822504de0b82a43c6cd06dd44ce2079133039d3ae60e18eb888af115c265507f8112057c0d143df8b6a1afc82041519ff252041ef818d290e0cbc83f816302a22c8283fd48107be0634a43832f02a22c841ef857702fa0f8c83f840d0b0a16443e790190e16521635b906aa9072e0c583546d880210ca8a4c5df0041045627e811487bf3fe4a4383df2902297419783e30726520c8a44433879a52121efc3df298a51b21efd4af0ad652644088fb5102a521c19783df249a10caa62c3df160d530e36594c188a214ca219c17521161e448e685730b86232c2195475895614142674f77a8ea204a219c3e30b15054635f85b50aca14342e183e302fa1b8487691a7107a10cc0198fb50f6a20047bb81dd03ea0542a5fc43f0dc552f63388e2ca977100499554b98d7e1b82a5bc0c5039d52d61788412a96719c43844fc39f860552995c3cd265552c62278f9900862ffc02554af9706294aa56c5650d7e43c2827d04f03b152ae09f942d8b6a50b29a0c44701224d02a54c4470aea11ac03e8498a94f194479c447788ee48eaa52c0d50259521e9ef83e3290e15ac8179498a947095c3ed466b895a0a0c33554a181260e42a4ec6d10b4a16645e784512939527e2d285990a56111c5e7949d8c221322a4dc6e920cd52662d885cea92f16c4968c56b25a14f7e1f193dea22f51f417b9116a7bf1b0420687d1101252549ef858520fd525629d86e0a927216c8c65491880e523e1e98e169fbb14b47ee9068a91b37b465a823f1b7d522e13c82bca91314ec573512b8aca1b148955051a0a24732a43cff915f9521613c874ea25706c4895548382f20f8c35354818ad620e272cc63d1cb151fe31f863d173d51161c29444a40f18fc5ca42c58dfa10045e483c3058a481a424c8490fae10329fbcfb502fa06ec1f4924303be128c9fb547d8c7e1b7aa3dc26f073951e631e915aa8ef1b44702446b887611aaa3ad0190e11516e360945aa8e70e2c70354718c7a2fa2808c14b202151be37586f1181d054602b81b703721d0c3b38150a8db2e0c552546b8c1219223d2c17d20fd1a9e404908b0f72456c7bc91cd0f22) (q (ReplayFast.packedGroup 6 0x440b793c8ab0704d40e3555187e65542920c5652481399633f84d88d8f1b1c732558183ee07e41c382628aa302441868550aaff15ac75e557d8ad616c475e557b9ffe204c2e8557995ae55de40490fea15b06c42b585b3215955d636094969d1b15ac746556f8ad6467a99cc3cb275542c604890b0a3034c240885149880607048f48f930ab64ce266dccdb083e3cf2754c3fd1d5246042dc91492ade55d40778819122d55d62b585b91dda04fc2e78f9d9f3a45e2ab7d1490a92060c1fe81e70b364c44ab780b31dda0034666816eaadf1bc40c183fd03ce166c83386bf2ade33344b3556fa302452407783fd0b72060c0f381af1fd64c442b585cf102620547ff8809039a1b9409f8cb9244e4f240458020a30345242a4818307fa079c46388c915fa02cc2d880ef15ae15ac87f884720b6173428084f513c603d457c514983060ff40f385a32ade452457e8afb0b621afc90e8af70af2460457c957389ea4b4290ec56b0c7a48742e5514987fa4524754557190b2416c939446188be11828a4c5b92ade0ff48b286bf103245245c6556f83060ff40f385a90e5e168c2cd8feb262217242bb93e30aba018423585e10be61b3c2954faf8e5e0b643418faea29303bc0c18feb2622079cab7914927524592ab7d4cb12c545262d480b30a921cbc16c9149004205bc02c81a2a29302240d180450596098a754c18303ce166c988896f12d62bf490f93e325e630048c688551d17202495740b38356069c02c8039016508860fb91490441336e77d8ea9047608e41198f4f19b63a2cab6c03b0c1e0882ab5d217011e130c13155698a32144c0b7530d83064c329f1c57702c24f8aab3c6af064d55960c19318a89b06ec0be83e903bd0d9e1b3944caac7013c011810500ed11062fd844103e138d6889814f0ffe1dec0e44d0b9c6a342a7c8c1c10dfa3e44837452f8aee14baab0c77b10b63fc2aafc667050955761008db2aab71bac1f39089a112103a26cc7f1204e13628acc3e70dd61c6c7c69158aab315dc2dd8fdcaaaf09049b84e759cb639d411d8e409ae735cc19a8e789c6b555c71a82951a89555e14d82971a59342e7428d0b1c6955561f9838aaaa7051c050555185fe0f2c21350c18fe23ed4860458f9f2e036c17d858eaa0f04d40b351df8a26541a872c40703251f76872838a89b3477c26c4793830607aa220c7930fba1102aa7c009000e0e9415182850bd60caaaa6c2a52445552e7038ddd2a93108c6fc4ff39fe640929d6c3e302fa06c48275107a20e06f49d6554785f64414955554582ea19ea81ed1fb207a321a1b4c36906d9550e2d985ce88df3f2c87140fd81fa11ba26dc7f11f6a136aaa0c5b10ba1135e27b81dd83ba204426b553f90264064a9ec5b12a054b3e967838aa5c3158497055058ac25412a0ac56b28294f262bc93c8a36306f48d8522d8ade48b22c9c6570b25410e2899042a41f158c907553994261cb29ffc5b127fe52628f3d027237d163e08880bd0b1d3e3e0be8f8e89af037c27b95390ba616142c0853903b6479c26b55158ba23dcca8a4c958a023252a9dc4fd26d154e627b85d103ba2042a9bc4011791214642887ceaa6b19e43fb55338dd64072685c2991a1554c636394b282db007c006816ca34714a48d154c1a5d25304111552f887a10e4268552d8dd61c32a95c5190a2e0ca2a94c6850fed549e35b8824aa4b416ca4c40bb850202eaa8ec76921163ed440a951caa473e5c1658bb488df12ac2374c2389f6308a9f3c38127cd548628087caaa3f416c3c2951da69216148ac4c858ada05d41f7934b190a16147c753e58ada4f92a8dd22910cd468e8da84d083bb1fc47da80df03ba076c29f91a28a0f0254a8c44e98a0e13a27d2c3851f4954662bc93430351545e2d890daaa2b13d4520527b89ea2fea28ac51524f5544e81693d6a4ef1afc60f4369a4ee0da2a88c5010ba55156a2a8810aa1f13ec2808a32aa1b18f434e550b89a21334255850aaa13395c74a82931a21541e28b86d2a7db07f49f647f781ee141425584e681e303c401047df8fee1c323b3c7670fbd54162d7851eaa071bc4a80c6710e19019e11580669f4b02547d254ff8aea125a871c5c521c553f627b80df22d71fc47da85910b1a45aaa7dc4530a5953e625589d6a65b2014295813f265953de18194f689c7130425b84e2a9ef000c92544db81be136a946c003251947060348d628b1f12ac2818bb5099e19e48e044db8b1e14fc26d54f58ce20bcc35254f3a2b653c631b924aa187430c36e54ef8d0a2ed62558503176953a6200812ea183037c8b54eab8d8a444c86086de9d1b16cca7485cc99bb337474682351d55534618294d0a9db18f49d852318b6648c40e54c2389ea308a83fc38520fd428e2a7818521453e867d08f72a9d74b8c325520b8a92482aa6ec56b277547767e591dd004152fe0c0815903491fe60ba87f8a96316cc40c54a5801600740b3548f81260c2c2a85475a3262052a31c4530a65118623087e4a8af0a446e8534d9b7e08cc6e5531d81aa048a982cf0702454b0614d8de6a47b13ec2e9522f9842406c60251538c7a454a908c13f20a547f691787d4a25b011410d50ed996a36fc11a8dca9d73056475c50d182fa0f8c0ee4b9f8af20584a584b8786024b02425d0c920d11fae81785d28fc70e2c6fc46e381b6) (ReplayFast.packedGroup 6 0x435685986bf23b140a60b190d498a340a462852df8ac24b7a850c3f900c7172407995a7263e4c6418390a10b4606fc2a5855b00c6178c317828505c5428607995a7263e0c1c16e82e5037e4282afec63f2bf9580682d901eabff0c1c0fd81f901e60fe416e55fd89ea55fa9c2c30f270946be33f91ae8f7b0fac3de8912abf7569c57252d98c7a44fa804d00910291ef63de92d8a33305e48ad91990c0157e683f921eabef19b48f855f582c614c2af9c81909bd4c968139324abe30f8c24255efa0f60f52af6cfed07a957ae0c180f303c957a607f93c4abcf1b048784b7981de137a0c8c57103211fce06f84f308b605d43f98b78a5d32ffc97455e58c7a2cf2af1c1b10e2157861f9842eab0b1abcac2544986c64b727c0c7b51f01463e18794488317005400f818b231d577e75282411d35577609f90b0a24715b40bc9122abb707ac0f4855b0b524c4aaecc5770b92060c98693e30db6487a024d2dd0092086a78bc3dd1e2d43ce0d8817521e5575e1d08341064d57560d08630aba715dc82e55d188fa11060148440ab9f16ec024539182624e42a2bd4571c2157366e8828f1b6536ae36089e299db36ac676828919d536ae14a828b1b55572e67a828b1ba13736ae5829905263732ae5cdd50516379aae4c8152b8f422cae2c57320a9570e3e8908b20a920ce40f881d0fae1df2287d21f10650c5e35d83170a1d400e3749002ab833edc29855bf9f521b829bad0db21ba45e2947c17920111e3e2d981b5018a4dd2221c607088611e63c781ee80db01b49474049809211e26f0cde108463822826c3e723ce4132adec30f011e048aaddc56b0b1a160496f452182921482a2ad455203d56e635f92da9f3303cc07380431f32048aadbc30d084d56d60e085aaaa731a14993d3272a7150a61c09428a82f1cec70b51c5879e505a0c7d1c5027e063a4f5c73113d556ce86e81d0ab630c1c21755af811206a2746c13f1d1956b617f9404a20b441440f5181a3021742ad5c08f035104560388114ab5319b415d55a781e64f12a64cbb505b63e5aa54d5a50b4e166c284880529922e7c09a9507019a52a487455a58b4e166c284844b01a6132aa75c44b010e12627e0c60f29d50d9e30c83669f77157424681aa8bab070437e8403078501567e08fbb00aa175440d55a3888e567c265865d056e19daacfc5bb088e1322acdc40501fe1cbc2d285a909d615640f653bf8b6a4efaa92d52b1ed21acc2d55489870a508e04a8fa2a75f487c1699310a297452c2e740b78172198c05b8284842309b41358211045647728bdc63f22f54bc6295850a906b07f40fd83c68657145c19547c38de21b0418a87c30b0a4364959884f0a7620d23e1c39b0f6e52243e1517f99de04146545175a2ea36b2724c2931c9144762ec911ca2eb37341478ceea2c3508c8da50a38e460b927b8c6bf100d3a1635f86c11695393e0c090a2948f291c9788f711d65291e72e8e85051a393a522c6bf231a45d4a164a4187ea0cb213fc27f1b2528f673883331e1909fe8bf8f2484ab095484d40818102022c0108fcb04fd28de1279160840b0aac1024a238c060a6c9b84a1783064eba504c16b1ad927ae1e483f3249d201e4038a44910716e4a804807900e28dc441856b142e27acaa1881510121b8431f86c114120c0c5118003145b0f249d54a178ad61b94423905b2a8627aa4fdc2c3084d2766a9288589107291451685b11106285ca6a95029107321c4038a372b360f3c2b588151012220c18489d89107205440488830ad6201c51b84270006276687f8a08910b0ba41e784269107220c523880707f628da441ca2d1226219c82d959b100e28dc44183832b3e2762441ca2d1226219c82d83eb0dea201c51b8885110627ac88485b3203e27ec4ec83f9030646440f580b301fe157c2bc8a4125be13bc51e55a185fe4ecaacfd01f13d5566e5118a2d25f629129eac6f507d60c549ea8912ab3316cc93a41ad8de206b2ac6d58d084210642118ee0ab2f15ac81d4f89a04e4092403d5992b2e291440389d90ada52644088815103a3ed484587d71f1252d450b4f89948a27642b684010dfa27ac7c492a314453e2613c83cd07863e140e089fa900f100437e8a450b62101c44288832b3627ec4038183102a20748e588090fae1cec2b588190e5653a416c94b5213a41c450482cb142e288c51e83851f11565eacb8a2cab3b463409f83130d6e0dbaacdcff913d55666a998a468f271e4c05981e6ab2f2914a69d4d3216d54562d8856d23fa42daa69d4d30fa9201e2e8951509da201a3e3c6f10f8d44f62b5913c8fd715b43f55269a4d21cbaacac56d2545564e82d881eab230fcc142537f898a14ca735c65726fd37167dd880c9b1b0cc419a8dbc84ef38241ca8dd080cb029432b827680c7019411780630ab91e7e1f9932a8f2f10846f647679b66377c1198dc4845308a46ba8e87066a39aa114c2291b1a0ccc6ce4229866e0cc478c403380661d9a0a9c13102a5081e30283370062081a000c7970f3e08a40008274ab1f385cac6ce21082e37b297fc5a903d9201e202868501fe201a5bcc57116f146f61fc92fe973f02442bc85bb088e20142848b9f0932056c23580cd23791d9e0a987670889562e6cd83311e2908d611a823f1d4556266b683311bed561e234849cab0b0d4c7b453c9800a))))) (q (q (q (ReplayFast.packedGroup 6 0x14540e08cbd11e2207c40e87d718a210341ed92b711e2207c45c8815211620242b58439196d32f67c48811190d31462e487eb830615dc36d45158fd6314428a86e9203a49e44d147eb98a2145437490b50fd6419a628cc510a9641f2628cc51216a172423d86db030619fc4e188f1122a22e2628d0b50b5a17b42f386870be2177c36687351eca1fac62891d2996f3de465e9054920741bc2ad90aa911b32dc446847b122213d42b585b10b9a205440490911ef251e448486b70a56240a65bc47b122213d4abe863d196e240a909c387242532de31b863f196e23d28a0c32921a519661f7865922811db63b69054ab7f024424e5003887216ec82e90030a2955c60a488d0a26319dc68546418c8244c2a8dc3c927094bbe31b86710d393f6e7ed8812a4930e0c1e4936aa42b49241de44d387f24bba204c409072611ec269856b242a13d42d885cd1026205480c88092a06545c46288c9079e17c400f85df21fe23041c0820b26b64f2c35b86cd02c650ce7bc888aa1f716cc87d521589a616cc23d84090ad613d42e6881320323ffc2f385df242a1bc4a819517231a1afc386894512ce19b41e78d53017a50cc325951b0c7e383a90ac47b09a613d490a551ba99624b2a82c56b2b31134e47684d311024ab44df54ff910226faa5ec6bf137d134e45b88ed087210f43788c89137e16eca5e84d310b21de46a99179017a04fc53a84ca89a723b42dc86f10e16134c35b92f0a97b10e421e85ed0bbe52f426484cb01aa19daa5ec5b90a1251749aa94ff01aa1304a5e8948a9ff10e421e84d10cda1c348c98854a91316e421c843d1ffe40640e795f70e19515e806870ca42b16cc2b585cd102640647ff8439087a1bc46a9870d017a16ec90a539f87064712730ce61254b0ff48c849238c7a18fc491514581be11f443f495d8d7e22ba3f5c6bf1385170617d841085eb0bd4882440992ba170423d8409228a248427a83dd1c8a1fac44551e38416099a8a2c5c112ba10248a289bf0a124e8273cc1831cf1451647691450af2322445b5145a28a22dc9cd92fd1ff225bc488838522af060c8625145887210ec8a244099fea10228a2d157228a1ddc8c9806923c5486631b8cb6a2bb56fc2094409881223b4204915d137d48461ee9132a2bb25747a2d0111e8a40ae09f8804881325742e08409124215ac472886f2a22204c80c85b12082404635b852a8813170423d85af124221bc27a82fb0ba220743eb84089e8b16e48bc8f258ef6216c8204e79880a4c5a4aec5f10bbe1cec4ae86cd28ba39e49aa939f137d39e623d85c10e76257427a94150b6240ac2e6495da8ba10e473c85bb0de240449aa8f451e4a2574798835906ae14ca808c5b9103e459440986b71ffe48442994f25a8ba0cbc360945f1ebe419c9aa495d92de41c44ae4e7991da41c446d476f82f21dba730c1830db535ce74a8d4f051e3b5a4aac28b19fd2486815881e89a716e43788439087a463438686bf0cda134c4df45c19356170449094b111ad170623d89ab0ad613d4730847b1ae621f42e088a7135613d40c1856b011e16c42e688132032436ca9e8955090a0e14a44830b041651741364e619202499c2e94d21817a354a2e0c5c108f626ac27a8d212afd17066b9887d08f610e421d86370c7a266404989ab093a13d42ba89a302f2170446b4e5f8e1640648ae4d7388f613e44d588d71ae6229c72886370c7a32dc4cc4e518ad616cc75e4d7391ae26ac2b5847b09f216cc2e6881521162024081843908764cfc54291ff22b61adc4cc89a30c6e4bc4a7f4d218b66235a68dd2a510291dd606287748f1f04fc35b878e9a1b0ff407995da947b39e468d83331ae526de1fd93ee936b0bfc21749779a42397c728828b1a1923de4bb89ff11ed26ce11782dc935f28f4792499baa36244a4bfd219248d257e1838e60920b0fe48c848dd8de216e46a991790e1a00ac05280c90e7231c238dc6f50cfe1c6a455c5732b8642da2b3c567202111ee4af88ab08f6266c4da856d11ba26bc4db48dd92be22ac48288dd122a26cca2b897f0dfa16ec28a545792be55c4455495f92be26d2482c47b133623747fc8904935f0f9481d495f91ba207c40a88090ad610e484e895f0dc24abca2b45158b92070428a4925a19214b2440c5bb199911eeb018815211620244da856b08f610e4a8289b32bea1adc360895f079249bc45596050aea26bc329916d22b62204492863701de0c3c9255605887249bc4558531027e5712b01c8dd103e26d2afac9b52b7315ac370550591ba26d42b595431d173a2c40a522b8ad656e223dc97f08f6241481e89b488f72374915895f12fe57d44558383030640a44d985650d7e29148c6813f10b221540d3905b0ffa20244da857924e6541436e847b135d57d64bf957191ba1bc40bc9571107626d2ab8c915136610e409f89b520ce1adc39e556d879e50caa2bc9b30d6e49be2bb95f4a45725fc97d89b49cf3346c6cc83311cf1096e12d956ca2ab515c6d9459d8b4216742ae4eb58ad24552697c0d3010e04b2690cd21052a0a3c75a4d219a5e0a2469050f38ae643ca8dcc7a920c9459e0228361043534ae7d1857922cd347680f81472455326e2d8957124dd1e3e1e7836c895314043c7445d88b6117425445638ac646e2083c107193534266958d09051234728ecc3832051) (ReplayFast.packedGroup 6 0x207c40a880910223ed42d981b1246a15ac21c881910e2102490e86dd243221fa204c6b70d7e49bc403410183ba0fdc0c58101081256c41c1945f29c225ba204c16d03ba04040be94010cf2062c1a981b108f622249288783106213e4350917b129224d41e58387136d04060c5816d03ba075423d85f10036177c00a84090202222406f849712de0e0c44086cd297a357224bc32f0d82517c6ab4409892e517c4b786c10812381224bc3f7249110262f385df070e10849cd864b26aa3d0a0c5c16d06a6077423d85f10bbe062c366849509de0f2424b895d02ea52f427a881f215a148440a80df0006422c8ff8807061e102492545218b66207c40a908b23fe206449644978a42125c45b94b1111d14862f684ef0792003400f81690be2177c366800306e6082c33b84971e8e225224bd5e3092d13be24a93a909de14844df89670b663472290cc5f0ff225ba277c8b7115e3e8444e44979eca26fa204c18b274e000c2f885df0d9a077420493ab07924ea4702440986064e9a0c5c1dd0872003421e85ed0876006c0c584090aea41bc19783c9092e4e9c07793ab0612097c06c849914ea4bc42dd91a2892f07742ba906f07920cbc21c800d087a17b421d801b002a127424b809714ea4bc407785bb27560c2406c91a2881305b40ea80150036040423d8439001a0264a2e850b081232bc7138d55228a388a204c47b09ea4d1a0c5c1dd08120fdc27783c9260e077427783c908120fdc0c59385274d062e0ee840907ee171c0b681d5087210ec2f380150a4215d49d08d1b093a0484049822f2146062a290c47b02da07741a984ef0a4216fc32c88b7136215cc0ba845b18c648ea32cc4f51ca114861e4832f26aa248c454856b0b66173c077830f267e1adc92544ef8872003400f84ee881310e4006801f081213bea2f81670e7910260ee83c90e6207741f9930686a723b41a98c87102a422c445856b0872102435b86bf11ca16ec7c4440991da0d4c6438815101250ca1a9c8ed0b6211ec006801f0036005444093d30d7e0d4c72288db09de4b421a9c0150036007c00693d30d7e23b40b6847b10de321c06f84f7102245ac8334111818a04420eec40903ba05b423d89910dd619fc32c88d083bb102423d816d06a6077445288d1131613d42b585b10b9a2054845880910263e7c40885bf219e261c21c8cb718a215d44be41dd91a2262c27a856b0b62173440a880910263ffc0d881dd10ee0fec290909d12a1148618385ed0036177c9cf8941050a19dc6e681ce83bb13d42b585b10b9a204c80c881103ba53f41ed90e7110625449cf894086a710240b6897b1ff223420b6c40906a605b44c5451587ea07040f490991f210d4e0b688ed0a2a22dc1a98915137d0d4e0b6888d0a42145444681c108720fd484b81e90a960d4a290c9ab2a6642d44e34515911a41ec0b68409131505b64468515081205b49db85c90a4225f42bc8e6111a216cc2cd847b199a261c35f95728a4305b49db856b081211ec98683f901b64644468859b035e16cc2e7881110261fc49b7858d291105b6204847b0a4205b4452897d09de1fac0bc865310ee4c7c98c88d10b36152c8048fbc8fd710240b687eb114923260bc88008c9f517c0b3853282db0fd421c9097268a152c0b68353a0de0f241a9853120ba434c3a7834513f505b61fa93452b4e148400a800d013211ec2f385df02da0c0c16382ff0c9e2324491850b09ea087c66e416d801a005404c85e70bbe05b41e48427000608bc32788c9101e0d0c995821e919324b4926888e82db17c42ef86cd0ad6003400f8329259e4ea40b69551044628f44b3889d18be2322290c52103824c7c4a24d1b887210ec24b811b0939251668d8945275215d483749459a361adc295847b09ea346c006801f003600544a28d3b8d7e4f4a4a2c5212006407c40a908b128a47fc4034945a03e205484588090b660f24006801b23fe1f2c8ad8601125a18dc03480031ac6251406c80c51a75400e68d901112b9346e290856b08f6346c2ba914b111616ccad3886d09ee174c409901920050d4e1e48439003e464c296835306be27ec1de51938e9e434c1618fd7084d452e2ba856b08724af429685ad24b141be21c800d003e059ca2f85309a37346c92e8f65a67e239268dc5210382222c68d931f10d9346e2d9847b09ee4b4262fc14925b5148620488a50a421fae4c395710812261c7b98815211622942b590548a4322942b584390aea234480f88151012422c65b4515911a15ac204847b087210ec28a87eb114a148462f80691a36173c40a8f65130e15d424e863723253d9628a8409114a15ac68d85cf102a422c8ff88d09a3716cc4684c5f91a215ac21c85b3103e452c40a813f0292202484589870f2215d4a6f94948a4325f44528d1b09de4da440a88090ad61b8446885b309de22949b488131f3e15ac62f847d0a42261c40a908b08721adc7b28f898a6604fc82a4f658b6613bc9b488131f3e15ac23e85210b76261a68dc4ef28ea4da262fc4ef1a364da2628c60122b6466423e8c5e8fd71fac44649ad83064c5a3f5c5150812234440f8815101215ac37085150812234435b87eb0d8225423f5c81f102a202421c926f255e261a28ac5c9216a145462889ad0fd6229c0e0856b0872235c80f9597102a0f6c404908b03ce152c65b4c51a16a)) (q (ReplayFast.packedGroup 6 0x1be437e85a90b4a1ba42cc8f13129a25445f2856b1e764a945a295431022204c40a8f9f203220244418bb31ea22f8c35f92e10a3e1c1c09f843f0cda132426884ed01aa035c0678a1d09b62f8434280fd00420c9c77b44dba186136a7a8c56b0dfa16a49528b452a86204c0d88fb89e771bf47898be5029616a4547901f102620547cf90cf17c63cec5a283fd256e16649474f3b8dfa3c4c0a58be5151e06c480f88131f3e433c5f18f890aea4d3a789c14b0b721be437e85a90dd216648088f13254a2d6436081b10e1621643bc87fd222630748648faa9e2740442dc86fd0dd21b04385885510123de4552414b8dfa052c5798b071cd315ac99a45f98fbe173222fc5b11031052e22f8afd207a052a22fd01b029716a422f814b254a2b1497d8ad08297052c52892fb14b9117e0a587270dfa16a45808af514aa117c390901b23222b2222fc72715ea1b0437e814b14aa0f4c37c859908be50fc7d5924488bf1c9c57a86fd16020f4c823414b88be052c57e445f8296063437c86fd0b32405479d8b070d82117c19383151e26400c967445f8df21b3c2fc860b27e6052c37e90151e762c1c2b986c111ce23ac0c685a90dd211ec58e85bf064e05e418a8e6904624274959883d107e16142bf87b50f7e0c5c4649019073e0df4a59845f0e12195c787c4e1000139a61c68adf1e1a39a478783d704820bfc76c4f3b82961bf4568901b160d3cae7a88f2b08423cea80ac14b0e4e2c3a0a5c7270dfa052c58092fb15e9052e80886fd15e63f940a58ac49fcb06eca6c414b82f206340a586f90b5216641fe900903ce1adc2a58fdd027e3f92808c6c1293540262d4859903ce4c442a58bcaa0070ff47898f1908424c4498a8bca8297063437c86fd02d61b4419392cf20061b040a58f13062a2c12801c6e924f22bea0a5c14b0d8a3662306c60d0c1641727a5c42b085e0c341eb4f178ada0f749b24b8387ba3822393c5a90e4e40245c1872123212e0e78b90090e4e1bf420383d3170616c42028f3d135a551c8014b8397ca10141ee8f3c8e4f1bf478b8fc5202240d439086fd1e2e101c1e9872717062bca393c7270e4240547a550359e2e2b1437e8fc515aa2d3280ac6e90b724eb47c2877f20321a3438650118dfa101c1e98e08a0131bf47d04b8387ba2e0c79e84051589400e1ee8a1c9f8b0f741f18b449f7315dc7c44f65a17e069278bcf170dfa101c1e98f651c113ec6360925b21b13eb626e84709f5715dc7ee4f918b7206d4ad9918c9e2f0f6c37e840707a61be41938f171f213e9e23984429f233e4437e83db0b52079c0c18fa1880e0f4c3f14f9187c61bf437490e716b12146428877c9f1316e437485991ffe40640e691510e151c9e393871f1e793d963908e16865714641954ef3811e0c141364ee5862a3c32761c3ff24413ace57883ef15853a96132895d09bd3a6e32e91b49ceb019c0104e6b8a2e144c7d541218242047c15e44998c1a1262730c6bf1771394e01f95688a87150ca0e4e519de634b41498eb29a7b533469e828b1d85348ea668ee49a1f343c14a82990516394a687cd031a1e0a246914d03851a0a5c6814e458c22477a720c80922d90ede1db92b482d304dc0b44d099a12390472d828b1c99390614a828f1d6133b667691749c5b070492a411185e60442711c6fd29d129de2018f90806b00d453b4d2f8a1234ba033c07f00cd110e01a84428c0f0a54aab44458c0e11126f4c28d1cd50a961528fc49b9b0cd49c84d7b8cba41921a4c3492a9d357635591969aaf0a9ca6b42b5856a4d42170c3e905c135560bc94089a3b16eca604d1b838a3eb266ec5692479334e1b0804502cd111601a844499934a648fd497f8b6625fa661c1b1296d32de0c1936701cd318e01b80aa98bf00dc057939898a35124ae04a778c0e4b340f7434d869a0e9c09d8fb893f70a5c14c8cea936f0cc419a8e96936316eca7d497d92fa330c74d82451d4925f64be82390476334a4beccc9047a3b8a4aec97d12ba39d24bed5df1c81257611982371dc525160fd931111524e5c00a80fb0941248e2e485ab0a9e079a47bd0351af522a60fd8007003602d4250488f843a086c2ed8007050922363019372911337a4444868d0d2238b2444cde70d12379243fc57901160692439c4cf0a16112c2684871971e2b5c5c48a7722762e4242fc3311bdd1a2e71c8e2b0d1638da3fcc6bf16e51fae35f8b608f0717748c2473d87ea03d49a246dd85fa3ec2350c6852b35196617f83cf27660afc160907504fa085c5c293da88f7101434280ff264e566c38e926886a71a140c1840501fe566c0f685572355038e05180e31f4d07762b09014831705bc0108185108105b618a83e9037605f4aa985830f6d04060b6817d06a6062c0b6847b02020772290c2eb220913be1c295aa83bb06c440f88111f6a49440ee44978e761caa0eec19302a221f20c5c16d06a604047fc89aa820305b41a9818b020207740d884ef28be075447b881f10263ffc21c8fa121ce1bac88a8497138513be4b7931b29fd07760ee818b07060f2408083f308131cc42154101831607741fb84092492062c1a98101103e205440488131ffe16cc2b5816d036210e4a2f86e1275215dc8648530892f15dc42f440986a6040440f8815101220447da856b031605b40d8847b0812427491a88728813) (ReplayFast.packedGroup 6 0x396c1998ed88a7f0e14ad7442b87ea0f2421545298b7246a226dc4031c59129e6f18caf021633e2248c5fd04863d9a244c23d004618ca0a5c101094e1a1a07cc6150566130a067c5b32af60722065c3fd27f1011e0a580cf019611b40678047019603e42d4847b18b903e60658047019e052c07c8c5d08db16e41cac573256509de2af8fdd092903e607c86e90296033c2dc866d0e1a21643bc905b0df2384c06584db07f6011c0da86fb0dfa0c9c804816b259e28f430a8677056648fc24a882129322aea07cc0f90b52136c1fd827723ea1cb213bc4890b52136c98f810101960e541fd8047019e052c37c86fd0b4a16640f3931103d2152c90f82770922108423682b110e511b6193846d02d61b4451e446d8b52079c988859908d9124621392cf071a2ffc02192be84ef16a426d83fb03d21c7437e86f9064e033c1eb92f704ed122637e84db05fe0f5c2d483fb019e1be419381e9058609da07cc4db09121c7c07c82d5019e0fec37c86fd064e363a07cc6fd09120b5416580f90df20e5408090450e3e0f5c248839509b60fec02386f90b5216640f39009262a46b49f986111fba00fc15e449189b60fec02392cf085d12262d484db07f607a2236c54b036a16e47ee8bcb027e1adc7894459836a1c448c68c012c022162065c047019e032c322814b019e136c02380cb08b20e540a4846c88ef1be437d90450e9111b64b381b50b721be437d85a90b4a1ba42cc8e1f203e204c7ff9019039e1c3405e866d099e1344276857b08da11ec98f88070a1611242488489170a17dc822859d0c6a08b40b99257171911b64ac8e1e88b311649448e1e88b3291454b40cb8296033c37c85a50b32032c402852b088e04fc35b86cf0c2211b2065c53f01961664023864f072a136c1fd80cf02961be437e84590a962fdc31e852908ee14cc22985a9064e04f48ad9221107a49ac70d44778ae6136c067814b0b5204fc23b8b4d263e473c51245298d6e0b8222cc14b019e1be42d285991fba04fc22c86b70d9e1844294846da3e23e4222cc6f90b323f7429f85730196011c32783950df616842e38bcb20ba04cc2288b850bee1574971845908da2ff43ee8bf70b7e05e431e8c8d247514fe06580471531032e023814b019e06d444c853f152614ac2ba949d019614244e7453f808e033c0a5856b1136225c2de81b50b7216a42d286e90b32172c31e84fb1022204c40a8fff20321fa4820870d0d7a1ae4336866f1a42134421f84810a7e14f422d87e1152a117423d80a92ade299244cc599008e193c1ca84db0296033c37485b9203e204c80c870d0cda06d47ff81cf017a45e409f89510a961be437e85a9064e04f444c89599fca386a44cc3fb0b5216942cc847b263e21cc9104395808e033c0a586f90b3252941ca88991912258c7ee857512d641c44ac4395819e4bec02388b3019e136c02394a502960fec0fd85e103fa1be40a386cf0d820e52768c77b29250cf6360833c8af7123c2bd4e1f953232246004e1da0e2287a70dc6e9169a32248338b4b0d6e14ac6f0d0711691368631f82e0888711f422144998932194213bc2771be1363e79e8ed11e35360e0fc81fb05bd1dde8bc95c70eed317680d92fb14e1193e00f800d0872193a1cacda11b060e546c7468d800a47b2322ca9929962a5a314cfff21910b869f0918c808f052c06784db008e0b842cc85a9254a1be47a842e1819e4bec02340cb8a023cea023c14b019e136c80a8f4b008e032c1f485990b524a940da82e10c52459435b905d088e2d2427d8f248c53532c5a542e18b7215e42bb8b491d0a4042065c71f0b524a940da903d0dd2419c6f08e1f1d0a1a4c7dc404789b63d2c38f90150296033c2d492a50b721be437d86e912d62d344b780470196378462e8e1f0d221a4ca10868d1c363864322870d1c3a1824324850b109e18a49fb40cb8b524a941f48b4c808f136c2d492a5169a033c1f484db1e9616642d492a5169a1c7c80a814b019e16e437c86e9008e2eeca81884f060e0b82023c55117ee15bc31e8e5f0d6e4bcc2bb905d1f56011c0ad80cb01de1084a5340cb8aa225bc4b5818b0196400c04794d0a0072fdc31e86511e513d2e80a80cf09b616a49528f4b20062d327a5d015019e3d2c801c3e91c413d2e26d85a9254a052c06781b50b721bf43748f4b20063c9483385771d093d2e2b58f4b01de2ca487f863f107e55fc80c84fb2a7a2d242a88b36a02b0fec26d5011a98a4632801c501207a27ca7a8cf5126363eac80d8b729f7315dc79d4f518b7204fc9ba4f3b8b7217447c488129e4b1ba45a6954120ce204c7c48e849e334aac4034c97aa7a23724a8cf89265d1c9e00391c889b71cec37e83d30296033c39386e91e32254479d855f0aea3c947a88a9117de136c5f485bd1022205464b8809211646627a8c14721ce2aba792c7270296033c4a881b50b723c9279dc9510dd21c9c0a580cf1e3206d42dc86f90b323f7409f8f25839a3ffc40984db029616e406781b5039a1ddc84587270d824594ae28aae9e33489478c916517dd3c6695d90e7185d25462cc86fd0df21c9c0a580cf07a62542789cf25039925461938951244a1b4478c9165062a2fba4a8c327036a16e47d5813f039a3ffc409904709b7321c5f740d7a98a2d4a067c7270dfa1ba40678bdd21ce3032067c14b0b72))) (q (q (ReplayFast.packedGroup 6 0x7fc112837f04d30df41f8831d0f4e1f220ffd18f04d209ac40381ff05d20c246f38671018a0a7a4b0d01f102a422cae281452b2a25844b28179101220443da856d233e036c0508f9701c22fea766d01f102a422caca881320322044813856d190a1bac81d91e523a62d2c44183db17f619e45dc8e9981fe56b2379ce69152d18861f2856d1d31165e37982390b2e1882764d3bb20ae15a433c867f156a2ed455c4ebfa14a2c6a75bc1af03cd3ac699f915b0d6e53c2757c67f26d93a7e99f881922b61adc9468b3081bb051406e80a09d3b1adc33683cf2b420db274cd0890822160c8fe4e81a11a448a428c2ed27611706a88902d0b811e461c08df882ef1df43e8908b10121f3c80c8fff0b721bc442886b920a6354c3868145028202fc337915b0c7618e43f2806d02ee1e4273bd0ab0ab647aa736c6711c6d398e0a3817907ba3dfc93e91cc9cc30f749b290b70a763e043e64e5b812a09b2728c40721693936276957e9c93064c4034479a3a6443c434447589e211d423c471b8706441a320c6eb28ae40822b8c3ed0e3511e62b880750c81111623c84449c5b172419483252a561accada4e1b92ba25f401d94269bcf1b047304dd583fa07dc1144dbb825600dc0944db59e163a5c11f8ce09ae335c47404d8fa7020b72683c387242d338e71d83371ad912266838ce2856b0ad41c0869488fb11f42444d719d920a247774d459ba20a246ef431f863e3f1a698d43916b20fac5bb4d15815e0a12689ce711d7e0a2476f4ca19d320a2474e4c9d993a08ec11c8ca0993b32741228d14993f327c689823d1a61347e7288d1f1ae20a2c6a24d719d9a347e14c828d1a3d2e8e5d18d709b0f4d346f64cf98fb6086c01d8122974f395c67c8e66923b2e9c48e4d81802200140b74d7d808a191a6bbc52b14d535be179954a9a7b19c47014d33a43e128248ec91d1cb5343e03180f3298d33ee10d91670c3933be3388cfb19de379a67dc6711ba933be1448dba93f733bc4fd8dbb052a33ea677cdad258233ba323cd0f0c8d348e0a78147157934869118d199a7a348a682d2e920b933e6144828d1d29323614482951a4d2cb65968e668c8f191c62ecc5d0536392262ecd05052234625d3d1f7174d2ff609d8fd4974f39341468e769747246c1468d76972f562c73d4b2f862a3c5200bc01700120362596cebb051e34d24b3cf09053634d24acc0071d5d25466888e670516395a497cf371b360cdc73d44c38c1e130a30cc61924c1092e125909a925b00ec10d4929864e0c942f580170509247e1488d86923b3a7c758491b9b0235f414b8d6e92330ba476d8297052a353a47ac3eb21a9209e71b84231bcd0d761ae92dc8db30fdc32588270db22f22479c60f0c95230634186d92a6d226e280856b21fe3fecaa048999b86380411b8db0912f069c0c093ca910b04fca03487380e22cba04bc0110012025a410c16303451e5637c86ab0e5d1d1e1de932107851d16a8b87438a024b4a32cc6c10a02525a30ec0830345133e2478183254a0ff40f584cf118222fc56c8adf0b624bec56b8383205202cc56e85790d7e487456d44cf891e18742678183070640a42dc83fd03d64a940df891f12362e6405986bf0af248745ca41bf83060e0c81483fd03d64a940de81bf0de2196490481a7027e4be401c8059125a24a4010465983060e0c81485b907fa4a942d485490af21cbc33c91650d7e2e9c72c85cb09f6204c40b9019106254f4351888509bd18762dc818307fa07ac95281bd0b3624c449a8b9b0de218745c78383205202cc5d6855f0af21afc7178e5e8c3b24d4498818325fa2eb49f1921e899f133c7348b88899f060c1fe81eb25f63aa2247c057166602a65958ac10152298441094cb22ca2cc418cc6b703e315dc0b1906a815354545969049165216c4a658c871046459459888111026205459a86b70f7e3ffc80c88091aa6456c05e85b10de21c34054953d09bd02a61fd866d036a1bc447a88f30cb216642d28951108a134424784ce80af075402b8b9b15b220840d88c8710223ed48ca83db102a422c3f4880910263ffc3da89ff173a3fe45c9817d2ade16c448c891d22e6073c09f802b0146028453c8383273e137c6618a03216254a40d18b95172e01a431e8eb481434cfc8ad81410c02013c3a187470e8a1e546e681f106f9015e0ea903d15be20847fc8ba30b7224bc49983e900ae2eb418c80a114fe058c66486b723f602a43bf83130f8206b218cc933125e015c5d68ff9174616e41f481bb0de205f409f8cc90d6e1ae435e861d107a1da43b9884f0e1a47ec3bf87810f821ee40d6839d06260c6432b80a914fe18048ad81451aa60dfc05280510cb7187c3f2461d9f6a1efc9c781ad14fe0c4c054c3830aee21ca02bc5b907d206ec378817d0b8614342b286bf148a463472f87c7029a050c427885906363ed43df924310021ff4a26839d0cb602a402b861d0a3e17ec3f2487386da0dbc1e78c50904321cc4108b8e90e739a4594903d17112086a098b328e9316ec919471f811e0c3cab582630c1e09aa38ec4ab22991c461c38e6d0345195637786550e191bee2dc90508c9f1bf41e346479a1e398c75b828f1a6519162d991471ee518d68728b728c67155c2a495be82d305ac0b4836a877f0efca1e45a19b5236d41ba8dae8b3b191c7be457b9dce) (ReplayFast.packedGroup 6 0x3ae418181ff15da0bcc33894f529da18dc58a8095042103a61f9856b01d22c8ca948b1b0b6213d42e688151012427487f8afb2a362b72074c307276e2b3c1f9871307de1cc40748383085d0716280875d102220aca9d92ab162a16b42c740e995f61b443608f2a81bb01d406e81c5181615ac40f8815103a20243eb86e501d20d843be880681d30f94074869108210d8660f85b32a52306427a85d110223ed47c28b571f3626b2109c2fb17024aaa074c5b320ae1c645ab886701d248a20e2c987130616cc0e28c1f07f6084c40388191cd22e645f1836116ae4c3498895f886c316cc40c8b99000615aca8888131ffe20447da8e6917c60fec0d8817d198655bc9288bc301b630641e7820b09561a147cb84eb1826155c90e872f0d6e1be49ad4213930e260c2d99565060e2d5c0be88191cd255bc5cc8be301b6000c9e6808f270a41fcade815906c2497c90141c58ad60714963880716ae1404a88930d1022036c07f8e6518310716ab28b5720ae19e433f87f7183103a628084fb09ea201c60990a5183102ee06684af038a03a405d40dd80ea0374109858720f616cc5b083f12a8e201a1f8c909120e16cc26a8811103a409c3eb902516ea2064a5a83f08b0f41ec0db44d58b9617445b484f5212a2dba1f8cb3f03fe2cc2161d3c10586005c696429f81aa19d415e421380ea037483985b3133e268c0be829f103e55bc37e8401102e036c41881911856037c403831d0e76388c395881909ea19e45d081ff070a084c24292ef1de50c767348bec853f4b1c61840dd81ba01d214ec679280506e6275810083133ffc80c81cf0e1a02f4a0740dda76e16cc0c480dd120e24245ba83f7036e0e0c1e4936b100e321c40c881316623ffc80c81b903ff230436e94bb0cea19cc94141b98f4e2cfa0dbce69169503762d9817d07e603741c183c926d61aa4403881f2ade204c06d80df1ffe0fc40c881011032330c5d58bd329760c8414f40dd87e605f42d980dd100e207cab7881301b6037c7ff81b71cd2330c5fd8bb910321a147ca8b8c836f30f47cb9071186d06462558685142654da06ec5b31cd2300ca94881901ba49ec5c68e8d242d06269db85b30e2653742b5915f1696565c1e483db0e62493c40c8b3082ab0f6c75b81cc81c33ffc409954281bb000c40c8b8c80eb07fc14e856d01ba01d45828c0b0b6205e480f95331022205440e8ff9183e202484587d716ae0654209806905d252d4aa38bc3100e03cca9480d5024e30642848c1301c21a448ad40e188b61fc42de84d50b0e200203ac56d01c201d458694991022409c81290b5164501d607081c102f215b480f8815103a422c3eb83ff03ce05540c8819508260ba403a90b50b6652d4aa38bd9063a201a0c3c0cd227101d617481c107fe079c0c381890ab2152c85a80691382270c5d7912300ea201c61b80f32409064685a8c3082ab156480f8811204e409437587150cf247949488c2a81c305e42b6832f01c2237c4718b0d159e52641f1951d102244940ca87871f6a00940db81b921a2055402790fc81c316cc80f8811103a409c3eb80e103221d845b0841305d2551ca5a8807167e0c761e6831c8ec3407c40a908b101220447da8f85133e268c618916f0e76456c30094790a92155c711863700d23094134c4490939064680f881d0fae2054845880902f215b40c88b6122062cc20c8d01f102a422c4088fb51f0a2e848918e4881c332148128b6081bb0a74197840701ba2c140bc901f102220543da8809211603845ab83f90ec22e64001830303224cfcae286b927d2050411282691bf5064680f8815211603845ab87611732000c1fc88132032204481381790dd61c5433c91e5110630645e187f701fe2ed41e7820b100e3e2c60993cb027e06423b0c3f902f2261c4c1856d224606544038075263e03cc60995a50941038680f8815211620244098fff10221ed40bc85b1130a26042b681b1233e57140a280a10146073a06ec29d0ada03742d880e1293104462ac91ca81c3205440483c90ada3de48ad86b70c6e2064a7b8adc81bb0a741e480e10f92258480f88152116070498f8807224620743b0880910221ed40bc8baf1256249c37e847b26062eac28091cd09be037408847c987921f244b0c0030606407c40a88090ada3ac23e4d01f102a422c0e0931f100e448c1fa88132032204481386eb0e2a19e444191e509be3a645d547a7a96e1644441406d817e19bc03647a19a5e039a070c29d203e205440485b3079215b474f83f3079250ac0bc856d233e036c80f88152116202440887b50b6620648e6915b1cb207d4495814501423e5c0708baa87e31cc440c924f175d0c7613c80d5286d0a76551829d063a0fc485a8abc8e7b0f34379c2790ba90fc665e8aac863b296c5568ff914dd0a7652d83c9063a07041f895411022204c81387a120324c7c40386f3157a1bf42ea930304de0a7454446f387ea1bac38a888323ca19e45448e9915710fc628084f5100e1cf455c431d8792296c2d98a6f1d922af41fb8819285629f214fc6dd1f2a19d482241ff83fe39a457d41ff8de6407c40a908b1022409c7da959517c607fc5f68f85204a2d2c85a8c0283ff407c40a908b2b2a2f8c0bc880910261e8440887b50b66101c76692cf267e51e440c915b0c02571435c8bf5171a18dc034814112c2)) (q (ReplayFast.packedGroup 6 0x60c95281eb0abe18fc0598003099d19f603a867d16411be616e822506fd05b603a8b2101d605b45eb867d937e26ec2088b730de216e4441885910aa1de440486dd2152201c37c8c348bf316e4a8141c589e254320b6cabb16420e4c1e7816b1802051c0e2831502da2dcc1fe9311064a36442108d8a8a731bd448988612032220a0b4c1b50b0d03ae0758075164214e45eb816916e617061f4831d9c2e37e420d8e0882d30c7461f849516420ff40b486f10b72220c42c88550ef2202436e90ff100e4e145d6431d95760c7464083eb07f218fc79180031759161e37885818b72220c86e94b681d703ac03a8b210a7337e40018383175a18fc97982e081d703ac03a89bb137e2aec5908495036a05e437885b902d237e40018bad21fe20f441f88470f7e40647f1870d0cda4ee440380d5061a0b0415f821504de1d8c1ce83e916e505a65908abb02d61b449798c01028e3672075c075187e03ac03a8abb092a320448992b107d618dc31e863f10c61adc61a8bad0006082c6b18d55011a05a226ac66d2ad90c7655d882916e503ae0b580eb259e0c745918d231b250c7681887bd14b5071655d87bd187d03ae03a8c0081d315ac0e240dd8b621bc42fc407580ea018c06e80e901d62c341ee81bf100e520473c8ace837f15ac2e040eb81d203740df8acf0ad6071440388e111ca16c497d8afb063a172c2e68b1509ea15e404890b1163652fc0af80eb1f2d0c764088813102a3ed480c8809289a540c87f80db15da2b7406a95bc838b499ca8841bf91c223940c183fd232207ac2d892fb15f60e0c0598579162a06de27d863d2afd03a652d80e91fca2b3a074c1b7161a0f74817856d1ede33742e980e9100d06de06e88e111ca0ff42d881b7100e1d8c0df957f09f613d458a8b1b2b4a032a0dfc8e111ca18f431f8b1515ba0c3c3d041b7a5f62bec2d881790a023dbc3e5957f1eda204c56e863700d240646b1950315d903a627a8ebf162903761c98b230dea4e0c489886310ce21a4813880920b61f5c06e8b0d01d2201c2b590ff21524f0c56e8b15291e2bb2074c501038a4aaca888b1b0b0214e45bd40dd81ba03a452d95651646244c43287f507264e0c0748a5b01ba201c280930d01b603fc58d95bb1d5d03a62b68b2307264e0c489908310ce2c3482d8f6f100e244c43187b9101205e4640947921fe0dfc31b8b1515ba08940498003061e09aa06ecacf21de2c8a031c1bf01d2018c03a80dd12421214254880709aa39e42d981b7186203b637a901281bb01d407481bf00c624840da85b301da201c22c881110261efc7ff9019039e0734378870d231a02f409f866d0d6e0c7440c8ba104160e1417e80dc81db39e407644d589f613d461290a5185503b64d1899f030616cc0db8c310dea40c44898bed10ce40e482d8c2508b2201c06a903322860244284815f02b203b409244598b664aaa0dfc07501d206fa208d1fb0de219f444143f19ffe406464b41bf924254145b041b787d60f7461840e980c601d407481bf036d07fe09f8710837f060c1fe81eb254a166c7f59311036a16cc0ff9565100e1bc440f92fb10263aa47ff94890dba45e44a1813f10321c440df41ff83060ff40f592fb1d520e0c1e78df8836f01d403185b3036e0e0cac987c506c207fc1e782ff103e0fc44094361ab2621642d9950283ff40f459f41b7aa0a06da074c07500c603a40c19137103e2054404856b0b6620645d780032846429c61b40e9a26e54145ba406d8a02266a031c07500c601b480f8815211620244099019209216cc78b899d13422fb440c933f22b657145d0863b0c721cec37886b90e1a220c3378697090a175c17e820b0f12202c73340dda7660dba036c06303fe01d2031c07501d206d4031880700da0c0c001901f102a422c4098fff0b6618040e780a982163772036d01f102a422c404881320323ffc2d99123267e456cae28601124e24ac35e86b90c7205043788d5300da1c32031c07501d2407c40a908b10263ffc4088fb50ada03741fd81b50b66040ca9481010822018c05486f106c10fc680c8fff0de20fc2054c5b30726000c93f88190151104680f88111f6a41244b1845923f641c474286f917e90d868fd836081d31bc42d980e9100e12a428085d11512204c40a8fff203220246a9870d017a19b424a909d1032135454b40e9915e22b406e85b3060e54a455c84f5092a10442e6876301e61be440a80d3156a1fa4091863d2595037638c901f102a422c40488131ffe15b40da85b301ba161c0748063100e1b7489d8bd922b6448c300863723822eba031c307263203cc3ae817300060654031806926390fc68bc870b110a06d41f8839e86c3407c40990191ffe20443df9049036a16cc5a59503192e45e43858b3f06c20e7a3aec30701e657fc8e281cf017a343c09480e70a0a040238ccabd221229bc2d986f5115e22b448983eb10ce40e482d8ab51e321be61fc83070f411b760da94b68b9f05e49dc458f81e636ea2c3c3f901d11356ab68a7c882316cc93a8a6e87e309bc0c4436186261e3a0ffc9211559037606e8c0320922af2074c5b30b9e20447da902723f64cda06ed13b20622a5a03ac07501ba2c140748b0d20f6520456740e991c223949db83f3159e03a440392c716461bf42d88c871cd2140440c881715f62b7441883830792) (q (ReplayFast.packedGroup 6 0x2cc620394729637101c39a8407216a29c47348a64962b0bbc9d64b0d908a435a56ecbdf28462e22567d0a91f5252d246ec5650d7e2372424c84921fd1d96338876514b52af636883d31e99210e7ab88431eb52aee2068fa91ef119ae380866a8f2f107c3cb4ab998ba0a646814987a2ce31421a5c34b130d213637e884c8c3b0e0c30e4491804e124208bc11718c5181e2fe860691bf03ac586482d8aee20b2108c8df04211a9e0bc86a6956b15cc8cc4aad8b76568a040c6a9010111761188cda886f10dc22e4aa38af23eea54bc6a923b92a262da94ac94fb155472748c98ae62322537c1fb275d296e2dc8cc28f870f743e14107994a45fc0848106945b14bc1ac90288fc7101c3f14a138d5e3eaa1b2c80506ca14aa344c6c10a511196223846488f316e420984790f9e1f4480c88090d1254b20a9c6c102a6051c2c885290df620fca4a49c3880a04ba4e0c0f312563e624dfc6fd0802193c7f083c0937b183432445719f1a15c24ddc183206621042bb81630a5e26e41a3919a9373060c8198f64889316e437891791aa606b41ea839d027e02f4189820b04de11224d1c2fb2099268621d843d037111de0c18f74825f11dc097430b86164c124cfc0f3080a0c140f4859b1f310d8e15f8363057926766ed8deb066636b24c3c3a120b1261635b8d76930738946df82310889260635b90bc8ea309e43a8482d82c226c21e1c3bd26460f0a3a6d17718091a7634e874d105a163484249658fa654da088c3ff01fe044427241958cf60652310c1c107fe188204fc09f1959258e83a87d28c4320d4910453182b6058490f444f889e14c22cbcaa520622a620cad01f102a422c40890270f6a15b41f281790c424a741bf902328aa0dec0ca81410b2d212e2cd81af10950fc63df881307e20e724b0c4e50201214e840885292871134298492792864a740a3892692872a9c7308a9a925707e40fd82dc924f3c5c5f349098f5219da472c6eb0acd1d0608087048e7f0e14047920888c703fc7c5418987ba06d43e0947b0311103e1f2913311ca103a0bfc73f0e8205fc2318540920f061403c81aa91cb1f342c8909291c707041ff92c291c303fc50b475b9f0a2d6a072c75b01c9237e0fc81f704c5237696a852288833ffc3e0844091a719d49bd48af8a92156c2774751a9ce500a29fc54902be14fa2ebc5d70ea122b620286a12622040469946a1880a1a8407f855b03d522166b48e0b0a3a3852434c72d0e56156c97f4865a3d6100c2ad91ca909b100c0e083c6897f37046f2823d195112ce25984bf0b5520ae15d9461057d1f4e34281012089110680c844084a70c6c1294769827e549a3b2d0dd0e111d7e6088c15182213c460d46a381ea234a31ac39f05262372224c2bd109a0dba220c1ad2b3a45e20bbc5bf0ae62a14279845b0ed21fc496288c882a716e47d84113836a484203ac7f502ee03ac03a8153100e0bec0898c3f276a30749d68b73030607041ff81ed01b603fc61d867f09f213643e684128227054c403818d1ff22dcc0c18353187613e420282fb137626fc39d877d0fa21f4c404875f106242a461a80c3183a472c7c98e2301b60b6433c82cb0892044c75186a308823bf2061c77d0f9e3ffc80c86350f9a1efc2dc81b507ba1bc48bc90db1aa606b4061839c82a7054c61f8ff916e641ec8418c1c82a739e47fc8b7281871c3406180a518e21d940a9480b8b0652da3e3c5090382079c05d854b0ab253ac8d647a18b36079a0bbc17700ea2aea32dc1790b7206d437890b707ba22ac3db87cd0f9e1f440a2814106361ed43df8fff20322024845837f073a354c8c6870d22b6180402880a50d7a195c32d46358b721e9a0bbc5b90fea03ac39d87a10c6a201c0a8954716e639dc0bb8c1c8c6b1fd431a87a180ea54cc61f463581d61e8485a86348f4303ac39d87f50c6a101403a85b9183a1bc43d090b707ba2f5c3e787d10602406440487c690031a5c8ad463580ea18d23fac0eb00ea30ba3e5c5bf0c7a13c4854845b107a1dbc3f893288f93456c34b870c8f8f1c348ad86971df51f162228f5282ef2aec4dc89bd02ed1e862dc950321ea52d231ac0eb0c6a30ba3c7c2450dc91d761c1875c8f0f0fcc9b547618ade457a3aec307145918760af861c8d131a248ad4719827e20ea28ac5a50b4e0f02267c5b919861b04ab044958b4a169c981442b81b656f2075c075164203ac60e842b07e612549db8b7325e61b4479583ef187e1bf42678bd70796554413c930300060ef40e18bad065218fc3c18f42899f16e433894b321e2216442a94150ef22024661947d0dbe201c5d686370a1202440018d2a892b0f241c18df8885701d455d8b2101d63074215816b1802051c6b483cb17ae16e4338849525e643c2215c0eb00ea30742678abb092a10ac39883c90a2910ae84b81730856000c5d690ff108e3f8c9dc95a7100d133e03a8b2116e6133c60090f31575133e0758075183a133c55d8b2116e6125439883f707921c64403944b28562eb238cc175270a0c1c5d6863f22c643fc6378c35107a01a42848fb50256036c8d944cf80ea2aec59084cf00ea03ac60e83c91c2d19f61b6911f057d133e0b5930f180105b62dc86c11cbd03ae075807502da19f45eb83cf164230048188c3f062a16e40da89bf13760e4c979901b0f8e2dcc95982e107b6) (ReplayFast.packedGroup 6 0x202417a82ef070a082c5738ef285ef086440f88111f6a3e1404082190b66030c40c8b2a85eb08644908219103e20447da8f8505ea020410c881f103a1f5c06189f527ae2ce217ac219103e20447da8f8501860204177840f13ea0bd4595838505fa42e217ac2f50431020610c9073080e0bdc8b7840f05de02041f28219103e205440492af00c50f962ad838520510bde20780c305de0bdc10c881f102a20242b583e508924abc2dd8b748103102c04042698d6e1afc2978074810302049ec91050431020617b82ef0432207c40a88090186103c1ed932b06420f3435484331d7215ac203873b09de1bf48b78f930a92155c34287d30dca040431b8845010209a2277c56b08931b841f286b70a5e4abc5ba440ba0e6086217bcad504310bbe06182ef0432207c40e87d7081a0bdc7e243df8fa60b8a17bce6904310bbe10c881f10223ed47c28219103e20743eb910d0432207c06188151012204c7ff85b30ad6101c177916f0a921b5c37086b71d0a212c4df8f6920d50bbe7348b4e843354cc10c42c385e22d0214fcedd0662399a10ccff9053e0864061840f080e2ddc4fe85b905de0ba41618b59036a1bc41ee8ff516e615dc0b182f716660e1427781730f6e42dc18987cd0f9e1efc7ff901908922c9c8c642c3880e45bc2ad82c305ee2cca177c0c3043227f45bb829f081e0bbc5ac83dd1fea102c1ef8b7285df030c2dc840f080e45bc2ad82ef16660b0e04788af0fb20b0a177c0c3121a103c20987d110124abc8908b73173e2daa161c13f16e61fe48d2429f84320bbc7fc852905d2101c061890d122227f4161873b05ee0bc47118b331682083c13c829e8a534eb420380c3081e24344888b4d0d820b0c98d916f16e61cec711915d222e15bc5998b6b089a1672177c0c31ff22dda10ccff90432030c5c08b5885872d643e18b4c8433101c0818219081e1cec17d8e071bda385c1c283cd062108660618ff9169a0bec360915d082615bc3e786c11f3e444c5b98b6b205614a2061d5330185044e5dd93d51789030e0618b990186103c0898219058639e41a981010306101c3be8a2f1d721bf4177862114160bac20987d1105a20249578806858739e451284070f8e07044df916f26361b5c4038f692ab1086620780c302260b0c1a98407043220cc177c3530202060c75c86fd22de14fc310421985de39e4143840704320f5439d90f690670bbc06284130f9e2d2c7ff8d5284330d4c08084051cf20a1c0c185c9080e070475c86fd22de20d4310854d0e760c4409791490432193c2ea834112390b0e20780c302260a1c06282ef008e101473c85c9080e0f64161873b0e5215246a38b1525e62af2161c3d91cf2070450b89bf0baa0b0c53b4113938a271c0898a49106626ec39fd5eb037a03cc0c190330e7e41fc2a38e749377044c52489c52bd6166c4e38833137630fc2b29119176120ce83d8c210f863012089c83305de03144e389c5030616e4089841318421f440e083ff1d72202459f9220906703146028e35187e040c4e389c5050e060c20383d90e6a1f0c6a38c21002e062641681c11d85030e20780c320f606245d08e79103e2054404856b0dc21adc41986bf03e2201a5d0c40506a6207c40a880910263ffc2b589210dc21adc5d08baa975b427450e4baba13a1afc5f14ba1820216cc0c18577109607b4734894d0a6241aa0c4d07b17060624490927683132e0c35b81f103112e0e40f8815101256e20c4c4070e6a5242061c40f20f62e842078e790312030c517877d9fea201c85b83df82c615dc2dc87cf2032521482040c38efa103c0c483530f9e40645a583df01852d2e3e887e91012060c60d92af183a058c5a58b9b0fb23e940348c150ade13cc22d86e109061adc21f926e96971f444049121100a30520c4ce790f8e10142038189178a0f445c141898efa1014023840707a62d2c17e94670dae101c1e987d110121f3c2dc92af17561bc40c44bab8b7240647ff8be5183a436488a813f2ab12d2e203838916952e86207907b1842271c4e28bdb03062e0452490332bd603cc18081bd217e4c725c0d0b70fa2202495780c2967f4abc4168c3e923b34247ea891c96370a1c144828b1b66498c67a4b158b76410a3e3c7c71449192e306864a8f8f1f0c517440f881e101c3e38b1503262c6c5cc8a62962b101c3e3840f032629c23e3cb15215e1f1c552908316291f1e58a90af0f8d2b3e37588828f8f0ffc2078b3f116622dc3e38acf156d2cfe58a8b1b215e2a2a58acb1517022cfc5cc84051636101c55283dd0e760f5479e4b81962a2e6420390b5157d2c5658d8a8b151a101c49090b51505103e2078b15103e20743eb94b5162a207c4088fb517022c6c7c28a62962b2e0458a4b99903e2e3640e87d729692e065c0881f103a1f5c2d98b1b296a551c4e64b81957e394455289db16362a2c06282f10efa1f3c3e88fff10120724854813f156e044c2db880500e9103e8578b1b1516276c06282ef203a160c2074b1596362a2c4ed8b1514e12dee245864896372c6c5bd881f102a20242b589210dc241c435b86bf153e14ac03a4b7b954a16e485b87cf0fa23fd47ff880900ea414c854813f100a2ada5b7c3cd1c2d2c6e0a88b1a96d31adc5b0c16516af16eca314b4b8e763c9a59fcaa712422afa58dc40716360f34a0b4b1b9636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5560aa82f586c60a841f282f5067d11260c0884087cb01ac1f795a714e10a861b182a1144a01ac1f783e505420cfc51242a1812e0f941b1844904120cfc1508b4c867f08241b18097050e11e498d80eb0b76113419f44798542082219fc6c122be45c42b7885516d61ebc40488050dbe04fc31b833f04022ccc1c383031cb511362bb908125d2574a224c4cf0e9910d60b38b9687cb276c1b18097018a2a6410486c122e221643fe911301d61b048b888590ef2072409f88050ec22ada104c05104122d8c0c9805104122d8c1b1809707ca28e2215c5050956527c871420980a22abc1b1907b00a208245f744298dd61afc2b2863d1cbd0f960d88b7f06361dcc405436386c60f9455f441d819a21040c08185030d103e32882011d050f9660280511866025c1f28a49081e301436089c5012e52cc42a88090dce2e7c61c440f81d6444c3fd88552a610f96360876486c701446198b77157e0a869db82a0812f025c8bb8c0502a60d8a1e8c27b1b1e0b8a1b1c09706c62f6c17a8bba86c70d8c1e880eb07ca025a205c0bd08550f96895874c87a3025c1e89439245e01ac3a643d186c6025c1f2840f07960fcc13c874f077a102c09f83d0881715dc205440f980a1b042dc8577079606c41f982790e9e0ef418987b1027e102e509906887cb025c8bb8abe87a306c418d8b7f0ee644521b1c09700a245dc6194341866a0dea18dc3ef1f1d0bd61f7806a85d7063417542778956567a089c68f22b5025e089827705ea2d3404b818d0fb9025e602831b07f2025c5f283eb1e45025e18d8bbb07f256dc0e0809706121cc42144097944a06345c7806f19a209e404b87468637301437585b9177625a44b683cb17ca06d41f5891310c21f0480c81ad073a45c4386831b0bfe195c48988630f720fac0bc8c8106fe563430f823b1e1d0bde2128e1685eb054c08942ef8d2e3ba2175c0eb02d605246cf4277822601445f791d71865081e0e18fd682270144103848517b62a2c5a093b7178a06d40894207840e09dc1508b4d16ee0b0e8188b5885430554482859b037a0a74aec80eb05420b0c47a8be4858716e40a788dc8543308497e8c04853b26244e2903112d509de0288bef186608268188c0c840f09e410382ff07e60f2c1de831304122d345bb86c122be45c429d884f0f6a409c1be91d30433089414e420984f20fcc1e583bd0e9e4e2424a81c1276e238ca928abf15321bfc13b915e840f01445b1907b155d07d61fc91bd01fe45f20d9d31b01d506562bb8ccd016505562cb8abe8187107476f40818b72402a035c5b9279d01467fc815517320554040806b01860144203891512424a7499f8075167204fc35b916f0a9241aa0aac0c3121e242c0288b4100d60204203865b16b245bc2a4815480d7020420380c300d60cbc02887351c0e385c1ac835707aa0d041aa8e3b1ada0e4c6fb8dbf028a373430287a30f120824103852105d611e45bb40c38186014420383d5282d030e83e81730a96030c04092a100ea207c40a81410101030e203907d0ab645bc2a580c302ab52d4040891500ea1f440a0c5bb251d030e028953317b501ae028806b103e20743eb81b30282030ca5a8b36828339440aa881f103a1f5ca5a805112422eca061c081266201ae040840700a201ac1e880c280d706cc203806b216a2d32035c05100d63944161406b8102051c2b9876c80a301ac490806b010215cc2038e6302f222ac85b83dd027e05040a287cd0fa22aec3da880921161adc1bd837f03ea1b943008313044a08f4028863700d2065410c820b06e2099c39d82ad054231a46358dbf19fe37644648207014a10d48e34219810224cc32d4195810225b432d406b80d60a1c0408573080e05e410c881f253a4cfc33d92a11022205440e814500ea1ed4404908b0d4e1f5c372860107b618dc03482ef05ea065420982e90f1e123c1058267044a0df46e687a30f12080c39d8dbe832b02040bc92a100ea4cfc35b881f102a101c39d81950e5215242ad87a1251d06562cc85a9032a079a17ac081031a3e82177c08102f20634203916f0a924a3c2cd946d137e2cc418984130e460df41748225280508660408ff902f2101c10c898913162d640a98915080a2f9403a82ef0e7604bc17a847b03ce306c2a5855b0e521cb42cc867920ba1f2c2268c1485eb020448a80750b3606bc2d486fb0e5204fc3f742ef8102245403a85b90ae61adc36486cb0dc243c48ae87d3107e19b41748fff20321c2c2c886e9039e1cbc05e8b8504fa0d8a10cc081080e42d48b7854902a624545a68075079a52eca368df9068e4e1a0cac0810a9605cc38c906882ab207c4098fff0b66020433d8ad5028e05cc0aa40c3831a1f8a035c4070e6a0a1c0408573031a05e4061881f253a4cfc33d81951022205440e813f028205147da87b51012422c3eb81f522b6180431b80690432249c3ad8991131e263420982e90f1e2e741058267044a08ac1be83131b9a466c3d587a30ea601ac3c48a31040603cc7838d1128f2558c6ad4219880e1cd45b781b38102101c39a818d1661030e06195331841030e06184070e6a2dba035c81f10263ffc2d98081021601ac0d981ce818702040a995331809020610c89210432207c4088fb51f0a0bbc0408219103e20743eb80c3296a2ce2177c40f05ee08642b5881f102a) (ReplayFast.packedGroup 6 0x108c20c85b906aa0f2455286f12a06213c7da87b50f7e05f41f4944d073a036c13786f88d3b0d540b483cf0792267c4d883fb0d3a257c1c090a1091e29b4176863f0ad619c427a912e93633434538499f879205a41aa899f03aa16e44af83811032123a4cfcaa507f60c1c4af838114fe0bb483c49438ce222463ef8c868edf0c1c1fd95ff1a1e22b2228d0a110b64c621aac16908a20d5234ec0f72a711146228891501d60f3c1e483070ede1a74aff88ad21424c64006885b8a96267a3b7cc87102a422c4098fff0ada16e40d88175233e073c06d80bd2602048a34ec36520e22d4a228cc87102640647ff85b90de2354c3868299137d0d562dc816906aa19c43fc80eb07920d9460a863d08a21084a948c1b0b7e116c62a876e88a30f241b28c150c7a19c41e48365182a16ec4c4952907f622443af8c1b08a21b2c22d905d0d3a1524906435586aa05a23bdc3fb12be22441ab843686ab16e41aa80bd1aa61dec42d950286ab0d542108cf30ce2250c14a828b1c0636c41528dce92871084aa5435599fe0c1c4af8ded06aa0a546df4891aa520404097480192ba24c229ec575128510de2dd94c282d305a42dc83cf079220045458a83139a22442de8501103e15ac0da86f12996459406e88111026205407586bd0d7219b43378fff0fd20d942dd8d53150e02f405f863d2a1610fc240853d086e1f82400c3cf0792200450c8a11299603ac1b29071142920061e789b11ede205440488131ffe14042b683c9122a03ac1b285bb131e2efc8b280dd22f21adc09f906b14261084400954a94271524715926d25e126c61e7891501d626461b28990931f13fc03888090fd2422c4d841698792284c4c785b902d21e9e22c88131ffe40643d34169879205a45524a1394120f242dc86711426407c40990192a061c2435f80eb06ca41c45154a138ce216e41e48a2f0ff2540c075885506ca2024a3c8a3e94130bcc4dfc7972a9526ee643916509fa01c440a87e92116063a4d8c18f0dcd26468e78bd0931f276c4b689d0931b54fc80f496da9aa54f24b5c81510120bbe177915a92d3101434280ff264d25868fd8c08926727944f1901b13b9249e56591fb160524862009270908718f442145878362161a48fc6790f95027602e809c923b1bd41ce491ba6fa0b8a488cd211a111fe635f87f887a324ac1e88020921b132415b84ca91eb27dc02889dc91c72d740288aca91bb28cc02889e891571d840754885832629a2439cd8d1bea0cdc6d74853859e203a121cca91bca090c6d648418982380a054ccab015233ca19fc513067d20ce80c876c90174894a3b480787d64b923ffc2d526891fe666290ce8fdf496c82047e387d237ea3e3c63f19011ede9888d3283eb19e40fa466baa6a1c522b8c57123f1083e46084011b0654dc3a886d711a619ac46985f7041e522a3d8c63d295d1ebe1f187ae8943101407987a11256034425047af8ce20bc49e1904f0b0a51a23d5c05105e20bec4f047a382a229923d0c0f31fdd1df6200864e8ee70fbc8c4476d8b6a4a6a3b0c5b50d7e159486f475b82ea15b48cf44918c5e07e434284908ea71d4c47447579d8e35fc28e8ece8ea701444d3474d887610f44b04739a862434a39ad5cd19e9066e02e819b2ba9165e2cb8e5d1996090c7784727800a003c06c4447888e3eca391c28701b11c6677b90be8df7221407541b98be210f43e981b88d4f4d6c193467ba862069232dc5030c91188634d8e0c8c0b000c1c08d1c8bff1afc075410f821e38322cec2971e81165e2cb8cbb048a3a0a2cbc241047e335a294cdb3052e38420dcc43b0371124616b814a804f009c3ab8490818f1ce4063452193be29340388ada89df403494d4311850e0c42039c3751e3501be0378a6b00e62982037c06f10e5133e7f385aa88f3339467b851d19f90f962ee85eb0ced0d8e6eb8deb051633f2175cba312360a2448f42a18b6e50b43ff87fb0ef621540e8859125350a7635f8c0a8413059ca83942e818719c470840979bbe33d414a8db280d70a841b1806b0e62010c175809704120c1c14e80c3085908260c68287144a03146a383e5041220121f2ca25031a2fdc0388cd9006e470c06c4363854201445f740c380a20fe45f74043812e010c03580c3050e0f640758149031a2822061c06b012e010c14383d9084203ac0a4818d02d6359a021c0c3012e0a1c1eb83d9054225bc4b5874d169a0fd48c59097268a152cad3921f144a031467f85bb0085030e150829d012e0a84035896b050e0f641eb90970a9610649a2918b0842063483780c3027e26c490f433fa9c62422161c29919e508e611c8e468543054c03542098e4e4782061d54b1ace334c0b38db1007e0a54679406b812e082403582c305ea2f940da82a1153225ac4b78363122621844338fff0f0a55945a6944d01b6030c5c783871a0e56f409f80bd03a216dc20e80ea85eb0a1c1eb40c387de0bb406183071dd6106c77c40c39e4e030c79142c380d6082454c93b700d60a763a68b4c82ab24b410d8045034501ae23c815505ea0a841048363012e0a1c14e806b070e4c6c19f80eb040215dc24a8e8908360f9473e9439058501ae267830f084e0f6c03544cf850e4c6c0758577067e08047388495a5ba214c10d4479812e0a1c17a83d687cb15dc2e481830db632da19fd0311735)) (q (ReplayFast.packedGroup 6 0x23d22e1c81f102a422c40488131ffe20443da8fb50b7201440d88a5b22e6073c43d887913a605140608175014246ca208c05100ee2abc14383d50e7619c43fc8c2f03fe064c5b180f310c907fe0288aaf1472473c059c365184d01de03b80b303fe0f3c57783c915ca1bc41aac11d20cd07fe20883cf0792170c2dc83cf0792207c1aa8813128224f459c8fff07fa4a940c18feb262220640d784df03fe07321aad16529960d5413445c3928e2f144a48b410b320ff495281831fd64c442cd871104d24d7c170411d8d6e1afc08e4411879e10442e1856b02e2207c9e6881526be453a2e1c3cf07060f245e283e90b3242c49e6865126be3cc420c8f288b3304fc0b18a4501d510460d883cf07060f242cc8171103e10444088fb5207a28440be919524a20f6c5e086851dda1cba2ccc3cf07922f1422bc5d7199110462cc86e904d2419a0b8c13f02c645cc0b880ea86c316e43d340b3816601dc1e48361160e16c4338841113ca170c075816327a242c456c84571605170e2d886bf0e12216482d87fd0b9650b4aee8b02882319c41e48b070ad616c428085cd1026406438486bf0b8603aa1b0c07701661bc4208845106c113fe09f816325f203aa1b0c61d0de223a447687630ce22b441b093cd15be0bb427f44118de21144208469f8b621d0ca9e44118de202cc03b838313da19c41b0869f15a2060c814841101d51a7e17984ff87d25632208c5650b6a4a6c42a8809241e2c5c9e390ff15bd0d8609f8163073203aa08ec1f101d502ce208807707060f24059861d023a0d8434f83fd030607ac8ab902901ea03ac080875f01ce13fc8ce469f8792104405980770c3a04741b085b90ce21a7c075816327a242c4595884510a22d4a34fc6bf0e12487442c8b530ffa52ac858436196b2262c4c48762823b01dc059861d07061bc408e836107fa060c0f5902901ea03ac08092f901ce13fe09f81fd290d0d8608e856b0de201dc05984110b720d84075816327a242c442286e5107e4064a80445785da53b21b0c56b0d7e405c94d411d80ee02cc73c811d016710442dc807707060f241b0845709fe0ff4952818303d6166c0d782690b4a21dc43a80b30af2487451545a58b721dd464344ff9ade27d222bc38307922d64517898b13120ff4952818303d619c4179859b0b5202cc13485490af21c243978c1510ae19e43d8436186c201dc20885b907063fd407581632052060c4fe950310aa215c404883108ae2ccc9e38b6b0c7a13fca7a4457a2420d945b5441183aa01dc1e4876f0822115c40f8813102a3ffc4049173027e4f34880848e88af01dc1c183c90ce22a24075816327a242c45cd8e2f0ca20bb477184231e61047603b861d0b720e0c1e486712a06016c42b82e9082e108c1878831091e18fc34f86a50cf213b4396872b0ab6482c2cc85a5218a40a408e84568ef750b4075405b87060f3c1e486710ef603ac0b1857727a240a441090b1130e123c328805b1c5e2574176822f223a3c023bdc6710a361afc522813f21624f34717848f0ca20bb478091611e051dbe03b876f103e204c80c86710bae1c223b7c0770792104451787650baf09a435f83558b7603aa0b4c2951b7901de1e7816900ee293c1e78aef0b620f2457288c511860d5456185d713c21d8c3f786ed8d6e1afc5b080ea8baf0f3c57783c915ca1bc47b79067102a1afc07583650b76263c5744355879e0f245728fe515dd01de03b816906aa297452583c914a615ac2d8953d10b2416c2e685cb0a0213d452b89c9214a29621aac16906aa175a227c575089d175e1e48671160e16c42de88cb119e321c4488811102620542c486ed0dde4064404908b0e121afc35e80eb00a6170e1e48b0705e653b41b28b0286ab1bc403b816908a20d522c7d529159911462d8894286ab2b4433888ed11d207144f68763079e0c1c85080f30ede0e044208dba838b19c41e782f3104e0d540759161038a1afc2118e3a86ab0d942dd8b170c7a13fc4c7882f29e9071607591610d7e37aa03bc169079201dc52e896d14a501de0e2810302d20d541e48b07190e205484588091026406440885b11196233c2e1867111221c242c486ed0dde1af4029c81922b651e430095c5119218e401280530bae01da1aac3fb0b1e412a0e2c17502d20f240e28b0713ca321c40a908b27722b641c08d6e838b05a47f28a0913d905a60b481c506aa0f3c545889511260f24541845114c61d8c34ed4cb22ca2da40754451879e2a2c1e4903d15050d560b481c506aa0f3c1e4869d079e0f2448a80eb0ef6250449e845116711dee1e7891501d6407c4098fff1aa602f43b7836520e22cf234ec947178a25245a08c8921424c6442d80ea86ab07140b4817503620f3c2dc83c906aa15b480f919f1022204c40a87b51ffe20248459173039e05140518fe5127e24ec050435587f60f3c1e48bc5122a03ac1aa858f88421f8a1aac3cf128e1dea0e2c35502d20f3c1e4869d084607142c788b28df303d4351855903d5163e2b585b90b1e228445286f914cd163ea9e885920b6173427684f5116e57fc2c788ac916f54a453648b394e222cc45b86f98ec6034c3b741c58d3a0d540b486f9190e204c40b8fff203220c48b9813f08320f24338953d11061c2437486b70d7e54a40758aa106ca41ac54f8549211e071237cc1b10d3a) (ReplayFast.packedGroup 6 0xcbc118820b070a39cc6ca803102ae1e34101407780a229742b983dd216e1f343e887b51012422c8c186e50c02089411e863700d22b7c17e91e2804b012c2b58051190e205440e88090fae00940a18077017e52e45824077880a26b4025805100ee09c49e2873d0a7e27849ee8412817f058c2bb856b290a1b82012cc87103a1f5c025805100ee09c405f81310096321c40e87d7017e2054845880910221ed4028873d004a42445294131a16a2b92012c04b0ad60144197873d14a6456c7bc905502f21804209863700d200943c782e915b2082c133822506fa37340988fc28287321c40e87d7017f42dc025c077009609c4242873d181a2c3c0bf8c2f0d7e3b4403b804b02fe30bc1388485161e159439e8c0d036a1afc8038143029a10140bb89ad14720d4c61685b9134a26a40e780bf0aca1afc28685bf0de24a6c72f884f10b221543fe851f0bf6094c0b2417f80ee012c2028177135a28e41a98c2d030609c4242873d181a1bc458785b902c615dc2dd880520d614b461386b706b210fc2b784f308b61c2c0d4885900d21fb424141658f7e1f84252817f0f3609d41cf839d06ee11842a0404b80960d4c08084050ad601dc13884850e7a526440a880902ca074c14e86e083a701dc4bc81f10d961cec09741658ad65264409901910221efc02585b100ee09c424286f120824a6c44886b70cda05940f888de82cb16c480c90410d6e1bc47ff8405030601dc0da91791aa6018c09f80bd0aee49bc7c4884b28ce07b40e9816503ee07ec15e41d38596125a0b2c3530202060c20293b31dee488410a8455057a09f40e9404b80ee09c424285b10ad61014a4c81651022204c40a80f306021efc7ff90191012422c49583570de2410494d88910d6e1fd4336807704e21214180840501e624ac988804b11ae2954ae2813f063251e4585404b8de20c0449581b522f2354c09f80bd276641d410b82bd06de09ec1c786e50c6e012c034807b0c02229a025c04b0455085e495821705460f7a115c20b04ce0af411582d104f62684010404b801a085402582bd06de115413e838f0bee08b413343578e7a2a744bd8f792b8a1adc14e813f063251e46034165990e205440483cd06ae2a744bc8a29160224547bc88ad0ca61fd435b8165089e301a1abcc87102640642d886f120821db435b87f506ae235452a89e7115a194c0b2844f16150d5e2d886f1112219b464388132032410435b8fff036a07340e7813f017a0d5c5ab88ac86af07f40fb81fb06de0af417e838e82ef01dc1388485079a303458781b50b72064c55789ab134e433461781d90d6e05dc0798777027e0c6461384050e7625a4434891f18590c6629e873b138505de5578b0f134e101451c88ad0d4205940bb8c2c83b3496c8c64177889e309c54281770ed6036c7ff81e903d6152c42541938632064c028827115860f3456394d303b10c661388193290207660288ad115de0f34a41419383260c641388077090a0f340ec8b51082245920ecc319190e205440488131ffe20447da81930ad616c40ec827100ee12141e6903d160206c40e69195027e0f6c1ab86e928ce22bc87f848e86af09c403b8485079a0c640c9903d160206c464388131ffe16c40e6813f20ce1adc863829c83270c642d8827100ee12140ec8103079a064c5348b5122ca1bc435c86bd1122321c40a908b1012204447d88ff0b6216f439d8c690cde014a18cc1d900ee07fe0c98b6283b309c403b8485079a07fc64388111f6a0c641ab8b5114522c040be81b12ade076492880db07b62584342873b264d0d5e6438813203220447da85b1208247ec208431984e201dc24281ff190e205484588131ffe20447da85b1079a0c6454e8b5114522c048d98601036243e218ccc87102a422c40990190de21db43fa903d13ee29a4542836511c507fe03b8271090a0f345b18c0d161e07fc66486b70d7e07c461741ff80ee09c42428b0f079a30345578c8903fe30ba138c28700ee175caf6827106321d0c0a885d700ee0a1c1ea875f117622f41ab475f93ba544c64347438bae01dc14383d5063209c48b7855b0dde237c396c5bb14591bbe7458c868a7f070423d81010a7d0c662eb828700ee57b42eb827100ee2c3c56883e30f4a10342c285910f9e40643b6870b06322c822ebc28700ee0f5485a85d704e205445688b8d190d175e2eb8077050e09c41ea8193216a2b222ebc5d704e201dc52a89e70ca64934585836511bd175e03b8271161d14fe37e81c1080620d40c18eb922de14fc90f44118d6e07c43f543579d7201dc8b780bb0a92156c85f81a506ae06aa138c077050e0f542088fed0dde15ac03b873b08220a1c1ea85b900a22484200810104e223f45af8671025e13d42e6881320321c2435287ea84e301dc14383d522de15242eb86ef0ad61044aa188131ffe40648b9813f115e16e4028867110321c2435b906b04e1175e3778077050e0f5420885d722de321c4098fff0b72014452d9173027e2064776838514091bbe03b867100a20a1c1ea84111356269c39d8e2300a21a945448c2e8d4b058c21b45c380a22d8c3388a39018a1d9471b8cff098e09a2208c41100ee0a1c1ea873b0b8642d40c981030b7a16e4028888511fe23ec40f8c690ce24cfc408881511221ae435e880921161bbc02945c3872639dc2e185d786c2))) (q (q (ReplayFast.packedGroup 6 0xf4a1bbc0251c890dbe0128e52840b00941024369804a4fb2162c0250fb5028605095c484230094162418b804a0842071c18b02cd037e06f80e286cb0fe46874359804a33e21abc02519f50d5601283688633327464f43059942390a17ec2311c350bc61c3871e85df4c7c98c859b0a9605cc41d92a1027e41a407542cb804a53ca13ec025040509ee07f8101243d09d640c8a0284e31c04929426f8e9a36ec073422b89ea53e41154269a142272c31f957f09ea13ec4eb929f13a9094e40c89ca845713b427a811113ad084e1b08a82835b1bac01281b5042606b210bc30d061e4282109cff12a5a0e7418986b70cda09bc33e42038e62385a0fac02503a71cc421641c58ad242ea0c9c1830f25063e4768051135505de0fc880082930a1c676943b13f5044e2118cec81af24644b38eda81672cb464689508103349c14d8e5680b715840a4402581ae0094040805b18420f24089405b804a035c040811301661bc401280d701020f3c5ed8b251106166442a880902ee07542c38a49060e016a0bbc383138a271c5bb83f90f6e080c0d1808b187e158c61c4165a3f62dda059c02501ae020405981139866014459240b38102009406b8abf0de20e4c1e78bdb164a02cc5bb8883109e3ed4a1c938e8167020401280d7164a16e41e78bdb0de21cc444188590ef21b740898a488103009404087370166035c0bb817f031e05940c98b0f05e2556a0c9c051159e213c2e1902723a647bc33c87f71859063e06b8081016643bc0bf417781ae02cc040817702fe05948bb8a5d02ea1ebc587417f96c60144568417781ae02cc040817702fe06ec52e8b0f0ae2268c8ac8b1d2a6a27b20bfcad102ef01445b18829155d02061e783c901661bac06b80250e6205dc1c18081160e2f145ac8acf109e216481387790e2e296c1ed95b1145d02061e7808115a22bbc33891bf10c2406408e870881030f3c29c8b4107da04740404177879e0f2405986eb01ae05dc5838bc516b22b3c0d88581109e28bc81391d323de19e43fb8c1a82ef0f3c05980d702ee14e452e882915a105de5458829168102ce05980d702ee05fc0b282872bdd05fe0bb80b301ae060c0bf805107c24efc3968b2082ff060c1f5872d161e4354617416582ca014424283cd181905de05980d707920f3c1c1820301d605dc2da86eb09de244a0bbc17f160d02ce0bb80d7016654cc58740b381ae05dc02880b3181a0f342428acf109e409c02886eb23ca57a461640b381ae05dc0288aaf23aa30bc2b986eb07d64b6405941778792035c0bb8b0707920f3c0bfcbc5159e213c81386eb23ca474c0fa8c1a82ef0f3c06b80250e6205dc5458aef23aa03ac0bf8991143105fe1e7811282ef009439883cf01ae044c29c8a5d038a27b20a4c149029905c684a8acc82af295c84a8a5881af035c65e80d700a200940ab8b09079a2bc417886710b6253b45448b1906ca2c8a0abc02501ae055c2d8913c82af055c028948115a5055e02885b107ba23bc47882130ad62124a8a89ef15c21cfc52f414d9f3a5262089c17f2141035e0a6819302ee00941e48171079e044c96386eb0b622b1c59c8a6702ae2b3c27f90b101ad05c61e783c90b622c245ad8bc702260d845538819146205c46838b9c82ef064c0a6802502ee15ac37585b1031e0f340e9418f96a24eec58041779622303c0bb856b079a2ac4aa18485102619c480c87090d7e063a0c9c14d004a16c40c98823079e1bc42d88943207a2d0a0c9c393004a053463f9597207a2d920a6c025029a064c1e783c90b62044c10b86eb12861bac2d88a8303060e0c27f9029034e03ac2bc8429177d085e2d88b09178e2a9c1b08183070628c481490c501d6305c35f921c8227085c375856d079e0f242d8876101d608ac338952d109e216442a902720b6202438a81130b9908ae8388365177d085e1e48b09122a41c40758365182d064e0c9814d004a16c410b86eb03a600940a68193042e1bac1e68a9d03e315ac09886b703e20a7210bcab120f6303a0e9c9430909064e0a680250ada16c40bb8193079a121433889d92a59064e58091d50fea41c41b28c0682ef2c4448a87f520e20d94614414d829a00943988193079e05dc0e941ed830647620e9c1d3122621844319019101254f488084de83a71bc42b590a103da074ca9e836110aa55dc5064203830640a20f6c355151905de1c0830302ed064e0a6802525ea2c44558856b0de204c4a65818f80c616ec134414d804a063c0a683cf2142064a0e9d53d109e21548138809122643fc57041938ada16c40c9953d0d3e2634427885d13dd064e26f952113c244ec50d414d8b620534a90850113362e920a6c56d2932053440a83eb101243fc5d2418f8ada063ca9f9498831f0094398856d0de216c40c7848507020c0ca4c8813102a406440482ef0e19063e17e856d0de216c4a4c8ded1026205480c88090f9105fe182838102ef0fe4217414da93240ec0a68b1082cb2c1c1e68aee82af0d844fa414d836a1bc41f88810828716bc33887df1ee504c62d89004817f166c2a589c080ef13ec27a8aa9214a2aaa038c063036a43ea025c071031d00960c9827100960144012807715de1cf4583407780960144012840504e22bbc03b89ad13da0d4c58e83dd216e3fd43e88b210fd2058c05f8adf2222201458b40bf831a) (ReplayFast.packedGroup 6 0x166c17780ff277a14c47b886d11b690bbe1b38fbf008a34a213aca0125f6280a06ec1a50aee15e40758f710da219446d38f5f029e32e2029c04b276e060c2d981ab1f46068c2af8577027e03ac7b886d119c2148c7cf88130b9a490423f8053143d01c602587310706009484f406d83fa17840fb85f30d9a0daa029c56100a5016eab2804a80a71b1c9458a30809739a406e807100da4cc4036901f10263e7c86780eb05de03743ee88152116014c28095c5027e09d4025805b038211ea177c0dd00da407c40a880900a63de47b894791fd2287a02dc06d26620374029806d0096016c280901f2b9204fc90080eb0fba1a8413aca751bfd08ae2a486d71fb905ce1f882252305012e036901f102a422c2b692a3009605cc1fc80dd0e621f7410b822b06c22ef2115c3f901ba1f7410b81c100da46f480f8811204e1bac1b091e5176d085e1e593ee82e701b480f8815211615b495181c107f201b480f881320322044813805301ba289c3758acf141e0f2c13c874723ca3e2c07f8a20809701b480f8815211615b4951817300da407c4099019102a037410b8be7231a1404025945a842f05cc036901f102a422c06e87310fba448c43883030b66407c409901912d654b20b9c06d203e2054845856d00a60374951805b943a016c0758f451c39012e2dd908b0fd21adc295804b17f101b606e8173008e01b40e0930300a6085c73483611501085e4e7822b2ae905ce73480dd02e62a6a0eec81f1066204a0b9c6eb01ba014c4e7806d07ea070422c836110222a0481383cb04f247943a38463152901b6734806c80ef053c322406d80a6037454789cf00ee03ac036804707fa4594643856b0d6e204c40a8817029a3ffc3f48831027e354c83585bb1e8a15242998a930e5e10fc27e867922a618f4085848680db014c06e89cf151e2a6c2d9806c80ef0374a658a8e80a705cc998805300ee077410b80f50e76219210bc05300a22aac0b984f52ae90776029805102e64bec54e417381ba014c038c0511522407c40a908b10124cfc8ad91ff0d6e2fb4028852b28e1014e0b993312b4e01dc06e81730fba0ff437c807109ea014c2848dfe80a7407c40a908b1012204c80c8811020616cc2de933f28f21af435c8bdf12b6255c62a8053036a1952038d01f102a20244098fff17c205e40389479265a2fca0b9c0770d42040406e81dd02e6085a137c4f509f62aca10bc0eb02d61b44967814f0d8236620eed5a701ba22745478ff501d605ce10b80be80ef01dc2b6817301ba407c40a908b03ba4a8c079901f10264064408902701ba014489d8bdd07fe0144375888323a6121433c83012809077602892a317e101de0b980dd00a22a445589031153a41f42ac80510dd601dc3519541155646bc4084173ab4e1cc42d981dd07f203ccaff9319263e0c1c1f6826f02e606bc1ce84ed1f7a3db440980691ffe41843d041dd81ba0fe407995ff060e09bc27681dd154e2a6c45c827483bb03742d982ef2062229437580bf03ba03aa177d5ff07f203cc13784ed113a2a3c05f83eb0dea4b7c0754275993609a605f80ea81bb0374012941684a743fc5c94115a612045205fc3f9263202fc98f41ad8de21c5c4308fff0f8240640d640dd84a609a4280954110263ffc80c81c904ea094c280954110263e7c134827d004a0bbc39e840505ee433c03a80dd239e0f4a06ec56d0a0216cc21480dc880b0be417b42ef84ea094c2809541102a422c4098f9f04d209f4177873d2246433c8e7807507a73fa45ca427584a61404aa0881320323ffc13484050393082c1c085b3039202f4ab6866d0e1a1c241e99114839316cc0e781c90b2204fc13a9066889f354c378870d017a1352202c2530a025504409901904d209f401285b3080a1cf420886f10e1a0bdc214c6972afd0bde17b8dde880b09a413e85b305de1cf420842ef84a61404aa0881320323ffc40887bf04d216cc0da8d5322f24634378870d017a04fc74e426984fa094c13482ef08b2204c7cf83fd004a433c03a840506c2473c7f48bbe85df0ff40128405042509a612980250b6612a440c879109bd094e129826905fe0bbc1c0827085df09f4129826905de407c40a908b101216cc40c91ff28f201d47f48a0685df0bfc1fe9319263e57fc177854b02e6166c45686b7001a44d44e0807484eb1adc1b9426984a609f41348381060609c680f856d267e1adc165426987fa10a401285b304d209d435488c10382136c138847b064204042fb901f102a422c40488131f3e16cc86780750d962064ae29479027e14f4503442987aa42821f8c17927d109a680f8813203216cc40c85f909bd094e13e83fd0b6609a439e825313a20f54208425384d2094c1c0820b0ad645940a683d38d6e04fc1b942538b66094c13e95ff0d3a22b2134c27d07fa00942d9826907aa21b443589cd0ad619c4a4c83f110260f844e88fff2032445446081c109b61c2409f827106421adc1e985f68823206453c440592061ffc2ea43f192da27321f6c3f9260d0b2e40a880905950f862d8889083370e1c0cd43df804a4d6a1ecc02527950bd601282f48087009402143d7804a51121eac02527090f4e01293e6879f009492743cd804a4a4a1e4c025232d0dc6012837086db00941b64373804a0dca1b5c02506d50e7601283d6871f00941ec4385804a)) (q (ReplayFast.packedGroup 6 0x27440198e69151d00ce44f88a3103e20543f4881320323ffc40880610a3616cc1978411061e05f4ab780db2a522a840148a9f100a1424049813f03ae049a014c4f52ade15ac2d9863d243a116c9858eb50d7a12042c48511006600a444180df03950b66025814d053b207c40a880900c2299c7f4947916a50536a82806100960a74012856b00c2012c7a29165029a1adc09f82d906260db41c08b0c85b306d42d9881f10263ffc0e7901910221efc378863507c107c62b5863f1cbe06dc4c241dd8b66012c16c881f1022409c0f881b10e62077451886eb207e43ac40c83db143a0f3c50141dd8096207c40a87310ad601842d9831903ba449c0ba83db079a123c720883b027e20149a58c168633207c408902706324cc45f386eb0e2a479433c87f717c10c6655390eb151d07c65ad81f113e90b662b5959900c2012c13e829da5f63d146f04271804a4e92129d3ff130205320f2c1e517bd07c637591e50cd62d520f2ca9f1fb6407a0eed3bb154d076e0258a670952298a0e8d34b177906e691a8bb683130494af9417b8bbe06e2092c025285103c60d88d0707aa04fc1ed92310816076a06ec025063d018637780ea809b0c3c138404b81ba0184025835300960494026803d00a201840788a2908b2205440485010ad601441c2873b031205ec84e8bdc82f7058c0bd41898a163cfa092c04d007a014403080f1145211644098f9f1816444c5ee8815101214042b5804b233a04fc0bd8353024905ee0c18fa504a5049614e873b180e142c42140f19cf2012a030c03d00c2014402680dd181d018606e804d007a01444bc871300c1037683d804a80c300f4028806101ba39a45f840dd81ba00f40288061009a03c460740dd807a01440308c87102a20242b594b91861018603080dd0096285c47081010a62036c0e0803d0b92014464390eb10221fc40788beb024a20145f441258a264dbc25185bb2ab21bfc2d540f18096238408081831d72062206ec03d009a012c028946f21d607c45ee406180c61bac0ee405380a6068a026c04d1e8a532c03a404d809a01842d9856b00a200f4a8785cd20ee2052030c5b30ad6014401e950f0b9a204c80c812521b62fa2026c1250ad606d401e804b030616cc028903301ba023c03080750aee4d9c76a8477027e03c42e68811102620543da87bf1ffe1eb440490771326265c4cc899517d2008465b86e10d761b0c18a804d07b6074419c837b07360de41cb86e5005a05ec37b861f014a1f92078c4ed184613ec2558999132a03c2030c04b024a00f42b585b300a2146c03085cd1022204c8138f9f2226244c73c8bf080c300f4025805109da308c27d80f50956139c3518999132a151c03040dd8ad600f42d9805107121944a3f8ebd01ba3cc2092c025007a505a06ec4ed184603d425584e70e4a1be203bc1fd03ee0daa030c183206618b403081e5037a42fc4dc86271b023eb4092403d80ee00f402593b700b6037498d80eb05b2196443a42d983064a942cd82c7a7c622b206ec07700964edc0c180dd129a0e0c814806c81bb01dc0258183007a0ff40f592a50b364edc2d980dd190e206440a8b8910120e1c0ca8add0ac603aa06ec04b0706026a03bc04b030600f41fe81eb00ee0e0c75492a50b4e06f42cd8e2d01b909ee31f86c105c106ce17c81498f2e0bda087ccb701d5037618a933280ef012c0c1803d07fa07ac952859b0b66026c754807701d615dc0ca94652552212a04dc0251bf1022e2bb81b2802340a40d1805300220f6463e85dd065a0d5202cc3f90f6d00f61fc803d0606012c01e838704e900f61fc8059007a0ba420f82f6807b012c02c838301364c440c181eb0b9246442d1819b276e0c9401e810301fe4ef4280827b0116142c6f98dc706ea386204dc3f9009601640c185c9232207ac2d1809b084a0b1c1b38dcb21da32d411e80dd1c65026e02593b700b20e0c9888325232216a42d385a30b36060c7f581eb007a040c2e480ff01f604049de802127c603ac04d850105b2043c0208045094e21fc285410f8a020404081810f0a1615e443f844b093a561c09f803f0aae20940a484d10d6e137c35a88d2821f38ac6f18caf0842043a16cc6510f0612ec245887f007e129a04dc04b030646440f580ff277a04049888feb01f6008401e80590136168c2e482d9020603740208045097e0c6443f810b021a142c65742d98e62523206ec6510af23f0204dc04b2322168c0c181eb0206172416c805f01fe28dc31885790a02142c7138e290d22378a02cc3f90096060c2e49191262207ac7f585a301ba0f4c02c809b04ea0b1c1b38899007608821b3c2e901b600f42d983668137026c32843d381ba012c0c181eb01b64c4401e85b30356068c7d185770ca205bc022827505d20b1c44c836785fe137c0628501230109d6398842e81bb0094204409b8f0612ec5514073858e43b2038c0050022038a029c1a70af2026c004803b07b100f602581830b92014c06e81a10db64edc038805b070e09d439883f9120a4c442d183250336117401e80731d4d00f648285a70b360fe4988930d01f603fc9db8183073a107c9de850f011600f4285890c85df4f8c07540dd80961cc484f93b7073a0fe44da405380964edc038805b0e62060c0298e17070e037413a81830b92067c36d8387082a107c8c8931103d6) (q (ReplayFast.packedGroup 6 0x44a213ec3eb257214ec8c4425385f2278a122caa502a62f920d9c45f048a09f4035809b053a06cc012825314910a761c1823484fb09f4122845f013606cc1c18a2f13b6221c2b981d921fe20f47da91fb13fa1bb4456427d848a117c04d81b3145e09ec512424588be026c58389ed048a2c944898863211609f41c185cf14b909f6583891310c6202457e86c1292a4ae2122c45f0462026c1228383031509164748b0704660e349528183115a3fd4122426f8ad616c43a28a50847308e44f2425387d60c720f8ca5303e22792122c59b05dd090e014823f9cd22bca11cc65915e508d65529435145d08ce5688b0720362bf210cca2f144a406c4fe42139d522bca08fc243023e329c1228db88423084c10882350471085e50589cb140255144f84213842232fc1198cc68423333c11a8e66840f31dc623851d18f507960bc81e483e33a04643409b8136074e1e583f305fe074a0f2c37d04321c520eece6915fd076e5399331169d075e5d88b3322ee2b7a0e5c1cb01d503c601c820881370f2c1fb8279077a230417f86a901e2026c19083430ea21f4c15d85df11a5047e1218241047e32c204dc3f70dfa4c0c0e183cb04f20ef404d88c105fe03c436880eb06521e0c08f81cb80c2053208fc11f25e637ac7188245047632cc63c8dc8823f18fc08f418b94ba50d44f6414d971e4c6c56f411f81d63dcc40a88090d7e1b7a04dc3f701e20f2c08f838305fe026a08fc0f1023e0e32078c0f1070e072c1fa818b061203bc1e5814d164a29742b981790d8242747fb883d0cf21ed413c92152805072e1e586f281e3062c184838701de0f2c07881cb14962b44569856d213a1b042d886eb23123fdc41f83db0cf24064a01870704f2091cad441cb9cd206a659291d114b9061636085b12aea487427684f515962b342ba846708c903c61e583f70dfa062c1c380ef0702000c13c81850e9e0ef41e180f10d6215d45e486790d0a39a452e8b170f962c720c5c14d0702062c1fb806a831705341c0806b0dfa0f2c0c292a701dd06161e582792606081c1de414d9cd203ba078d0e11f8e2f2a04dc57704f21d3c1de80f12b0a1abc9f9882b013614b2078c74f2ba63efc078409f80fa0184014814d039601fe37e85c70706058c1b485770eba2c5403f830300661b243658eed12c901fe460875d0dfa0fdc1c1816306d23ae42bb8025013e01fc3ec8bcd0ab606145e48685020229d40c58211152e166c40189bc80ff1bf4044807f11022a5a04fc8c107ee0e0c0b183690aee009404f80330d921b2c3e989650ab606a463e8c7905be3a941419130839700a403e806102c605341c1857707e61cc41e780330d6e07262b5916880670dcc019836c829b01f4014814d00c1027e32886d90bb2027a0a6c38302c60da41f9879f042e10cc17f83210a5e333439883511182234a04dc4c5057101f60128061005201f404d811f07e604940d885b3029a57cc36a86510b4a383c4ea8643139505360128061005201f404d83f3024a1d6c9f280db027e05343288203032229d417b817b8c42383a0a6c6d500c1047e1f9802504f21e7c21982ff068e0d141a1853301e30ae426282ba81bf11ac325849c80fb00a41f9807c813f1b647e6853c80fb027c0128029060e037c078807d085a0e04328802505ee16cc034814d00c21cc4707952904de17447068813023e3ffc67a9173272604fc6d9843718f901f6183807d010e07d406ec0250d521bf402680dd152d05362b681750ee24d22078c025013e0e040788651029a29ec707414d860e06c42d993490eb6204c06d8fff20bd03c603086d5013d037e012879f068603545c3409f804a1e1c014404d820203dc0bd4033869e5702014c0df013e013401980291cd2011c0d8845910223ed40be91952ade49441ed80db17c212ac34284eb0aae1cba06fce69013e0134019917717cd027e02680e900510136019804b009a39a45a2404d809a0534030404d806600a403085bb00963d1497d8b4913762992019c02900c216ec2d980330aee14bc0b186b7100a037c02681b10b4a027c40f88111f6a06c402585b31032465424783db061209c204fd21d177d01be3219206809b012c5a9881f0c7a4d0440a40338052012c019804d00de407c8938175102a0f6c84593b9024a123a037c0250b66104428082130ad605f41c08309274625fa026c04b053900ce13e803307f600947e4403380c200a47a2804b020600942d98033009a407c4098fff2032113c037809e809b1bc4030804b0b66207c0f8881314c23ffc80c81c88067012c0ed901f250e2054062880928f22cf2014c56b03ae550c40a8809039600cc0308029175a04740b18805243628aa014c56b2a8620544048061031a146c078804d213a15acaa188150fd2204c80c8fff1022252c5bf894f17be2f9c0be80292a522f82078c56b2a86205440488111f6a01844168577004a1a9408e838302c603c444b9495043e491c18683db04e1075e0e58033009627d4025806111f22e7c5a985770b66172c31e8813102a2024916813f02c61a245a241cb80c200cc0a6c57701bf15ac129404d8a5651945cf403385b206c40a6881f102a2024019804d01be51e40f2404d8066053440f8815101201840268fe928f228aa06fcfe900c10136998804b0b66206424780ef009900ce16c814d03ba) (ReplayFast.packedGroup 6 0x88411c81d7046506160da8159030a065411c823301363f94579415980ae06d40438253041608545688b0723f61dfc3c08f9f101205641ec813f02c61dea0acc18102b20f5c7d286b70dce2c5a10ac20b010e16c464388111f6a09c41ec813f02c60852138c18102b20f5c7d286b7243a249a129c1b5046624cc28082392a8220447da91fb047d090e0a98a2484732b4456292fb158d08d601d895c8443279417b89ee842b48ac07541e584f21ed481383bd062607920ebc1d70dd632542c2831a83af03a4584418594a6297497d819514a105360438df880af021c0c282ff042a015c56f818b02da021c17f8adf03160fd40eb4057810e053410a818500ae021c5268ae10ada16c485d955115b108560c282ff00ae021c0d6848f07fa109c01281f103eb2e3c53f834f15bd07c60148ad925f62b5a0d6c0872671062e0218426830b061404387311c0d06160da8057030a0ff4988818b005208d40149311010e0bfc8e28ddd064a4004a10418b831607c404382ff238a3774192900104a5061602b81b5030a00a40438df92a96009417c8218832b021c1fd91c4830b117c0c5416d87f2123a0a6d5510051022e1fc819280af06d402b848f05fe022c0148b9b0b720bfc043814d07b60ff411c8bb0829b24c449a819304e215dc0a680ea81172b7c56c92fb15ae0fe41384057836a06140148057010e0bfc04583db07f20fec5ac8b7702da16e40d68b4c81170bfc0148087238a01ac04581f503064644988930d1fd6166c07d8ea9263603ac9f18195044205de2f4817683eb09ec5a6408b931626245ac8be50116064a0c2c057036a07d4378818507b60fe41fd8ad115a615ac97d913f277e2b1432180eb1596058c402418583ea0bfc04391c5085e3fd407581850e62060c98689050426166c97d88e9032907d60438b07158e0fe48e2824280af07d40da805683eb06d410a81f4847306b403542278b7206b210ac02905fe021c10a83fb0e62010c218421580520bfc0ea8087238a086417c8ddc83eb06d417f81d5010e07d4119939f28864e720fac56b113607544f2863f126651449cf83fb13dd06d60439550830b2b442d889dd15a218fc280957e82db2ddc13e8b5880030df41cf833b0e12188c32b80010c06138205fc0bf154903d64298122817f406c538409b9cd208ca043c09b017e00a4043828704620b1c1c380ef070211b412240bf830a021ca478287013608c416380d5061a02fc2829410817f040400180cb01de0e041ca85b1017e08ca065cb0720e22c0a037cbe500de3aaa043c1850136021c01480f502da123c065806a82db03d404d8087030a0c34143816d0196026c04380f5021d05b6014810f004a0e0c0ab816d02f206d45bb83eb05b23204489841b10c60a7477c41b5a8720c720b6c1b50b7222c445a8a71157e50e40be903723ce46fc35e86b9109e218443188672a5a1f043dc8785123a0dfca268657044e1d2c40d415796b245dc610410f805201aa07ac09b010e00a40c2830d01ea2e6c49a848f021e0e0c53f8c8904d1043e1fe8b9b171e24d4498838d25fa043a07ac18501ea055c1fe8025061a1a84aff931f263204043b185a90ab60854068872f05720b443b3415781360614043802901ea055c1c180251fea03ac2e08a710daa54a45b5847516e1055e1c18b59154a05f448a916301d61b5460a40f5830a03d473c838c81eb026c0438029030a0e342a8865107f603d413d863f169a0fa479c84211e9d03d660a8be516b201bc2b7912102fa05b441e8589261654a460d4087830a0d440ab808701970c340fa408782ae0d441c1818501960c3456f88ed11d229743b186a109422c740438475162d032e2d88157030a0c340658101017e0182065c3fd01ea032c0f585a70ab241b42728cc11c99055e1a882390136123c0ab838306422c943e38a5c86430c847f287c715a50c861c1832114bd055e1a8809b091e08e40c2830d02ae2b441fd83e903760e0c52e85730de243fc41e8fb50f6a1efca26918301b60894a3d82dc82af0e0c0c285b102ae16c40c28fe50c7e55fc27a858e82af18fc0db957f09ea055a1a8c38d030a559411c809b046606142a885b125f60cbe0db8af68473026c583845f15b107d61fc81f483670cbc1c08383149906160d9809b050e0b1c0c2802904720e045058b9b1912473c07586d5175108e601482c7047203bc1a7c147031a1ddc122423980522e3c2368b9a830b0a1c04d81b3058e06141c089df15be16c4280924d2afe03ac36a8cc0830b0a1c04d81b3058e05e41a782390ae603bc00192b9030a0d4497d8b250d8242749598047262620fc2d687ad045604fc7bd4351862a026c20d842126220c946f841858466406c0c2423984722c1a1a7c18d13be2b5c56c8adf0de215b47b793ff0ace205435b80eb211614ac29091ba858f0b1c1c08383149a00a453f42c7865e00a41a78387058e2e6c13e8b8e869f00a445888b515322a942dc83398de206d436090db062a0b84959884f0c7218ec29b853b0a6a1ed43df831706fa0e7c2c98f0e858f00a41c38b9b091e24c45d88b8f03064a9497e859b058e03aa197c32f14ba294497d8a52865f0e1c56c8ad725f62b7a190c6f514ba15ac403431f80c201aa037c23100dd0c66025806a85ef272441489dc85b30fac489817919023bac431829d8476))))) (q (q (q (ReplayFast.packedGroup 6 0x4748858eb2823b01a408e8ac32be2055c57280e90eba2b8c3608aef0b62525c0db84f515d253bc5754157823a2b0c1f4806995de15ac0df8ac302fa0854578806909be18fc87f913f02ae20f42c884f509f63ed40ef8aeb0dc62ba2034c18900d2293c1c380e9061e06fc561821515e215ac3b9873103ae2b8a10ac18907f603a42d8821509be06dcafe8ae909d22baa10ac5b100d2293c0c4856b01d20c3c1c383d515c61b04aba90f10d323b820dfc069149e0624ab280e880d306242b580e900d22b0c0df90a1042a0ff41ea957515c508560df80ff15e101a62b681792a3e547442387bb2b8a180487f915b1ef2460c03484df0c6e0d04112830f27d508361f9839c83af0094218418995de06242429481158606fe07484f509f62bac8528ae8831306242b685d3103a1f5c2068484831312149bb8af1149e0474a408ac2823b39e407440ff8b624fd2074c11d01fe2bc40c480e912d22b0a074c0ff15e204740c480e912422b92074c9e101d22bba07fcaef01fe4b1c56140ff823a2bbc0c489e101fe4f14572891307d6219c82d8e212a765324574411d823a101c39d411d823a2ba40c494ef0e61047657789e109fa194c52784850ad616c42e9881510124274571811d2439062657589e115de06fc24281d71586135c1ed8e690b62062457141f5824a137a0ebcaef037e12144f088c307f2075c57888ad03ea293c48281830b364f8c03041f58b62548426f81251cd22b8a0ebc9e115d62bbc0df84850cfe2314461805903ae2b949db93c5149e036c0fa41d789ee0fac99288111ede49cc527882d035906fe57781d7037e27820ebc9e115d62bbc1068ac309ee0f7457293c501b6075c3d58412841b0f8c26b41f589ee15b426c906283af1f343ea87f120b64de20d6c0eb090a0144576419592a6014446341859886324c63a83af1fbd05de4aa8dd882cb0ccc6d841599b7e563c1448dd8829b27844f1858b13bd050e57f86eb0285046e294814881ab0a4c75d40cba102341204dc0290b62000470b80cb0abe15d4a4c8651102638cc7ff88450362073c14c9393013638da065cc6d000212546df8295052e0a2467f8e371bb2131c1d5833e8153044c39a409b8d0236fa043c5bb29c5021633882f329d901be6df8e37053633fa02dc1831675000602d806f029a010c02d808500de05340128001061a056202dc14d00de0004042805b0796009404385b10136065457986eb07d6244c81c886110ce2bdc80c905b22ae1c34528900f0d32563204dc0a9013605340378001010a016c1e58025061a4c7c0d793d511e2075c13440a9813605340378001010a016c1e5830d1612234452988e504d1026e0009565010b026c037814d07960094021818480df01bc0a68025008e000418683fb01524c64aff855b115a013439784a10d06021463c80ca815305341e58025010e026c119824501521f8c5a6409b829a0f2c0128029013605341e580250359032e1fe800100de05341e58025061a021c37c81010196046c3b18d2f0ca203540fa411b83ee05da065c3fd00021be4080814d0796009418680870052032c3b18d2f0ca207c406ac23512f9032e0fb85e912ba22fa037c0010aa205340128047061a021c06a83fb00de023cade920b1f5d01be000952902020fecab28551029a009402383cb061a021c328848f023604fc03780eb0aee16ec416815b02ca241c1e8895d03f21c12037c14d079600940658233148a01ba065c14d0796009401480cb0359046e06a802503463bb403c872f2702257417e82a31f7e0b7408d84cc841716ecae940f781ee1d020ebcb0914be421c57f41d3a43a2c0a0d6c00100522b1457985b11fca29442a8832e81974bec065419595fe012c60241739f9a23cc1b941658aee3efc5ff940d2ba500f655f803d14bd055e2b5957f0b0644fa087c50304ed02fe4f18ac514a22bdc3f98af8811335d473f851d1d0d015e4d7905904fd000605f80890002015c39884d2800300040d6802900ae02241058309010e02fc69881570882089c3bf8164817f0654044c001011202fc0874153a166218c404908b0f7205ca05fc1d3011300040eb81ad0112091405f820d048a054c98d86c101d60b8431e8f45156d083654c8e1f02f2473c9968bf6817f090c4ed40a988da02fa044c3fb008e015c0448221035a00040eb8057043216e41188287041a15dc11c81b1015208545f240a98a360c240438231050e1b046fd8e052ace37bc1ba8dc3047e36c41588249015108fe222885f1bfa185c6b342398b722d64487890b06722d32110c3fb00ae0c240438426842b33248fd86b70efe18a4835420d81d64c6c5a68be525e633220d6c057061206b20f2d31b1449075e02b8309035a00a20accb2515fa1b04375827d160e0f2c9db83f514ba3de40f2883c81f703ec4f64001800205641fc80570612021c13a4001832a00020dac81525020b2a000c05702b206d41188287008e02240eb88e711d62c1c57e8a5d0de20c54360857302f2476c959883d107e211c2be85850afe1ed43df83170f5a406400087e683af03ec11f826f02f24bec926865301d64cb457b40fb93ca4bec4f1408987f20c24043930d03060d4c98880fb28460404a2c850f032602241068549236e098a0c2cad1164a2c1c99d8afc82b306140da80570612021c3988159273a) (ReplayFast.packedGroup 6 0xbaa02bc04900a7107c7034049800200ac2f781fb03ee178433b9154803f05140e780c10141006e00681fb25290056340821b008203a2009c01300f2001c0d1400f801e2fba008c1a50346060420d9140801f014457e4007801a003c0384005800a4edc00880070af2006c1c38ad90c7e559400a89e4803700342bc93b7119a022a008c0050306006c00f801115fe001c489856b284655e44314011801a001400d801f002223bc00385790115007e0c193b700020ff41ce81eb2622084c1928ee48037060c98c8005276e03ec0038579000a0e1c9db80150c7e07c200ac9050b52166c1fc800100560bcc280856b070e060c9db85c92afe44bc2d7866d01d64f8c0248b15128a2ae420f92d6800b0034002805903da03ac1c183690ed201da008d3d5035e2412003c01b000e4edc008800d002a06dc46c8058802b00342c293d500290046006801101d607b400d88c700b1004600393b70b5e004400f80530d7e074a029c00d0dea0fac81c80ed11b2140427a89e916261a8c2a3871a8037001c9db81d5000a20b407585af003e1b1400d401f95e6071457b40118ad616bc36292b103a5001e0c1801f000e2c640db85ad0b5e0bba002c00503064edc1c1907f02be1874029400783064edc0008007070641fc0af861d0021001e0068183254a166c9f180eb07fa07ac00093b7073a00240058007064a084c36886c525ce04fc11487110082426c447868102aa330407484251ebd007e006806d003e060c9db8001005606341fe92a5073a3fac0f593110b36084c192806f0aee113402b8387036633042074057801a064ca32805680df0034000816f0da237541148711043501b600681ed070601bc1fe806d0f6d01be006801f91de016200dc56b0dc220f48138913108e416c07585af24e6006c9db95650a02279200dd21d0a0213d4565817113b900564668058801b007c440801b02ae16ec0808439001a10f42f38015031e01bc05184cb0a0a140c39d811d28d6026467f8e33196a04140429362814701bc00d818f003e22040ab8573020210ec26084e30e9a19e406d80852932204481391d30d0a23c2042c05100961d6c480406f8036007c2dd8881020210e42f385df021e1c74a97873b0c9202f471980a326c60ba402881148037000400f8101087200342f6801b0bbe16ec037808501b101be00f85ed0bbe01ba042c6770e3901be2dd80fc809b00040158173084601ba00fc04d003e021435f8062803f003400f801b002a34ea026c04d0e7617c42ef86cd1c7502160c7804d835a23b4000802b0ce2021400085ed0bbe19dc2fa81b5009a1cc2042c0010bda177c33b81ad0056003400d80d90b62040421c84cd0a0621bc04288da836b17c42ef86cd1ec64ea40128f48835b00040158061297a03ac2f885df0d9a003400f81ad004a05bc4b782232226053c3fd8d790542215414d8708835b00040158061297a17c42ef86cd0bda19dc7a34189860200aa0b9c00113f600aa0abc8a700a2222a08ec86f00a221f208ac87d114e26ac4cc81151edd03f633b952e81d3347c15f802a814704046f68e370146014443e89ab0a021a5c7158e330a065172051c8d705f621ba04ac6711c22374458d8dde80ff12b43d484c880d356246df402b80d201fc015806b00fe01a4051802b1776025489581ac812b00ac051806900fe011c2898bbb21e62a2c3608947129216e4028848502fa406c5e288c101d2025426f947d107a20fc41685bb20321c24385866d0b12163408e8bd10ade4c2c5ea868501fa11ba08ec9470362043c5cf8bd5143213e4860409586060252074c5770b7206c431b86df107e3ffc2dd8447124902561c3809516fa2f4204ac3870aee02541369081089a4d0c7be95190936484c7e8852725e1028e0348051090a01fc015806b17761b045a083fd2622028c5e2839d064a07648c6831510aa3c34404947d058d028e028848507fa4edc9a2890315160b540a391db109a20fc18987ad067900ae03f8069009600ac7348b36805701a403f85b30ad6550c40a8809213a014424281d11032137c49c8937005205f4ab780db10223ed48fd908b10263ffc3da81b1039a073c05e802b0146028454095bd141e06440dc407f81d201fc5458069023a0144242815709be4284a1a8a1882af00940288791090904961fc8124823b03a403f8a8b00d201442428b4122ee2f6c1fd81f5122a06b40bc91631fd22f42074c07f00d2012c40f8815101203a4531929d22b604fc028848500c2012c40295e481d3014404f848480ff01fc0348051090a0e4c01480e9023a06b42b285b707061bc42cc86bf0eda397c42c86370ffa147c21f85070c7a2f4208ec06900a212141c9802903da115c5a040e989be01442428383255a06b42bb816300661adc6d0407f80d203a40d6817300d2014424281630aee0e0c08e80330d6e2e0c0348051090a01fc0288485276e055a0b9c051090a00a45e2411d80d20144242807f0239055e5a0917717b5047602889eb090903a60348051090a146c0308bc500a2121428d8061276e2d048bb8bdb070603a426f863f234e04fc46081731c0103a6028848507ee0492034c069023a12149c580e9023a121403483dd2bf5047608e8a4f01d20c1c2b98aef02ae16c4734949910322b8c0da84de82af2bbc2d88e6910322de208ec06901d2)) (q (ReplayFast.packedGroup 6 0x17fc74b4015801a01e407c8383000208c43408011082a108400a801d0056011c39587290cba15245c28613010e18cc0758083040203040808e908183000401582010f6501e607c801108420004015807901ae03e41c180110002108400a823100560d64496821d0bb253941768ccf1d4608f47824079801a08c407a809100f2004406680d3058a000407c83830842005400e802b073a020c7e5820101820e945d340f581f20e0c0088231058a00042108015023d020e1188001005632e4a294015803a08c484d865101222e7c9e48a370421004611880830ca2024400881070a1204b2008c001002a03e41c182310106426c0158d0b015e513c14280f9002a020c1c182310002426c328809101ea15e43c183f7085a043c39c8010821f0034041823101f200541c180012136194404880f50db21bf41fb802b1a1615e43c1801d0c1a4f240878fcb14fa19ec1e0410f800200ac0698d0a81eb1cc421682cd0421020e00a80f9070608c40008083225a24b4447821b244e01041f98123085a0b545e487308107003400a80f9070600741188001005603d405780831926047c04890bf0a32066c0878cb904024d5c721410f9d06167477840f5802a03e41c180010056350c07a82310122557465c410184623302041c00d002a03e41c1801d1fbe02bc0808079010642fc7e5851901820eec191810f0e1e2ff2087c4c5034206741c18231021e31e42ca85d90a5a1b4c62480ea8203203c16784c10255005607c838304620004015801518ea4bb402481070202165c087c00d0706007403c819b0a32061a080c001005608c407c8383002a4bb40248101020f3f3c3288469098a13046b24101846203e41c18001002a00ac18293571d9503e607c80fd884e510c21840f981f2000410640f9846200041ab80f912ba10bc012801300020e7439888c1045d03e6217823100020e7439886510db215e486285090122156424c40ed889242fa060c00d033a1c6205fc2d3025502c613c802a8153308c61384f1185902866b3885f1b610236004873b1c0d017e01286d0806b39ec01a8f2e80130004076805f001241943318419005602a46bd80250141017601292f28013017402f80ed0832036400083e500560094336839d1c261cc4023808d2102488c30a80f90182002433b866106520f1c2cd84cb09da02c49798362816303ac93986bf1eed0236076800100ba017c089802a80f703ac0808001005600940a18afc80bb00041ce80ed0e62000433186770c2646d46ab82a500be106406c911d07ca00941d280fd12062f242a4855b010e02c451e813d034e0454167805d18f2048c083811f1401017600683a5147a03ac000802b004a0074136805d05020644010807b011a02fc23c8061023902c600086630cee03b420c873101fa2f242a480870ab60e948da82a501b24474012866d027e05ac0d580b118f23bcc07580250aca043c1cc80610d7e16448038afc823b03140f2410f81d60004015857b021e4c6c17989ec821f4b9c07540fd875a03b400086630cee184c8da8d57054a017c20c80d907ca009416a81e9021e0b444ae8265022a03f42dd852b0416150c34684b126ba04a408382170299045601280c10161043e00086630cee0a9406c808701f9017e076841901b2000401284c7096e1a5402f86631aae3f7c1d690650cee150ca7180a30e622f2407ec2d10163257413280250395028e2a685531fa9017e012869509820364000805f20ca3774000802b01460a246e9869b1d81028e6db869b1b71017eaa58001073a009434a84c501da106406c8001005603f4087805f0a2631341b780eb0512081a02fc00d0cbe12dc26380a30cba13142608001004a007403f80b1074e070c02f803f01c63a4a02fc00d004a1a54000802b003a28f417982e305be036c08b805f0346061c4e789e3144a1d6c4f9410f8002313c015410180c2010a07ec00107ca009470940fb8b56438c2e3868681db000406c95e1073903a60bb8dec81b3108c70340c18b76384c29940a3a68a248c0f08f828143095412582de81330cac267408b85863772042c3351c0901de6cb8f11066a3cca036c00119de00aa029c00107390076005801d12a639a4029401d80a6002c028801d00da15ac03b8839117501de875805103aa07ec0fe838511de213445d406f9bb236fc1478cfe80db01b400e805100dd01b602986a907b601440fd81fd00ee23bc42686fd117601b43d240778d520f6c0fd81f727e216c4a968ff30cda0ba402440719b7e37dc1998e3a80df1f0c466406d83f607f40d781bb078a233202bc9b711ed014e005875280930aec523802a803b0654005c0490016108c000802b03f607dc67785ef0bc20066000867680170124029800b03ee07e400c8d87122d006600580ef000210bc1ed81f7005607ec0ac400b800200ac2f981fb03ee07e42f081fd00ae002c00c8977091201c41ba83330d9e3494750401980de015c2f985e100320e1c00186cf00da131ca52937e8033002c02b842e801701bc02b8049000207dc00e800b003207e40fe841500ee0364178843480ef000401581fb00162442037c049000208340378e69126101c60fd81f703f207f44bb848906ea38fc71e828b1a0101be0fc8001005608040fe81f70b4101b6000802b03f607dc00e800b03fa392c72a833502ce) (ReplayFast.packedGroup 6 0x940d881b713fe289a0dbc361000105e60a089e282a3014c012804b276e2944643881510123de4ad38dab02832824000405380a6050401280cf17ba541457a4141804a033c098c0c500962bd2067c56b019e101c1c28051004a54cc85a8afe819f20e4062c025028200940988025028205440128b4d000a27cc0bc8b4f0dd606dc2bb8ac5018a07b435b852b20d62d2409f84fd019d07b60129067169906de012831f158905e60128b4d00c2171c012800513e605445a685770b7600ac0bc8b450dfa2b140e585a5009a164433683e082f305441c982f482a300940008141968e01445624131969a16c40128a6502f22d3403081b7265a2d22010c02500421e8c5484021804a00840988c87102a20447da8151168e07b4012916f071615240a0880a83db00949328bdc82a300940288151158904c65f88151169d00862b58025004207b4a4c95971022205440e83e7204e20243eb8a6523a6456c348841280431c4c2b580250042018437581310d6e004c96389f30a56194c5a441ed804a2d1c6428a90837f30340288b0680f746c403d40d3837e034cad383851c2d034e0fb80d2837f07dc39980d380020fe402c830701a606fa0f5c1eb163a13c458b41eb89f613d458941e59a7233a419a8d50815b0a1c05640f5850e03d20f0c28706b9032e1438d14802b0a1c00a402b850e032a000c0010055077e143911c832f0a1c0cb40e381c600aa0eec28726c1076e143872683b30a1c9ca41d7850e0f920e9c287225907461438604839b0a1c8f041cb850e2c52060c0c1005502ee05d802a838b0a1c48441c3850e24b20dfc28706c906ee1438e9283730a1c26141b5850e18620d9c287252d045e1438116802f0a1c00b41af850e24a20d6c287077d02de14380b683570a1c74d4121824200aa0d4c2872875069e1438c5e83430a1c8dc419b850e459a0cac2872135064e143908083230a1c8b0418f850e49820c6c2872b21062e143955e830f0a1c68e4181850e46d20bbc287244505d6143944682e30a1ca0d416f850e4e32055c287015505b6143868082c70a1c975415f850e3eda05cc28701710566339802a82af0a1c7b54155856600aa0a9c28704450536157802a828b0aac0154143856e00aa09ec2b1005504be156802a82530aa40154125854e00aa08ec2a300550456143821e82270a1c10d410f858200aa083c2bd0055040633a802a81ff0ae401540fd850e0e3a068c0d1005502b62d1859f0b5202b47498197034503e66268c83051231ca07ac509002d03b6000802b05da2ca45c78ad729ba2e42073c3af084d034e069807c80b7000401580339c2236cc14b8dde80531a349ae400b80260c1c014800b000a29c402d891501d600cc59981791fd2502a019c033004a0e043988f268017016c8bb800a80b700cc0028a5d001600a4568805b15be05d48b18b17265a22aa02dc00514ba0e041f78152805300a4019400d801a016a02cc00d00b1038e006820e81b3003421540d7801a270a060c00d061502ee00688d2816b003409740a3801a038a04fc00d2951023e00691ac810f00345374083801a388a040c00d0ec501f600680e680f7003485f4079801a43a201ec00d170900ce005800500d6297457e81a90f7a2b44ad38b068053000409290a0804329949dd8a50803f107c06c401b9ae6542414880808027002c000802b0dd61142005c00b164a010c10140118ce2002479a400b800a002c52f803d14e601f47348a9a801716f40058011004a004c030901f0096204440a880921163fa48ad8b6d0c862ad459a83811915004e00885b115a6004c1fa8b090de23fd483380eb0d6e14ac0db8b18802716c41ea86f915c257f458f4011800a0004015801100362bfa008c04b03b5002e2d88001005605d49a48811102620543da8fff1012422c00581dd00524cc43ad81b122e60e4c4b88975003d002e2d89349102a422c04f95c5249a04fc075880520e22c62002c005070e0c3c000802b00160bd407e400b800a0c3c1c395e1000a0e1c18793ab004a004c00082f10012023c90595811a0e00ac20c873117920b4405d800b026a04dc32787308017003401081871af900160058011000a0e0c0198061003a0004015807920e22e7c5c540798d8252ccac98858806700040158ad7003719c42d8807a801700141c1801d002200040158adf171e19c436085b9151243c4075856f173e2ea2002c00d0022006c04180050aee002c0c98b9f00662b6c5708adf158215a427d80788067020c00d803300861022019c005001a00a40058033000200ac20e83070f0e00244fd40058106006c0028061060e062a002c0eb00360044000802b15c219c42da8adf000a1904560408387e6020a005c00b02c60da2041c01102d9006e18380110002006c1ce842707fa123a00dc5c70022000401593ab0dfa00941ab8009003a004c0e5800d0a2620b42dd841d1f96191c2d5801b095e03b4091401b801a02d4224801a806715dc00081550c3a058c01986cb043d01ee2b595e680f30fbc07f4011860e004200ac5e1299d004600080f9070608c403c86810022108400e83e51c260054262839d041601ec00680cd01a6011c9fd80a3038642fc0b7922680f7000403d802a802b005407c801100f20e0c00083e51c26108401582310d0202cc33186770c26082c03dc07b0402))) (q (q (ReplayFast.packedGroup 6 0x1e6066812d0282038c0a483830002076c1c0918700da005c0ee841b098e03e40ef822f1f9e203c044937f00f21cc468d848e8113038ca6d8088819b04b40a080e300da050c0a480cd08360dac096814101c6000407c8c7500da047c1d983b11fa9047e066841b000201b40a481d707bd0336096814101c6052400080f918ea01b421383d5068a0ef426380cd2b06077c24781a11d96377c08f8241047631e46d4414d8d1e1a6c77a4149825a050404a80008287131c071937f0113038c00080eb098a36143ab828901110506036813988420022036c12d00d9023e7c188a9011d04c66308c450a3a319a096c4252a91049e33180fa824b00040578196800f007400340dd88020372088c1d10001043e0a4954a821b03f401041018c8e041a07fc181004103ee0c6800081c74bb407f40a3803a028a070c51917f9036e685810e81af022c07e40cfaba2345a064cd27051a353a045c08b004a06d421080c919fe38dc14c8dec811700940da80c90116380a064c025284a060205dc257038502a61d6818a813739a400740938d661c0a048c78926e1023629286d080c304e4357834d2bae079a029ce671b120cdc785403d80c2003a01cc873106e35aa016ce0502ca37ba010c08d00a600f40ce8039004200b425c812502aa05340128001070a05ac0b395070a3604dc3be87331c6637b46df8e250482111201ec02102b204040a68025003a000401e8385009a024a035c025006900f601e806a810700941c4406b811a018e0128001071100f6010802d011a014c0ac810102aa0534012801d0002099c16b862f0176145c01e819f03321cec248814b0b8a13742ae86b10d56024201ec025011a00d6000838a80430004080815900a6023439d8035005a04940a6802500c6008401e834b0712093c16f40218e7600941bb8d5d246e00840cc8c6d16f5018e312865b0d0d00f6000800f02aa1cec0384035804a00740418384805b05640808035024a05540a1814d004a00740008385072600f40168053020200d40aa8025003a000439d808301363a3c36786d10f06185c28d82310f8900b60ac8101006a04940aa8143029a009400e8001070a0e4c1d383a10752018c39d806b0176145c64c8e8f1a963b4c77f84b5005a02940f98f530f361e743c5875903de0be40644063870a0e4c012801d007b018c01e916e80c71ccc7478d4b1da63bfc7ab86071fb207ca029c0010e7605640aa800101b612f425880a900a6018c2f285170d6603ec01283a702760c92031c0db004a040400081550152014c3aa801d0fa6018a029c4bd097200940078b97019e014a054c0db097a12e40aa800f000202a45cb8053004a033e368852d0aee0e2a054c0db096212f40928155029a00940078001019e179428b86b30d5e24bc06b82df05c653941c5824d015216ac1d38384819f04040928155029a009400e800f000202ec367892f2bae033c16f40db820200d40aa8025001e3a3c6d1833706623d6c3aa8f1c81af0e841c240cf845a0e22062c29f1b1102d6034800e815315142aa81a48137003c39991f281271ccca0f409182aa0004399805780e2003a029c0571cde014c790406b8c4a18ac16f4063801e1ccc030cce31b7d0176000838480a70cdc6c8404d807a54da01ac001070a00d40a1814d01c61ccc71c86931bd900d6026803509da050c0a6850109f6504400088dd253e23d400889e700c604042558aac809b000404d803509da00940358385161e12ac008811102fd00d600084ed02860534012803505b6013409380910151013602683ff070900d604d8001006a014c02881eb0cba1a1c000805300a21cdc0a1814d001e009491b852b00c201746a88f0b021a27b2030c50109ea43ac521404d80a60044026850109ea27e201ac125013619740a6891b0d0e18bc316862500021cdc2768155028600940798061016a04b42bc84730002024c249839112ba00d205ac0250122127a04dc0010e76026a029c053185a13e451c40538a0213d451a404d80a613e40264063801e4a1403140a9815201440f5409b8202026a048c09301220e44046409b8d0a009400e80010106035c04d80b5001e031480d8c0c818b13d480d8c08816b2d8c27a8b5e813700043428025003a035c03080b505b6020c2768143029a004404d805309f2013404681270122528204dc4ed0a0213d44fc8b55024e0244a8a8a6c80c302a4008806100a613c45b5406189f613d45b3405396e20044616404d93fa004451c402b804a0e940d74021804a0e2a009cc4b18a60a546204011a7be003e0098025001e00043388011084200247014011804a000401087dd002100860128013000a05045124013804a033c0098131004a004c067802b004a033c00981310026033c0128af503aa0094067801300a6207c4098fff22e604fc010916f0dae1bbcaac8bec80574b1c5f84013804a004c6438815101205044f1800514a2493457d947912e5004e0a880c5036216cc030817d00a6004c012802b000a1f74643956f1026036c7ff9173039e04fc05e8172805700040298151018a004c2e386fd00c20384012802b00121084077809b029100ae2dd8001004a01340c9802b0aea542a070c1b10b6602f40e581cf0abe03820b9c3f7000200942dd822b23d2108c091800902e600ec0c34013802600940bc8151018a) (ReplayFast.packedGroup 6 0x16ec0ae83b726a500de00080af03660014058835b01561cc2017c05b025a02c40008033008200bc088806d02be044c0f084370df500be058800118b6016c03c80af025a00cc0d9804118b2005421380fb0bb617ac3338153005e0db41d782d302560cb409d84b2805f000402d812d016200cc03c80af084e03ec2ed81d90cce17ac2f18c5b03f601040d9804918b2005402c83b5059a0b4c0e3826b025603d47c340298002049c07d815700650056058812d00f2016c000807f00663244213802f033a3f7c00a861106be2f3c07840158002016c01b8079015e1c8c058812d00fe00cc6488427005e06747ef8015259203bc014808726b203740054087825a02c4000807f006600bc03c805b1922109c0ce8015259203bc01b8117098214ac04e82e50c9a05ea014c16b0a5600a2017c0b1025a01e402d800100fe00cc648842703f600dc7ef808f098e131400a933d024a03bc040802f06e2022c076402f80f2016c0fd8663005e002a040c61128321bea03fc07900b604b400080b100fe020420d806d01760d0c2ed861b0196145486981a70991020600080af084e03ec0b7807f0cca222203fcc91056a109a03cc05b025a000405880c31a8a36cc15a8df880b7000409680b100b6025c152812d01620004ae58dde80b738446ef829919e9012604080d2802b04b400080b10092005407180db0cc6060200ac0490d5e04b400080b100b601e42138185192200541fe83f5148204540704079868e3ff202dc12d0162016a02cc4ad0bb616ac2dd86cc8093012403c85bb0a2601fc09680010162016400a808920ba021c2a2842701260ebc35980b68113131404b40878b7614cc09b83451fa6025a02cc5bb0002016406783f903d2079c043854b08a6417202cc5bb03fa038c9bf803f00b101e6024812d000202c403c8089084e32446894089809201e426284b7098e03ac03f80010162022400a8fdf0776033c62d80e10b56536c09840898836012403c84b7098e01fc096800101624c4404480cf1fbe0eec4914093884e0ebc353407f809201fc2638079825a02c403c407f816201fc096807880ff012405684b700fe3f7c05783bb0a8603647ea8555012503662a78093800a00040cb81cd034901fe26084c5015a04b400080b118ea005407c807f276e4a940498fd4815b001409680010162166c2d3813b019e005407180ad070638b2067c5a90b3e168c2cd83b9016d0126058800102360122066c6fd03150126058812d0092039c09680b10092036c00080cb0bd61a9a05cc3a5035102c639d842100121cec2108d3d0001028e07e811c814302c402e40358d8200d203dc18301e640cc03d812280eb053c03a40859bde02146b34099804a0e9405c8098809729540258aae813f012c59781be800f001c703407780ee003a045c96301c901de47a80110211001e003873a806b00440e4817e805b026c5874007813e00940008421025a017409c8007074a00b40c78d18805b01741d28140800f04e402e8419025a10840008025003a003c01683c901ae39ac6ae85e50d5a1b4401a8141075602bc0508c570a4e149401f81cd09660364051800702661574238848d02560b543ca800a806b00d4000402d82721084000809f001e009401681b9031e01dc0458299021d022e0458ce6805b108401640c9800a05aa04fc09f08421cea04fc60b0c1e1774012809f1ed200b6016800e813f183c007860b147a17740128327074a050439d404585d2246402280c91a8e009406b819301fe037c6a481530c1e35346a080bb048e033c651404585d20a641458f491dae003c06b8f63013e01141a480cc813f0a647a4802503263d540a981130c1e3d7479a80bb048e337c04f8eac81bf003c02280de81ff003c01281130336037e1a481e4815705ac2dd803f2a0e55a4023817108020822045cd3f066a34da026c259032900be3088fdf025206ac026401786be509407f8017005e000420f8035811627ea017c02f06be0e2a00bc02f06be1b4428d86171fa600d400b8001027a1cec4c190ca806b0d7c017805d2aaa00fca83942501fe1b442938513246e185c00e803502c603f4210841f0e3a03f402e80ff19de31941d684b30d16052c305808d821e38dc34b8e32806b0d7c01a802f86be1b4429392370c2e5094046801d033a056c0b0805d01fe00bc05580fd0e7604bc09e86d10a36389408f8dbf291a3e9c91c40ab8002105420f80aa805f146c0178005070e1d2406f950a805f01741c980fd0e7602c46ec8e371c4a33fc4068799005d02ae0028387039a076c05582811365047e6df8e25291a32d42218e32822b197c38141099cd228e202ec2f500b903960fd82830099026604c81ac819b3c7c19a8da48087010c51d805113dd01b6020806c8087010c875800e80871c4c02189ec809f37a4084804f01ca1e7204fc10b08f9025667e8ceb066633c203cc097000101b600081530702045200ac06d00f218440968001028203e40718c75002a077c0a180cd012a3e1c04f8190812b04b40a080e300da01e400084c11ae206ac04a40cd825a00040a080e300da01e42608d710302197c0ef84c7035603e463a81bb032220147c38095829a3b2a03cc12d0002050403c806d01c6131c06680f918ea109c08f81bb0b521c840a1944107660dac04a4143898e071208fc3730129)) (q (ReplayFast.packedGroup 5 0xe4c00a8019020a042c6ac8ded003601bc6df80211c6e01943cd878b00e6288a00dc0b1001633fc0048cb500ba005400c810b1bda005c0a240198162010c73b8076802f002c07e8015800602c4000801f01d1002e02e8393002a005c00480030162006409780211bb236fca468e3704e6002a00cc01501f9005e07e813c802b000405880251cda1a5400a8e06801700240588cb50042223471b40098052002400b800b0002005620f8003016237646df82891bd9002e01283890012002c00b8015000602c40078025046209741308dd91bda38cc6b68dbf00d200c414491a12ace00843c483931b8a38da005c009002e00540054017804a528a004c0090079004e00180b1002500560ce80250716009400180b1000202ec6ec93fd021d004e05980188013000c05e80090042004c083802904ba018a004c0b10026000c05e801b021a02c405e8013000602cc00a801b002e09740044017803e0c4200ac017004202c400a8e36802f005c00980bd0006009400e80b10166006c08c825f0c1200dc12882e70cba189432695230295005e00b8013016200ac1478dbe8057005c00a8013017a000c0588021020e048474a8f5d02323d642fe8d610d1e3d841648ead046e015404840198042041a00bc015002602f400180b11dae01bc01040158026000c05e866d020202c400d8188802700ec01280bd040a004c010825b016200cc71b4013804a05dc00180b1008a3c2406a8d348007028407e801f01fa02c400a8d57000602bc25b84c7098a02e4054854300260ddc2d580190a5a005c6474019802a000c6ab80af015202e402f8013896e131c2a184c5004a1a5482e801901920732001c01500120054012800f000605d4009895901721b442ff899d02d20252009c015004a000c0ba8013002a16ec2898025000605d401c80b1001e026400b8070800700bc001802b002a009406b95cf2a9900e61d6805c805f01741d28015004a05b4017402b805600ba00ac05d002a035c1d280b1001e00e400b806880730e8c058842e802b005401c803f004a000402680b1011900fe01c83a3016210bc1d2800f010a009401c80010606074a01ec0b119fd00e60518015874a005201bc41701fa0622019ce330d2e37b2017c0b1016900a60588e06803300e400740158162015a005c0b10079001609680b11bbe016c03c80b1000a131426386630016020400c400b816204b403c805b000a13040008c5b03f600fc05781cd002a04ac07b81350a323f54066800a800b005402d8079015e07ec0968001016200cc62c8041036600140248c5b005e00dc21380fb0052199c334805929b604d425980be80b3) (q (ReplayFast.packedGroup 4 0x5409f8011034602c400780c500c2014a006c0150022005c000800b004a007400780510632051c03a8019001a012a009c0110016005c1748013004a00740688015027e000400480230716020c88d801b00f9008e008800b016207540018ec5002e008479a800919aa007e00f80f31abd001e00b800b0206002400180b119aa3b14774812f028a35040038e7b014a009c7984015802a005c00080030162009402e8393005200ac1c580231d8900ae008805d038257ac0054023802e00840058103001202c479a8cd51dd2008c0978d408053004400b800100ba0704010800b01620094016802f005200ac79a402f8022005c000805d0382002c00480b1004a00ac66a402d8022005c000805d0382002c0018025016200ac76240298022005c000805d038207540058025003e00a4015d5eb071500a605880291abd008e0528023018e0192014c01101e6002a00fc0a7009d006eaf581bd03c6019c06040158022005c00080030162003c0128319008e00646cd801507b61ca436b8f69109a027a00cc011004a005c000800b1cf20e2a00ac00f002e000400880b1004a0c647968d9b0806416404f4011802e000400a800f002200d45644011802e000400a80110059005600b80010016014404d81fe8017002c0048003016233fc6ec8cb500ba) (ReplayFast.packedGroup 2 0x1000a000a000c001282d000e70b8001802e000400580110006009400e8145027a01ea001c0170002051400881d50042002c00480030162001c7748f3519aa007c7624007802e01aa000c013002e0004012800d001e0e2c003400f8026005c00581890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32213 : (runProg 6 (evenMask 217) (s32213,get4 s32213 0) p32213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h102 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s32213 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z4786,Z894,Z894⟩,⟨(R u87 Z1613 87),(R Z5638 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2528 49),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z4024,Z176,Z176⟩,⟨(R u87 Z1082 87),Z4953,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1858,(R Z6416 u30 30),Z1858,Z1858⟩,⟨(R u87 Z2828 87),(R Z7455 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z348,Z4216,Z348,Z348⟩,⟨(R u87 Z1230 87),(R Z5138 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2069 56),Z6932,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3151 109),Z7678,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4529,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1450,Z5320,Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z7223,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z4831,Z933,Z933⟩,⟨Z1664,(R Z5746 u112 112),Z1664,Z1664⟩,⟨(R u49 Z2588 49),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,Z4078,Z193,Z193⟩,⟨Z1123,Z5005,Z1123,Z1123⟩,⟨Z1889,Z6726,Z1889,Z1889⟩,⟨(R (R u56 Z2864 56) u64 64),Z7510,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z398,Z4276,Z398,Z398⟩,⟨Z1287,(R (R Z5178 u78 78) u112 112),Z1287,Z1287⟩,⟨Z2177,Z6963,Z2177,Z2177⟩,⟨Z3241,(R Z7732 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z611,Z4567,Z611,Z611⟩,⟨Z1493,Z5376,Z1493,Z1493⟩,⟨(R u109 Z2323 109),Z7270,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z4883,Z1002,Z1002⟩,⟨(R Z1754 u38 38),(R (R Z6040 u16 16) u80 80),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2647 56),(R Z7401 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z255,(R Z4128 u78 78),Z255,Z255⟩,⟨Z1147,(R Z5057 u78 78),Z1147,Z1147⟩,⟨(R u102 Z1985 102),Z6794,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7592 u28 28),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z460,Z4328,Z460,Z460⟩,⟨Z1334,(R Z5217 u112 112),Z1334,Z1334⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7000 u28 28) u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z3322,(R Z7787 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z660 109),Z4690,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1515,Z5457,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7308 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z4921,Z1035,Z1035⟩,⟨(R u43 Z1802 43),(R (R Z6266 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2713 113),Z7429,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z315,(R Z4166 u78 78),Z315,Z315⟩,⟨(R u87 Z1197 87),(R Z5087 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2041,(R Z6883 u64 64),Z2041,Z2041⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7644 u28 28),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z500,Z4445,Z500,Z500⟩,⟨Z1350,Z5271,Z1350,Z1350⟩,⟨(R u43 Z2243 43),(R Z7169 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3399,(R Z7850 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z761,(R Z4753 u78 78),Z761,Z761⟩,⟨Z1576,Z5601,Z1576,Z1576⟩,⟨(R u113 Z2510 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z4793,Z908,Z908⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5710,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2549 113),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,(R Z4032 u112 112),Z181,Z181⟩,⟨Z1096,Z4960,Z1096,Z1096⟩,⟨Z1864,Z6476,Z1864,Z1864⟩,⟨(R u56 Z2841 56),(R (R Z7460 u30 30) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z359,Z4232,Z359,Z359⟩,⟨Z1238,(R Z5147 u78 78),Z1238,Z1238⟩,⟨(R u102 Z2088 102),(R Z6936 u28 28),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7684 u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4534 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5341,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2307 45),(R Z7237 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u23 23),Z4849,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1673,Z5760,Z1673,Z1673⟩,⟨(R u113 Z2604 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4088,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1131,Z5012,Z1131,Z1131⟩,⟨(R Z1913 u38 38),(R (R Z6767 u16 16) u80 80),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R Z2916 u59 59),(R Z7545 u64 64),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R Z403 u80 80),Z4290,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1304 u91 91),Z5195,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2201,Z6971,Z2201,Z2201⟩,⟨Z3260,(R Z7743 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z615,(R Z4571 u112 112),Z615,Z615⟩,⟨Z1499,(R Z5385 u112 112),Z1499,Z1499⟩,⟨(R u109 Z2327 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z4897 u112 112),Z1018,Z1018⟩,⟨(R u102 Z1769 102),(R Z6200 u30 30),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7411,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4140 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u87 Z1181 87),(R Z5063 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 Z1990 102),(R Z6819 u28 28),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2982,(R Z7599 u30 30),Z2982,Z2982⟩⟩,⟨⟨Z472,(R Z4352 u112 112),Z472,Z472⟩,⟨Z1338,Z5238,Z1338,Z1338⟩,⟨(R u107 Z2229 107),(R Z7021 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3327,(R (R Z7793 u30 30) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4733 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1546,Z5464,Z1546,Z1546⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7318 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1039,Z4927,Z1039,Z1039⟩,⟨(R u107 Z1818 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),(R Z7434 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4170 u78 78) u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R Z5093 u78 78),Z1201,Z1201⟩,⟨Z2047,(R Z6916 u64 64),Z2047,Z2047⟩,⟨Z3105,(R (R Z7651 u28 28) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z507 u78 78),(R Z4449 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨(R u43 Z2247 43),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3432⟩,⟨⟨(R Z774 u80 80),(R Z4759 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1584 27),Z5608,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2514 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z4802,Z923,Z923⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5718,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z4061,Z185,Z185⟩,⟨Z1102,Z4981,Z1102,Z1102⟩,⟨Z1875,(R Z6576 u30 30),Z1875,Z1875⟩,⟨(R u56 Z2847 56),(R Z7482 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4236 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1253 u120 120),(R Z5156 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6945 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7693 u28 28),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4552,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1465 u124 124),Z5351,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2311 45),(R Z7247 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4858,Z989,Z989⟩,⟨(R Z1677 u80 80),Z5778,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4101 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5020,Z1138,Z1138⟩,⟨(R u102 Z1972 102),(R (R Z6774 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2934 113),(R Z7568 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4294 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,Z5202,Z1315,Z1315⟩,⟨Z2205,Z6977,Z2205,Z2205⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R (R Z7762 u28 28) u64 64),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4604 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1504,(R Z5411 u112 112),Z1504,Z1504⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z4908 u78 78),Z1025,Z1025⟩,⟨(R u102 Z1774 102),(R (R Z6245 u16 16) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7415,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z285,(R Z4148 u78 78),Z285,Z285⟩,⟨(R u87 Z1187 87),(R (R Z5068 u78 78) u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z1994 102),(R (R Z6839 u28 28) u30 30),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7604 u30 30) u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z480,Z4428,Z480,Z480⟩,⟨Z1342,Z5258,Z1342,Z1342⟩,⟨(R u107 Z2235 107),(R Z7036 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3351,(R Z7817 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z696 u30 30),Z4740,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1566 u78 78),(R Z5476 u112 112),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7323 u16 16) u30 30) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,⟨(R Z1063 u23 23),(R Z4932 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7444 u28 28) u30 30),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z333,(R Z4188 u78 78),Z333,Z333⟩,⟨(R u56 Z1216 56),(R Z5101 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2055 56),(R (R Z6921 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7655 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4465,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,(R Z5293 u112 112),Z1358,Z1358⟩,⟨(R u43 Z2251 43),Z7190,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4768,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1596 u23 23),Z5616,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2518 113),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R Z4808 u112 112),Z929,Z929⟩,⟨Z1655,Z5732,Z1655,Z1655⟩,⟨(R u113 Z2557 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z4070,Z189,Z189⟩,⟨Z1111,(R Z4986 u112 112),Z1111,Z1111⟩,⟨Z1885,(R Z6672 u64 64),Z1885,Z1885⟩,⟨(R u56 Z2856 56),(R Z7492 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z385,Z4269,Z385,Z385⟩,⟨(R u27 Z1266 27),(R Z5164 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6959,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7703 u30 30),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z594,Z4556,Z594,Z594⟩,⟨(R Z1488 u30 30),Z5367,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7255 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,(R Z4863 u112 112),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5810 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z5036,Z1142,Z1142⟩,⟨(R u102 Z1981 102),Z6781,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7576,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4319,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5211,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2212 43),(R Z6991 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7771 u30 30),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4673 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1509,Z5437,Z1509,Z1509⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R Z4914 u78 78),Z1030,Z1030⟩,⟨Z1784,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1784,Z1784⟩,⟨(R u49 Z2699 49),Z7423,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4154 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1193 87),(R Z5077 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,(R (R Z6855 u30 30) u64 64),Z2020,Z2020⟩,⟨(R u107 Z3042 107),(R Z7633 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z488,Z4434,Z488,Z488⟩,⟨Z1346,(R Z5263 u112 112),Z1346,Z1346⟩,⟨(R u107 Z2239 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3378,(R Z7839 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z747 u16 16),Z4745,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5498,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2506 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,⟨(R u87 Z1070 87),Z4941,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1847,Z6332,Z1847,Z1847⟩,⟨Z2787,(R Z7451 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z4210,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1220 56),(R Z5120 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2059 56),(R (R Z6926 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3143 109),(R (R Z7659 u30 30) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4514,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5314,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2277 107),Z7200,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4777,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1606 87),Z5624,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2522,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),Z2522,Z2522⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z4788,Z904,Z904⟩,⟨Z1614,Z5642,Z1614,Z1614⟩,⟨(R u49 Z2529 49),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z4026,Z178,Z178⟩,⟨(R u87 Z1083 87),Z4955,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1859,(R Z6458 u30 30),Z1859,Z1859⟩,⟨(R u87 Z2831 87),(R Z7456 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨(R u87 Z1232 87),(R Z5139 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u102 Z2076 102),Z6933,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3153 u126 126),Z7680,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4530,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1451,Z5321,Z1451,Z1451⟩,⟨(R u45 Z2300 45),Z7225,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z4832,Z934,Z934⟩,⟨Z1666,Z5754,Z1666,Z1666⟩,⟨(R u49 Z2591 49),(R (R Z7377 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4079,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1126,Z5006,Z1126,Z1126⟩,⟨Z1890,(R Z6730 u64 64),Z1890,Z1890⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7511 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4280,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1299,(R Z5182 u78 78),Z1299,Z1299⟩,⟨Z2178,Z6967,Z2178,Z2178⟩,⟨Z3242,(R (R Z7733 u28 28) u30 30),Z3242,Z3242⟩⟩,⟨⟨(R Z612 u80 80),Z4568,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1494,(R Z5377 u112 112),Z1494,Z1494⟩,⟨(R u109 Z2324 109),(R Z7282 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4888,Z1005,Z1005⟩,⟨Z1755,(R Z6068 u30 30),Z1755,Z1755⟩,⟨(R u60 Z2648 60),(R Z7402 u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z258,(R Z4130 u78 78),Z258,Z258⟩,⟨(R u87 Z1177 87),(R Z5058 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z1986 102),(R Z6796 u28 28),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u60 Z2961 60),(R Z7593 u28 28),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z466,Z4346,Z466,Z466⟩,⟨Z1335,Z5221,Z1335,Z1335⟩,⟨(R u107 Z2226 107),(R Z7004 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3323,(R Z7789 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z663 109),Z4692,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1036,Z4922,Z1036,Z1036⟩,⟨(R u43 Z1804 43),(R (R Z6273 u16 16) u80 80),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2714 113),Z7430,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z318,(R Z4167 u78 78),Z318,Z318⟩,⟨(R u87 Z1198 87),(R Z5089 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2043,(R (R Z6885 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z7647 u28 28),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨Z501,Z4446,Z501,Z501⟩,⟨Z1351,(R Z5272 u112 112),Z1351,Z1351⟩,⟨(R u43 Z2244 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3412,(R Z7851 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z764,(R Z4755 u78 78),Z764,Z764⟩,⟨(R u27 Z1578 27),Z5602,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2511 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R Z4794 u112 112),Z920,Z920⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,(R Z4052 u78 78),Z182,Z182⟩,⟨Z1098,(R Z4961 u112 112),Z1098,Z1098⟩,⟨Z1869,(R (R Z6533 u28 28) u30 30),Z1869,Z1869⟩,⟨(R u56 Z2843 56),(R Z7467 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z365,(R Z4233 u112 112),Z365,Z365⟩,⟨Z1239,(R Z5148 u78 78),Z1239,Z1239⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6937 u30 30),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7687 u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4536 u112 112),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5343,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2308 45),(R Z7238 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z968 87),Z4850,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1674 u80 80),Z5768,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2605 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z5014,Z1132,Z1132⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4291,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1305,Z5197,Z1305,Z1305⟩,⟨Z2202,(R Z6972 u28 28),Z2202,Z2202⟩,⟨Z3261,(R Z7746 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R Z616 u80 80),(R Z4572 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1500,Z5397,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3560⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1019,(R Z4904 u78 78),Z1019,Z1019⟩,⟨(R u102 Z1770 102),(R (R Z6236 u16 16) u80 80),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7412,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z276,(R Z4145 u78 78),Z276,Z276⟩,⟨(R u87 Z1184 87),(R Z5064 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z1991 102),(R Z6820 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2992,(R Z7600 u30 30),Z2992,Z2992⟩⟩,⟨⟨Z475,Z4425,Z475,Z475⟩,⟨Z1339,Z5241,Z1339,Z1339⟩,⟨(R u107 Z2230 107),(R Z7026 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R (R Z7795 u30 30) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u16 16),Z4735,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1547,Z5466,Z1547,Z1547⟩,⟨(R Z2456 u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3613⟩⟩,⟨⟨⟨Z146,Z3974,Z146,Z146⟩,⟨Z1040,Z4928,Z1040,Z1040⟩,⟨(R u107 Z1819 107),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2731,(R Z7435 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z330,(R (R Z4171 u78 78) u112 112),Z330,Z330⟩,⟨Z1212,(R Z5095 u78 78),Z1212,Z1212⟩,⟨Z2048,(R (R Z6917 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7652 u30 30),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4450 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1355,(R Z5280 u112 112),Z1355,Z1355⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7186 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3433⟩,⟨⟨(R Z775 u80 80),(R Z4762 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1585 27),Z5610,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2515 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4803,Z924,Z924⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5719,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z4062,Z186,Z186⟩,⟨Z1105,Z4982,Z1105,Z1105⟩,⟨Z1878,(R Z6588 u30 30),Z1878,Z1878⟩,⟨(R u56 Z2850 56),Z7484,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4254,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6947,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3211,(R Z7695 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4553,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (R Z7248 u28 28) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4859,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5782 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4102 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1139,Z5022,Z1139,Z1139⟩,⟨(R u102 Z1973 102),(R (R Z6777 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2937 113),(R Z7569 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4295 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5203 u112 112),Z1316,Z1316⟩,⟨Z2206,Z6978,Z2206,Z2206⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7764 u28 28),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4652,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1505,Z5432,Z1505,Z1505⟩,⟨(R u45 Z2333 45),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,(R Z4910 u78 78),Z1027,Z1027⟩,⟨(R u102 Z1775 102),(R (R Z6248 u16 16) u80 80),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7419,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4149 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1188 87),(R Z5072 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z1995 102),(R Z6843 u28 28),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R Z2996 u124 124),(R Z7622 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,(R Z7822 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4741,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5488,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7326 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨Z160,Z4000,Z160,Z160⟩,⟨(R Z1064 u23 23),Z4936,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1837,(R Z6314 u30 30),Z1837,Z1837⟩,⟨(R u102 Z2770 102),(R Z7445 u28 28),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u87 Z334 87),Z4190,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1217 56),(R Z5116 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2056,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2056,Z2056⟩,⟨(R u45 Z3117 45),(R Z7656 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1359,(R Z5298 u112 112),Z1359,Z1359⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7192 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5618,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2519 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,Z4812,Z930,Z930⟩,⟨Z1658,(R Z5733 u112 112),Z1658,Z1658⟩,⟨(R u113 Z2558 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z4071,Z190,Z190⟩,⟨Z1114,Z4990,Z1114,Z1114⟩,⟨Z1886,(R (R Z6715 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u56 Z2859 56),(R Z7502 u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z386,Z4270,Z386,Z386⟩,⟨(R u27 Z1267 27),(R Z5172 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2155,Z6960,Z2155,Z2155⟩,⟨(R Z3237 u59 59),(R (R Z7704 u30 30) u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨(R Z1489 u30 30),(R Z5368 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z7256 u28 28) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,Z4867,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z244,(R Z4122 u78 78),Z244,Z244⟩,⟨Z1143,(R Z5042 u112 112),Z1143,Z1143⟩,⟨(R u102 Z1982 102),(R Z6784 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u60 Z2950 60),(R Z7577 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4325,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5212,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u43 Z2214 43),(R (R Z6992 u28 28) u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R Z7774 u30 30),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4674 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z5438 u112 112),Z1510,Z1510⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z4915 u78 78),Z1031,Z1031⟩,⟨(R u43 Z1789 43),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2700 49),(R Z7424 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z300,(R Z4156 u78 78),Z300,Z300⟩,⟨(R u87 Z1194 87),(R Z5079 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(R Z6862 u64 64),Z2021,Z2021⟩,⟨(R (R Z3047 u91 91) u124 124),Z7639,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z489,Z4435,Z489,Z489⟩,⟨Z1347,Z5267,Z1347,Z1347⟩,⟨(R u107 Z2240 107),(R Z7081 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3388,(R Z7842 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z748 u16 16),(R Z4746 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,(R Z5502 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨Z173,Z4011,Z173,Z173⟩,⟨(R u87 Z1071 87),Z4943,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1849,Z6342,Z1849,Z1849⟩,⟨(R u56 Z2789 56),(R (R Z7452 u28 28) u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4213,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1221 56),(R Z5121 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2066 56),(R (R Z6928 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 Z3145 109),(R Z7666 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4516,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5316,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7201 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4778,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1607 87),Z5632,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2525 49),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,Z4789,Z906,Z906⟩,⟨(R u87 Z1618 87),(R Z5646 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2531 49),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z4028,Z179,Z179⟩,⟨Z1093,Z4956,Z1093,Z1093⟩,⟨Z1862,(R Z6460 u30 30),Z1862,Z1862⟩,⟨(R u87 Z2833 87),(R Z7457 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z354,Z4228,Z354,Z354⟩,⟨(R u87 Z1233 87),(R Z5142 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u102 Z2079 102),Z6934,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u62 Z3163 62),(R Z7681 u64 64),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4531,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1453,(R Z5322 u112 112),Z1453,Z1453⟩,⟨(R u45 Z2301 45),(R Z7229 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R Z4833 u112 112),Z936,Z936⟩,⟨Z1669,Z5755,Z1669,Z1669⟩,⟨(R u113 Z2602 113),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4080,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R Z5007 u112 112),Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R (R Z6732 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7526 u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4288,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1301 u91 91),(R (R Z5186 u78 78) u112 112),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2197,Z6969,Z2197,Z2197⟩,⟨Z3246,(R (R Z7739 u28 28) u30 30),Z3246,Z3246⟩⟩,⟨⟨(R Z613 u80 80),(R Z4569 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1497,Z5381,Z1497,Z1497⟩,⟨(R u109 Z2325 109),(R Z7289 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R Z4889 u112 112),Z1008,Z1008⟩,⟨(R Z1756 u38 38),(R (R Z6170 u16 16) u80 80),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2664,Z7406,Z2664,Z2664⟩⟩,⟨⟨Z261,(R Z4132 u78 78),Z261,Z261⟩,⟨(R u87 Z1178 87),(R Z5060 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z1988 102),Z6801,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u60 Z2962 60),(R (R Z7596 u28 28) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z470,Z4348,Z470,Z470⟩,⟨Z1336,Z5236,Z1336,Z1336⟩,⟨(R u107 Z2227 107),(R Z7005 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3324,(R (R Z7790 u30 30) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u109 Z664 109),(R Z4706 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,(R Z5459 u112 112),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,Z4924,Z1037,Z1037⟩,⟨Z1807,(R (R Z6280 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u113 Z2720 113),Z7432,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4168 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1199 87),(R Z5091 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,(R (R Z6901 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7648 u28 28),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z505,Z4447,Z505,Z505⟩,⟨Z1352,Z5276,Z1352,Z1352⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7177 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3415,(R Z7852 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z772 u80 80),(R Z4757 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1579 27),(R Z5603 u112 112),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2512 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z4798,Z921,Z921⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5712 u112 112),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z4056,Z183,Z183⟩,⟨Z1099,Z4965,Z1099,Z1099⟩,⟨Z1873,(R Z6549 u28 28),Z1873,Z1873⟩,⟨(R u56 Z2844 56),Z7474,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z369,(R Z4234 u112 112),Z369,Z369⟩,⟨Z1241,(R Z5151 u78 78),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6938,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7688 u28 28) u30 30),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R (R Z1463 u91 91) u124 124),Z5346,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R Z7239 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z969 87),Z4853,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1675 u80 80),(R Z5769 u112 112),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2613 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4098,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1135,Z5015,Z1135,Z1135⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2924 113),(R Z7563 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4292,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1306 u91 91),Z5198,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2203,(R Z6973 u30 30),Z2203,Z2203⟩,⟨Z3262,(R (R Z7747 u28 28) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z617 u80 80),Z4588,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1501,(R Z5403 u112 112),Z1501,Z1501⟩,⟨Z2329,(R (R Z7295 u16 16) u80 80),Z2329,Z2329⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1023,(R Z4905 u78 78),Z1023,Z1023⟩,⟨Z1771,(R (R Z6242 u16 16) u80 80),Z1771,Z1771⟩,⟨(R Z2677 u120 120),(R Z7413 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4146 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1185 87),(R Z5066 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z1992 102),Z6824,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7601 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z477,Z4426,Z477,Z477⟩,⟨Z1340,(R Z5242 u112 112),Z1340,Z1340⟩,⟨(R u107 Z2233 107),(R Z7030 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3337,(R (R Z7796 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4736,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1550,Z5467,Z1550,Z1550⟩,⟨(R Z2457 u16 16),(R (R Z7320 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,⟨Z1041,Z4930,Z1041,Z1041⟩,⟨(R u107 Z1827 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2734,Z7440,Z2734,Z2734⟩⟩,⟨⟨Z331,(R (R Z4172 u78 78) u112 112),Z331,Z331⟩,⟨(R u56 Z1214 56),(R Z5096 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,(R (R Z6919 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7653 u30 30),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z509,(R Z4451 u112 112),Z509,Z509⟩,⟨Z1356,Z5284,Z1356,Z1356⟩,⟨(R u43 Z2249 43),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨Z776,(R (R Z4763 u78 78) u112 112),Z776,Z776⟩,⟨Z1588,Z5611,Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4804,Z926,Z926⟩,⟨Z1652,(R Z5720 u112 112),Z1652,Z1652⟩,⟨(R u113 Z2555 113),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1107,Z4984,Z1107,Z1107⟩,⟨Z1880,(R Z6596 u30 30),Z1880,Z1880⟩,⟨(R u56 Z2852 56),(R Z7485 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4256,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1255 27),(R Z5159 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6954,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7696 u28 28) u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4554,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1477,Z5364,Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R Z7249 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4861,Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5802 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2626,(R (R Z7392 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R Z4103 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z5023,Z1140,Z1140⟩,⟨(R u102 Z1975 102),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2942,Z7570,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),(R Z4296 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨(R u43 Z2210 43),(R Z6981 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R Z7765 u28 28) u64 64),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4656 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,Z5433,Z1506,Z1506⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,(R Z4911 u78 78),Z1028,Z1028⟩,⟨Z1777,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1777,Z1777⟩,⟨(R u49 Z2687 49),Z7421,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4150 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1190 87),(R Z5073 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R (R Z6847 u28 28) u64 64),Z2017,Z2017⟩,⟨(R (R Z2998 u124 124) u126 126),Z7628,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z484,Z4432,Z484,Z484⟩,⟨Z1344,Z5261,Z1344,Z1344⟩,⟨(R u107 Z2237 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R Z7829 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z724,Z4742,Z724,Z724⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5489 u112 112),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,⟨(R Z1065 u23 23),Z4937,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1838,(R Z6316 u30 30),Z1838,Z1838⟩,⟨(R u102 Z2779 102),(R Z7448 u28 28),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z335,Z4192,Z335,Z335⟩,⟨Z1218,(R Z5117 u78 78),Z1218,Z1218⟩,⟨(R u56 Z2057 56),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u45 Z3121 45),(R Z7657 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4467,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1371 27),Z5302,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2270 107),(R Z7193 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5619,Z1601,Z1601⟩,⟨(R u113 Z2520 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z4827,Z931,Z931⟩,⟨Z1660,(R Z5738 u112 112),Z1660,Z1660⟩,⟨(R u49 Z2578 49),(R (R Z7373 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z4072,Z191,Z191⟩,⟨(R Z1119 u30 30),Z5002,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1887,Z6717,Z1887,Z1887⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7503 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z391,Z4271,Z391,Z391⟩,⟨Z1279,(R (R Z5173 u78 78) u112 112),Z1279,Z1279⟩,⟨Z2175,(R Z6961 u28 28),Z2175,Z2175⟩,⟨Z3238,(R Z7722 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z605,Z4565,Z605,Z605⟩,⟨(R Z1490 u30 30),Z5372,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2320 109),(R Z7263 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4870,Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5842,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7398,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z247,(R Z4124 u78 78),Z247,Z247⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨(R u102 Z1983 102),Z6788,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7584,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨(R (R Z1330 u28 28) u30 30),Z5213,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2216 43),(R Z6997 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3317,(R (R Z7775 u30 30) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z657 109),(R Z4675 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1513,Z5442,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,(R (R Z4916 u78 78) u112 112),Z1032,Z1032⟩,⟨(R u43 Z1792 43),(R (R Z6261 u16 16) u80 80),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2708 113),(R Z7425 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z304,(R Z4164 u78 78),Z304,Z304⟩,⟨(R u87 Z1195 87),(R Z5082 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2028,Z6869,Z2028,Z2028⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7642 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z495,Z4436,Z495,Z495⟩,⟨Z1348,Z5268,Z1348,Z1348⟩,⟨(R u107 Z2241 107),(R Z7135 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3392,(R Z7845 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z749 u16 16),(R Z4751 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1573 27),Z5598,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2508 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨Z174,Z4012,Z174,Z174⟩,⟨(R u87 Z1072 87),Z4946,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1853,Z6356,Z1853,Z1853⟩,⟨(R u56 Z2792 56),(R Z7453 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4214,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1228 87),(R (R Z5122 u78 78) u112 112),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2067,(R (R Z6930 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u109 Z3147 109),(R Z7672 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4520,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5317,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u45 Z2297 45),Z7215,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4779 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1608,(R Z5633 u112 112),Z1608,Z1608⟩,⟨(R u49 Z2526 49),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z4790,Z907,Z907⟩,⟨Z1625,Z5708,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,(R Z4030 u112 112),Z180,Z180⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨Z1863,Z6469,Z1863,Z1863⟩,⟨(R Z2834 u120 120),(R Z7459 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z356,Z4230,Z356,Z356⟩,⟨(R u87 Z1235 87),(R (R Z5143 u78 78) u112 112),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2082,Z6935,Z2082,Z2082⟩,⟨(R (R u62 Z3179 62) u64 64),Z7683,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4532,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,Z5326,Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z7234,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z945 27),Z4837,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1672 u80 80),(R Z5756 u112 112),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4084,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1130,Z5011,Z1130,Z1130⟩,⟨(R u45 Z1905 45),(R (R Z6764 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2902 49),(R (R Z7538 u30 30) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z402,Z4289,Z402,Z402⟩,⟨(R Z1302 u91 91),Z5193,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2200,(R Z6970 u64 64),Z2200,Z2200⟩,⟨Z3252,(R (R (R Z7740 u28 28) u30 30) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z614 u80 80),(R Z4570 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1498,Z5384,Z1498,Z1498⟩,⟨(R u109 Z2326 109),(R Z7292 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z4893,Z1017,Z1017⟩,⟨(R u102 Z1768 102),Z6174,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2670,(R Z7410 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z268,(R Z4138 u78 78),Z268,Z268⟩,⟨(R u87 Z1180 87),(R Z5062 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z1989 102),(R Z6805 u64 64),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u62 Z2965 62),(R Z7598 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z471,(R Z4350 u112 112),Z471,Z471⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R u107 Z2228 107),(R (R Z7008 u30 30) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7792 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z665 u78 78),(R Z4708 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,Z5463,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨(R u107 Z1815 107),(R (R Z6286 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),(R Z7433 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z328,(R (R Z4169 u78 78) u112 112),Z328,Z328⟩,⟨(R u87 Z1200 87),(R Z5092 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,(R Z6907 u28 28),Z2046,Z2046⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7650 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4448,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,Z5278,Z1353,Z1353⟩,⟨(R u43 Z2246 43),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417⟩,⟨⟨(R Z773 u80 80),(R Z4758 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1582,Z5607,Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z4800,Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5716,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,⟨Z1101,Z4980,Z1101,Z1101⟩,⟨Z1874,(R (R Z6568 u28 28) u64 64),Z1874,Z1874⟩,⟨(R u56 Z2846 56),(R Z7478 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z372,(R Z4235 u112 112),Z372,Z372⟩,⟨Z1244,(R (R Z5152 u78 78) u112 112),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6942,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z7692 u28 28),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4551,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5347 u112 112),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2310 45),Z7246,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u91 91),(R Z4854 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1676 u80 80),(R Z5774 u112 112),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,(R Z5016 u112 112),Z1136,Z1136⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2928 113),Z7567,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4293 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z5199,Z1307,Z1307⟩,⟨Z2204,Z6974,Z2204,Z2204⟩,⟨Z3263,(R (R Z7753 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1503,Z5407,Z1503,Z1503⟩,⟨(R u45 Z2330 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1024,(R Z4906 u78 78),Z1024,Z1024⟩,⟨Z1772,(R (R Z6244 u16 16) u80 80),Z1772,Z1772⟩,⟨(R Z2678 u124 124),(R Z7414 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4147 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1186 87),(R Z5067 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1993 102),(R Z6828 u64 64),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7603 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z478,Z4427,Z478,Z478⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R u107 Z2234 107),(R Z7033 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3339,(R Z7811 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4738,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1556,(R Z5468 u112 112),Z1556,Z1556⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨Z158,(R Z3980 u78 78),Z158,Z158⟩,⟨Z1042,Z4931,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z6296,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7443 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4186 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1215,(R (R Z5097 u78 78) u112 112),Z1215,Z1215⟩,⟨Z2054,(R (R Z6920 u16 16) u80 80),Z2054,Z2054⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7654 u30 30),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4452 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1357,Z5292,Z1357,Z1357⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7189,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 Z1591 27),(R Z5612 u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2517 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z4807,Z927,Z927⟩,⟨Z1653,Z5724,Z1653,Z1653⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z4069,Z188,Z188⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨Z1884,(R (R Z6597 u30 30) u64 64),Z1884,Z1884⟩,⟨(R u56 Z2853 56),(R Z7488 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z380,Z4262,Z380,Z380⟩,⟨(R u27 Z1258 27),(R (R Z5160 u78 78) u112 112),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6958 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7697 u30 30),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4555,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1487 u30 30),Z5366,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2315 109),(R Z7253 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4862,Z993,Z993⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5806,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),(R Z4104 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,(R Z5024 u112 112),Z1141,Z1141⟩,⟨(R u102 Z1979 102),Z6779,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2946,Z7574,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4317,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨(R u43 Z2211 43),(R Z6982 u28 28),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R Z7768 u28 28) u64 64),(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4672,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1507,Z5436,Z1507,Z1507⟩,⟨(R u45 Z2336 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R Z4912 u78 78),Z1029,Z1029⟩,⟨Z1781,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1781,Z1781⟩,⟨(R u49 Z2688 49),(R Z7422 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4152 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1192 87),(R Z5075 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,(R Z6851 u30 30),Z2018,Z2018⟩,⟨(R u107 Z3037 107),(R Z7629 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z485,Z4433,Z485,Z485⟩,⟨Z1345,Z5262,Z1345,Z1345⟩,⟨(R u107 Z2238 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3375,(R Z7836 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z746 u16 16),Z4744,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5494 u112 112),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2505 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,⟨Z1067,Z4939,Z1067,Z1067⟩,⟨Z1844,Z6322,Z1844,Z1844⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7449 u28 28),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4204,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1219 56),(R Z5118 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2058,(R (R Z6925 u16 16) u80 80),Z2058,Z2058⟩,⟨(R u45 Z3125 45),(R Z7658 u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u43 Z521 43),Z4468,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1372 27),(R Z5306 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2272 107),Z7198,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,(R Z5620 u112 112),Z1602,Z1602⟩,⟨(R u113 Z2521 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4829,Z932,Z932⟩,⟨Z1662,Z5742,Z1662,Z1662⟩,⟨(R u49 Z2579 49),(R (R Z7374 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z4077,Z192,Z192⟩,⟨(R Z1121 u30 30),Z5003,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1888,Z6719,Z1888,Z1888⟩,⟨(R (R u56 Z2862 56) u64 64),Z7507,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z392,Z4272,Z392,Z392⟩,⟨Z1286,(R Z5177 u78 78),Z1286,Z1286⟩,⟨Z2176,(R Z6962 u30 30),Z2176,Z2176⟩,⟨Z3239,(R Z7729 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z607,Z4566,Z607,Z607⟩,⟨(R Z1491 u30 30),Z5373,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2321 109),(R (R Z7264 u30 30) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R Z4871 u112 112),Z1001,Z1001⟩,⟨Z1731,(R Z5856 u112 112),Z1731,Z1731⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7399,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z249,(R Z4126 u78 78),Z249,Z249⟩,⟨Z1145,(R Z5050 u112 112),Z1145,Z1145⟩,⟨(R u102 Z1984 102),(R Z6792 u64 64),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7588 u28 28) u30 30),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z459,Z4327,Z459,Z459⟩,⟨(R (R Z1333 u28 28) u30 30),Z5216,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2223 43),(R Z6999 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3321,(R (R Z7786 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z659 109),(R Z4676 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1514,Z5455,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R Z4920 u78 78),Z1034,Z1034⟩,⟨(R u43 Z1801 43),(R (R Z6265 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2712 113),Z7426,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z309,(R Z4165 u78 78),Z309,Z309⟩,⟨(R u87 Z1196 87),(R (R Z5083 u78 78) u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,(R Z6880 u64 64),Z2032,Z2032⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7643 u28 28) u30 30),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z499,Z4444,Z499,Z499⟩,⟨Z1349,Z5270,Z1349,Z1349⟩,⟨Z2242,(R (R Z7136 u28 28) u64 64),Z2242,Z2242⟩,⟨Z3395,(R Z7848 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z750,(R Z4752 u78 78),Z750,Z750⟩,⟨Z1575,Z5599,Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩⟩,⟨⟨⟨Z175,Z4016,Z175,Z175⟩,⟨Z1076,(R Z4947 u112 112),Z1076,Z1076⟩,⟨Z1856,Z6384,Z1856,Z1856⟩,⟨(R u56 Z2795 56),(R Z7454 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u87 Z346 87),Z4215,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1229 87),(R Z5126 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2068 56),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u109 Z3150 109),(R Z7677 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4528,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5318,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u45 Z2298 45),(R Z7218 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩,⟨⟨Z883,Z4784,Z883,Z883⟩,⟨(R u87 Z1612 87),Z5637,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2527 49),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32213 ok32213)
