import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250817) (lf 8560118003799113007142) (lf 57349)) (node (lf 102815948431499) (lf 837756401773658142) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 112161729380396) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 140753327874156) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454313395251101828) (lf 3375413) (lf 1153052357899960362) (lf 7379454313395251101828)) (node (lf 133053122240658) (lf 918844284810657864) (lf 133053122240658) (lf 133053122240658)) (node (lf 130306960629957) (lf 8265042165009354391606) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 8781496930589865377800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691192343) (lf 3449251) (lf 8560145037491505184828) (lf 3691192343)) (node (lf 106115288719529) (lf 7379535382582227583000) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609906966672) (lf 123158187999296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144046262788341966) (lf 1098979471933243404) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1302673) (lf 136352529055790) (lf 1302673) (lf 1302673)) (node (lf 69823350956063) (lf 8265042151815214858270) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 140751649439752) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 1153029266276384782) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 873778601320824964) (lf 3293443) (lf 1153025969352065062) (lf 873778601320824964)) (node (lf 7315234829) (lf 927833891879370792) (lf 7315234829) (lf 7315234829)) (node (lf 99135754527527676485877828) (lf 927843783054671918) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 7674485120582419595272) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 7674728338052042227762) (lf 9887797121270128132100)) (node (lf 1499191) (lf 1117005966950203470) (lf 1499191) (lf 1499191)) (node (lf 100949364644899552838074382) (lf 139650191573046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 9003074032256896827400) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 107212988088350) (lf 1153049060572987452) (lf 10330573028832560988180)) (node (lf 1531963) (lf 8265042148516679974936) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 8855392028460266979400) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 1062963868517138444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 136350046027806) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 950363984912433172) (lf 1827037) (lf 1827037)) (node (lf 141303956283625) (lf 7231889370199221420052) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 9002812842170206535722) (lf 2617319431)) (node (lf 7449468943) (lf 109960827043886) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443769540) (lf 927853678659469358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 3359063) (lf 7010609525898806263864) (lf 113810124955783)) (node (lf 101717107859607) (lf 6862900447727854010392) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750412365) (lf 8265096210403906191418) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873069) (lf 1098959680723648524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080595987) (lf 878304192119652376) (lf 8781713133058793504830) (lf 2080595987)) (node (lf 138001528610995) (lf 139648178307096) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038938879508502) (lf 123158993305676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 8781397854696597929998) (lf 16846332147) (lf 16846332147))) (node (node (lf 100616656707719) (lf 13826023502) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 9371783751342576058408) (lf 17248559295) (lf 17248559295)) (node (lf 6510321749) (lf 1062965521945559082) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 8781496937186935144468) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9740061028098481635332) (lf 3260711) (lf 8560145027595900534826) (lf 9740061028098481635332)) (node (lf 1369129474180087848) (lf 864793392700719162) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 59928820162629) (lf 17046683694) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820872) (lf 9002812823478508863496) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013707411) (lf 3178857) (lf 1153029269094957112) (lf 12013707411)) (node (lf 8120639543) (lf 94568200896536) (lf 8120639543) (lf 8120639543)) (node (lf 114912858284177) (lf 7600977398250670227520) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324303) (lf 1062942977795899404) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1810581) (lf 1008913529518686238) (lf 8781713142954398154832) (lf 1810581)) (node (lf 1423172670715281452) (lf 8264961087021922041886) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777753) (lf 131955623329876) (lf 1777753) (lf 1777753)) (node (lf 136355885498580) (lf 1153022669206519822) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 7046897705) (lf 17047249022) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 8855446054063609479208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 1062965523153518652) (lf 1826975) (lf 1826975)) (node (lf 141304358985919) (lf 8781713109969049321492) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 1157564758855778496) (lf 7010609516003201613862) (lf 548871)) (node (lf 128655344107691) (lf 927828394321231902) (lf 128655344107691) (lf 128655344107691)) (node (lf 13490512007) (lf 123156845821996) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 747672307484426248) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3424567) (lf 7674674294856513683506) (lf 1138699)) (node (lf 3825623061) (lf 1080973871396290632) (lf 3825623061) (lf 3825623061)) (node (lf 1062970472298815690) (lf 112162400469046) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063144) (lf 8560145008904202862600) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893319) (lf 3219847) (lf 1153025970828460092) (lf 10268893319)) (node (lf 136901614297257) (lf 102264782405656) (lf 136901614297257) (lf 136901614297257)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 936852081955274764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12953313425) (lf 918841538581725238) (lf 12953313425) (lf 12953313425)) (node (lf 34638576082975) (lf 112160789856286) (lf 34638576082975) (lf 34638576082975)) (node (lf 9150593986187708924056) (lf 122606955347980) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2039929) (lf 8781713106670514438158) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1153049059096592422) (lf 4630585349)) (node (lf 130304812884139) (lf 1116985076229275688) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614661) (lf 900825483422728238) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 6567707497755597504520) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3227973) (lf 1153029268692303922) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 1080987065535823968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858267791) (lf 105565599039546) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 801718802353078284) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 107215269789760) (lf 9003083068043453907004) (lf 84122774184073)) (node (lf 33539064487963) (lf 9150503878454858579992) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002018649834406084) (lf 123158724870216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 1099008059235991564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15369347205) (lf 927851487487967304) (lf 15369347205) (lf 15369347205)) (node (lf 9371810785588751548574) (lf 918826688060964904) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 1044957719029415956) (lf 1810587) (lf 1810587)) (node (lf 136905641238713) (lf 1153014973027663892) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 34637770711055) (lf 131951059927086) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 13690830894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 7010528434717234380808) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 3375457) (lf 8781496956978144444472) (lf 927828394321764490)) (node (lf 105015642742935) (lf 7822131139562495524888) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192783) (lf 123157785346106) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 855775192826560524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 1008913529116033048) (lf 1153052359242137662) (lf 1269907)) (node (lf 138001260109995) (lf 92369580261406) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 139651667968076) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 1153014972625010702) (lf 16846315699) (lf 16846315699))) (node (node (lf 100066833784966) (lf 14228676692) (lf 100066833784966) (lf 100066833784966)) (node (lf 17248559289) (lf 8265006128515753967656) (lf 17248559289) (lf 17248559289)) (node (lf 15101305037) (lf 950360688390766642) (lf 15101305037) (lf 15101305037)) (node (lf 17114816699) (lf 8781505944386189901844) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205152083657170948) (lf 3195179) (lf 1153025969620500522) (lf 9740205152083657170948)) (node (lf 1369155863667114024) (lf 1008908580776837178) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 59928551661581) (lf 102266795671606) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 7231952413996934955016) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1220629) (lf 3342697) (lf 9002947957855609290808) (lf 1220629)) (node (lf 66524279136281) (lf 1008889885857529880) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709085556937) (lf 112163071557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332567834670) (lf 846774590507466764) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 8781713156148537688168) (lf 1302559)) (node (lf 12953559213) (lf 7084387480700872769566) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 131956428636256) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 8560136005003482988558) (lf 2023543) (lf 2023543))) (node (node (lf 15637749927) (lf 864774701003046936) (lf 15637749927) (lf 15637749927)) (node (lf 112713432342661) (lf 1008900880973807660) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 1071979319612260414) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310388927) (lf 6936741474914936373286) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 8707709970787567370278) (lf 1204357)) (node (lf 1417261) (lf 10604380190) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 837769590141796398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 846751500762972168) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 3391803) (lf 1153022671622438962) (lf 10403045515)) (node (lf 7852154901) (lf 927853683088670796) (lf 7852154901) (lf 7852154901)) (node (lf 44535523106831) (lf 8855392018564662329398) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052578913616040) (lf 8560226073697495678984) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671546503) (lf 3408255) (lf 8781532987974186729532) (lf 10671546503)) (node (lf 136902151184537) (lf 7822284261949826400280) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 7584211025) (lf 1098981670956531724) (lf 7584211025) (lf 7584211025))) (node (node (lf 1581201) (lf 918841538850160698) (lf 1581201) (lf 1581201)) (node (lf 69823216672815) (lf 8265096195010743402526) (lf 69823216672815) (lf 69823216672815)) (node (lf 761883) (lf 122608163454988) (lf 761883) (lf 761883)) (node (lf 13872496543863466033208) (lf 6936723450620822208532) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 9003083055948826001446) (lf 10000343173)) (node (lf 4228243499) (lf 918828891647868972) (lf 4228243499) (lf 4228243499)) (node (lf 128107132035269) (lf 1008911876090232878) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9002677715489687502856) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 3457353) (lf 8707908135768241799218) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 1117024658647875696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131405532684431) (lf 8855337977568157040698) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 765693303332175884) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12416393365) (lf 131954482741360) (lf 8560172060188781084734) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 113259898847256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002017000365523092) (lf 136352864600136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 6789068429939049660430) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15302197380) (lf 13423370312) (lf 15302197380) (lf 15302197380)) (node (lf 1581121) (lf 11274666024) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 1004407181648838694) (lf 1728715) (lf 1728715)) (node (lf 141303956054201) (lf 7010591491709087449108) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 7583686701) (lf 837769595913191478) (lf 7583686701) (lf 7583686701)) (node (lf 5302214667) (lf 1080987063388209198) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 8707628889501600137224) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3490145) (lf 8560145035292481929272) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 9371657641756916432920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192777) (lf 136351925076026) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 140748628738060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671579275) (lf 1144021517937393688) (lf 1153049061109858372) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 837756396002197534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728663) (lf 9150593980134220103758) (lf 1728663) (lf 1728663)) (node (lf 7852679253) (lf 8707664921597154050062) (lf 7852679253) (lf 7852679253))) (node (node (lf 126456052375686) (lf 15033172035) (lf 126456052375686) (lf 126456052375686)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 1062965522482430002) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 8781532965983954173972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261111943) (lf 3178801) (lf 1153029268155433002) (lf 110512261111943)) (node (lf 7718002739) (lf 918839886764146752) (lf 7718002739) (lf 7718002739)) (node (lf 100344827939109294114947084) (lf 7600923349557583544374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 8781478916191355863048) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5704458261) (lf 3309933) (lf 1153049060304551992) (lf 5704458261)) (node (lf 3825541145) (lf 7527091320773662916632) (lf 3825541145) (lf 3825541145)) (node (lf 123709085556881) (lf 8855365002464456196160) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058063) (lf 1098976173398310924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777367054) (lf 107214866432046) (lf 1153052362060709992) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 9371783745845017919518) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901705) (lf 136355548954736) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 1153024868229808142) (lf 8523800679) (lf 8523800679))) (node (node (lf 15637749897) (lf 954846693550620696) (lf 15637749897) (lf 15637749897)) (node (lf 117111747289221) (lf 100067101294636) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 1098994320709419076) (lf 17248821465) (lf 17248821465)) (node (lf 9445881518900173848766) (lf 8707628905994274553894) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 7674701309857208188966) (lf 1597575)) (node (lf 33538124898317) (lf 837761899331797032) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 12214255662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 140746615259144) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3375425) (lf 7674701316454277955634) (lf 13624500363)) (node (lf 7852236821) (lf 13691387980) (lf 7852236821) (lf 7852236821)) (node (lf 100949364644900102929465414) (lf 9371954895824997842998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 1153035862943596552) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 3539327) (lf 8781587031169715273788) (lf 1253401)) (node (lf 1116998273120780440) (lf 9371810764144247308312) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 102762974726248130400632900) (lf 7822347338732888768584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 1098982770468175884) (lf 7584161873) (lf 7584161873))) (node (node (lf 15100747921) (lf 918841539252813888) (lf 15100747921) (lf 15100747921)) (node (lf 140200686117051) (lf 123155906297886) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 17181696012) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 6567806583544469602324) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 6936777505910978658346) (lf 13221666949)) (node (lf 3154436111) (lf 11543904300) (lf 3154436111) (lf 3154436111)) (node (lf 128106595131529) (lf 918844280247222318) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 6936723444023752441864) (lf 1876165) (lf 1876165))) (node (node (lf 113809185431691) (lf 3342673) (lf 9003074055346641010738) (lf 113809185431691)) (node (lf 135802102669491) (lf 1144050654458658936) (lf 135802102669491) (lf 135802102669491)) (node (lf 8781650092566125265038) (lf 112162668904506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749316948012) (lf 855765297221763084) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 14563877001) (lf 1597584) (lf 1153035866567475262) (lf 14563877001)) (node (lf 138001394393267) (lf 123155503644696) (lf 138001394393267) (lf 138001394393267)) (node (lf 778263) (lf 9150512914241415659596) (lf 778263) (lf 778263)) (node (lf 1153054011597586640) (lf 6936723447322287325198) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 88858040197222780681601030) (lf 1080976073842098252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 7084387486198430908456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1663131) (lf 950362886877184042) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 9002839851673342902292) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1122313) (lf 3522847) (lf 8781496949281563050026) (lf 1122313)) (node (lf 4362444841) (lf 1080963975791640630) (lf 4362444841) (lf 4362444841)) (node (lf 15772278987) (lf 16107044910) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 7674647250169005228040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3195235) (lf 7674728341350577111096) (lf 1204243)) (node (lf 1515577) (lf 8264898033328603856920) (lf 1515577) (lf 1515577)) (node (lf 132505178595533) (lf 7822320312737077985344) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 855777391849848844) (lf 1957999) (lf 1957999))) (node (node (lf 1269909) (lf 878304192522305566) (lf 1153055658179723332) (lf 1269909)) (node (lf 4362575931) (lf 10603577374) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 136353267253326) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 6936804512115580141582) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7046766631) (lf 16107044931) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 112161460944936) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 1044951124375568440) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 1153035863748902932) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 110512261177481) (lf 3326257) (lf 1153049059365027882) (lf 110512261177481)) (node (lf 133602945163411) (lf 1080969473349779520) (lf 133602945163411) (lf 133602945163411)) (node (lf 130305886871749) (lf 9150449851752004452406) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 7231970428395444469768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295408773) (lf 3252619) (lf 1153052358839484472) (lf 14295408773)) (node (lf 66524816023593) (lf 9150404799263056248856) (lf 66524816023593) (lf 66524816023593)) (node (lf 132505178546321) (lf 8265096213702441074752) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 882806686598234124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014032031887) (lf 123151745138723) (lf 1153055660864077932) (lf 105014032031887)) (node (lf 35738356211743) (lf 8265006123018195828766) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 1004400582565707784) (lf 14564368585) (lf 14564368585)) (node (lf 16712130791) (lf 8707718964792682594318) (lf 16712130791) (lf 16712130791))) (node (node (lf 90067113590792198824411146) (lf 10201727000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 140753059340392) (lf 876645) (lf 876645)) (node (lf 141304358969537) (lf 8781451911086266007590) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 90117) (lf 141303419248833) (lf 8781478932684030279718) (lf 90117)) (node (lf 129205167038635) (lf 864777999537930270) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302181895) (lf 8265069181109560524844) (lf 5302181895) (lf 5302181895)) (node (lf 1892581) (lf 140753462091886) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 1153055656434892842) (lf 7379454317793297612932)) (node (lf 133053390676114) (lf 927851484065415240) (lf 133053390676114) (lf 133053390676114)) (node (lf 8707854109071898132676) (lf 8855337975369133785142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 1153024867827154952) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691241495) (lf 3506553) (lf 8707718990081450033212) (lf 3691241495)) (node (lf 106115288719513) (lf 7527109335172172431384) (lf 106115288719513) (lf 106115288719513)) (node (lf 8855446076609906933904) (lf 9371954901322555981888) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144045712696983758) (lf 140749836845068) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1581215) (lf 1597486) (lf 1581215) (lf 1581215)) (node (lf 34638576148527) (lf 109961766567966) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 140752454746120) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 1153035863346249742) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1153029267886997542) (lf 1089541)) (node (lf 59927477723149) (lf 954855489643642920) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 1008908577555300398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 8559928836122088685576) (lf 7315693637) (lf 7315693637))) (node (node (lf 1207006484530044938) (lf 3547567) (lf 8560172053591711318066) (lf 1207006484530044938)) (node (lf 31339772796967) (lf 13825605710) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405666967755) (lf 7527136375461634375738) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 1153051256106614792) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573028832560988168) (lf 107213927612460) (lf 8781713131959281877052) (lf 10330573028832560988168)) (node (lf 34638710399027) (lf 109961363914776) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771093) (lf 116561655005256) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 140751447654412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11611218053) (lf 13087801408) (lf 11611218053) (lf 11611218053)) (node (lf 140200551833759) (lf 139648580960286) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810643) (lf 1004407180440879124) (lf 1810643) (lf 1810643)) (node (lf 141303956283609) (lf 8560054943508725055508) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 1153019372550635562) (lf 2617368583)) (node (lf 25841409253391) (lf 112159850332206) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 1008918473160097838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 6567806576947399835656) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 3424599) (lf 7674692312553558081592) (lf 711647915559436422)) (node (lf 135802102669479) (lf 7084261376612771282968) (lf 135802102669479) (lf 135802102669479)) (node (lf 62127843434573) (lf 116560715481146) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 140747420631052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080595979) (lf 878307490654584856) (lf 9003074061943710777406) (lf 2080595979)) (node (lf 105015911211163) (lf 6862945487022662680606) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 9371954907919625748556) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 1153012773601722382) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005875314855) (lf 1080980471888609364) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 7527136365566029725736) (lf 12953559225) (lf 12953559225)) (node (lf 6510321741) (lf 1071972721200316458) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 1153024868632461332) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9740205152082650513412) (lf 3309863) (lf 8707718980185845383210) (lf 9740205152082650513412)) (node (lf 11216124835161132335144) (lf 900822189719748666) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 44535388872717) (lf 7084387493895012302902) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 1153019370268934152) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3211625) (lf 8560226100085774745656) (lf 12013723795)) (node (lf 35737953558553) (lf 819738698689396760) (lf 35737953558553) (lf 35737953558553)) (node (lf 132506252353743) (lf 8265060184905422045248) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 1098971775351734284) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1810621) (lf 1080971123556745246) (lf 1153051260938453072) (lf 1810621)) (node (lf 106115557187757) (lf 9150404802561591132190) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288981) (lf 136353669906516) (lf 6510288981) (lf 6510288981)) (node (lf 1117027414004498644) (lf 7010609502809062080526) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7046766601) (lf 711652313672171544) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 123156577386536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1062972120223285308) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 9003074038853966594068) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564758318907584) (lf 7231970444888118886438) (lf 77978150488493595035746308)) (node (lf 128654404575370) (lf 1008893187614048286) (lf 128654404575370) (lf 128654404575370)) (node (lf 15503843527) (lf 131952938975276) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 765686706262343688) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3506487) (lf 8707691962986127622194) (lf 1006739467)) (node (lf 7852204083) (lf 1117002668415320136) (lf 7852204083) (lf 7852204083)) (node (lf 1062970472097464516) (lf 8855364996966898057270) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855486620552901755048) (lf 1153025967338799112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282175639) (lf 3416479) (lf 7674728343549600366652) (lf 12282175639)) (node (lf 136901614297241) (lf 9371783742546483036184) (lf 136901614297241) (lf 136901614297241)) (node (lf 679955) (lf 139650862661696) (lf 679955) (lf 679955)) (node (lf 7584211053) (lf 1044938474622779404) (lf 7584211053) (lf 7584211053))) (node (node (lf 1253521) (lf 13087719478) (lf 1253521) (lf 1253521)) (node (lf 69823216705583) (lf 9371864810638310735902) (lf 69823216705583) (lf 69823216705583)) (node (lf 761939) (lf 116010422517772) (lf 761939) (lf 761939)) (node (lf 66528306077753) (lf 1153051256509267982) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 8781713119864653971494) (lf 1409392645)) (node (lf 15906349229) (lf 11275468840) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147973) (lf 918839882200645678) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3293509) (lf 8560226096787239862322) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 1117015862554853472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131405666967695) (lf 9371810782835944980538) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 846754799297871884) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893321) (lf 109964250185800) (lf 1153052359107919932) (lf 10268893321)) (node (lf 67624059232307) (lf 112160387203096) (lf 67624059232307) (lf 67624059232307)) (node (lf 8117540287063797563540) (lf 9371954905720602493000) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 140753326931980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11544100996) (lf 954873085252239432) (lf 11544100996) (lf 11544100996)) (node (lf 1144019871287689374) (lf 927833887449923624) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827019) (lf 1062965520469164052) (lf 1827019) (lf 1827019)) (node (lf 136905641107641) (lf 7674647256766074994708) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 9002839863767970807850) (lf 13355786375)) (node (lf 61026049777679) (lf 136349106503726) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 1008919572671741998) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 7231889363602151653384) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 3408225) (lf 1153024871048380472) (lf 927828394321764486)) (node (lf 135802505322663) (lf 8264852997332330070040) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395977) (lf 9371954898024021098554) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 936839987327189004) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269899) (lf 1080971123154092056) (lf 1153055657777070142) (lf 1269899)) (node (lf 7010609527555859234970) (lf 9371702681051725103134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777815) (lf 8855392031758801862734) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 6789203537927871021070) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 126456052383911) (lf 1080987068958376032) (lf 126456052383911) (lf 126456052383911)) (node (lf 1153027620231151800) (lf 9150449844055423057960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843421) (lf 950363986925699122) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 9002866873271107174420) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 92918464454791) (lf 3244331) (lf 7674728333653995716650) (lf 92918464454791)) (node (lf 1466419) (lf 12483428410) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 9371783759039157452854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 7674674271766769500168) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1677893651) (lf 3178861) (lf 1153035866164822072) (lf 1677893651)) (node (lf 4362543145) (lf 10200924184) (lf 4362543145) (lf 4362543145)) (node (lf 132505178579145) (lf 9371864829330008408128) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 882803388063301644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960965571011592206) (lf 900827139132686376) (lf 9003074085033454960744) (lf 10551960965571011592206)) (node (lf 105565801365676) (lf 8264979101420431556638) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288969) (lf 136354475212896) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 8707709957593427836942) (lf 8523817079) (lf 8523817079))) (node (node (lf 128105521160359) (lf 900803498022076440) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 11543101484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1098994320306765886) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 7010528451209908797478) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 9002857875967457067046) (lf 1597573)) (node (lf 4094009387) (lf 1144001176435408926) (lf 4094009387) (lf 4094009387)) (node (lf 1646665) (lf 864791188308672558) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 936823494652559368) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3506491) (lf 8560136024794692288562) (lf 11476787339)) (node (lf 4094107669) (lf 1008918476381487180) (lf 4094107669) (lf 4094107669)) (node (lf 61028331806735) (lf 116560447045686) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 8707800026287440527368) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3441023) (lf 1153029269363392572) (lf 12282224791)) (node (lf 136901614182553) (lf 8265006119719660945432) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728659) (lf 9150503904843137646664) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 140750105313292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1843345) (lf 1080971125435793466) (lf 1843345) (lf 1843345)) (node (lf 69823216672799) (lf 116558836432926) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 129756532932620) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 7010510426915794632724) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1122437) (lf 3178765) (lf 1153052357631524902) (lf 1122437)) (node (lf 3154468879) (lf 927836090902626348) (lf 3154468879) (lf 3154468879)) (node (lf 114912455598217) (lf 1080969471201902638) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 1153002877594271752) (lf 1941733) (lf 1941733))) (node (node (lf 9961448981879698046982) (lf 3391821) (lf 8781695112063214223410) (lf 9961448981879698046982)) (node (lf 105015777091763) (lf 16107307120) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092566125297862) (lf 109963645616186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 59930162339885) (lf 801722100888010764) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14563877013) (lf 136352529252472) (lf 9002893917958615629886) (lf 14563877013)) (node (lf 105016045559987) (lf 8265096191712208519192) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 139651399532616) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 8707529813608332689422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15302230148) (lf 1144024269602144328) (lf 15302230148) (lf 15302230148)) (node (lf 4362592317) (lf 7084369471799921393704) (lf 4362592317) (lf 4362592317)) (node (lf 2056403) (lf 140752454991910) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360920) (lf 7231952420594004721684) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 4362461225) (lf 864791193677463606) (lf 4362461225) (lf 4362461225)) (node (lf 13893214411) (lf 1117015860944044078) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 1153014972222357512) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940559) (lf 3514795) (lf 8707718987882426777656) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 6715371531134182948888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12396644407632502292552) (lf 139650460008506) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1080994218401956012) (lf 801734195516096524) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12550660251) (lf 878294296917508126) (lf 9003074065242245660740) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 864777994169073694) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827015) (lf 123159127523406) (lf 1827015) (lf 1827015)) (node (lf 8121131109) (lf 8781451897892126474254) (lf 8121131109) (lf 8121131109))) (node (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7822320299542938452008) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 140752455090226) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 9002893894868871446548) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 92918464454789) (lf 3211569) (lf 8560226092389193351210) (lf 92918464454789)) (node (lf 92487031319406406267060242) (lf 927847086018904128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100344827939109294114897932) (lf 7822284278442500816950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 9002839845076273135624) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108257235091) (lf 3342701) (lf 8781713129760258621496) (lf 117108257235091)) (node (lf 8120639529) (lf 7822239225953552613400) (lf 8120639529) (lf 8120639529)) (node (lf 132505178579089) (lf 9150512907644345892928) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735759) (lf 140749434142732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546511) (lf 107215269134382) (lf 1153055660595642472) (lf 10671546511)) (node (lf 35738356244511) (lf 7527136360068471586846) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 139654083887216) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 7231979438893234110478) (lf 8523800631) (lf 8523800631))) (node (node (lf 1044936279962468488) (lf 1008889889079164952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 125907840311429) (lf 102266124582956) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821457) (lf 140751649931332) (lf 17248821457) (lf 17248821457)) (node (lf 9408965512754617893054) (lf 9002776811174164250662) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 8560145025396877279270) (lf 1204363)) (node (lf 59926403964941) (lf 864783497096069160) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 1144014369366392878) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 6124958618387998687240) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820593553129611) (lf 3408193) (lf 8560145031993947045938) (lf 909820593553129611)) (node (lf 1387141674337452052) (lf 1144026465202847820) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 100948774286038799349235726) (lf 131953610063926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 107213658325027) (lf 1153035866433257532) (lf 31337759285257)) (node (lf 1116994424628641944) (lf 7527172385566955733016) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 102762089264516544363790356) (lf 8265069196502723313736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 140750239547404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1008911880251703440) (lf 954870336271843392) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 140200686117047) (lf 9371954882630858309662) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 1004407180038225934) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 6789167512429386874900) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1613957) (lf 3326221) (lf 7231925411090868355114) (lf 1613957)) (node (lf 7449468967) (lf 100065222246446) (lf 7449468967) (lf 7449468967)) (node (lf 128107668971721) (lf 1008916274136809518) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3375445) (lf 1153051258925187122) (lf 113809185431687)) (node (lf 105015777091751) (lf 17046831230) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092016033906830) (lf 9371864826031473524794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429720636300764741676) (lf 882786895388639244) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14564139161) (lf 139651064135806) (lf 8707908142365311565886) (lf 14564139161)) (node (lf 103916399583387) (lf 131951596797976) (lf 103916399583387) (lf 103916399583387)) (node (lf 974919) (lf 113263388508236) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 7674593210272011567118) (lf 1990771) (lf 1990771))) (node (node (lf 88859811120685952419553314) (lf 1117004870861127756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691421881) (lf 7822257249148155150376) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056347) (lf 1004406082405629994) (lf 2056347) (lf 2056347)) (node (lf 9445854497302006923448) (lf 1153022669609173012) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 40133852209159) (lf 3162407) (lf 9002857878166480322602) (lf 40133852209159)) (node (lf 7583670313) (lf 1116992772810670134) (lf 7583670313) (lf 7583670313)) (node (lf 13893197963) (lf 1144046255204073518) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 8560090965708674318344) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 3228003) (lf 8560172056890246201400) (lf 3422724115)) (node (lf 4362543159) (lf 9150341748868272947224) (lf 4362543159) (lf 4362543159)) (node (lf 114912858316945) (lf 8265042170506912530496) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574799) (lf 882798990016725004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1548443) (lf 878307491057238046) (lf 8707908152260916215888) (lf 1548443)) (node (lf 35738222026797) (lf 1144001175226794014) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 139651802185806) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 7010591488410552565774) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 55530505183301) (lf 113260972589096) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843423) (lf 1062965522885083192) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 8707908119275567382548) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261243017) (lf 3195187) (lf 9003074050948594499626) (lf 110512261243017)) (node (lf 133603213598867) (lf 1116998270368809024) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510062301381) (lf 105565330604086) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899561) (lf 7674692286165279014920) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954846693886673028) (lf 3375481) (lf 1153055657374416952) (lf 954846693886673028)) (node (lf 66524816023577) (lf 100065759117336) (lf 66524816023577) (lf 66524816023577)) (node (lf 8855446076609906966728) (lf 116561118134336) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374758) (lf 936849882931986444) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 105014031999119) (lf 123151745310766) (lf 1153055660998295662) (lf 105014031999119)) (node (lf 69823350956087) (lf 105563719991326) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885013) (lf 950360685572194312) (lf 16711885013) (lf 16711885013)) (node (lf 16712130743) (lf 8781505941087655018510) (lf 16712130743) (lf 16712130743))) (node (node (lf 90068884532267570048622626) (lf 756691608480841758) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 140753059438696) (lf 876647) (lf 876647)) (node (lf 141304358904033) (lf 1153019372282200102) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 90119) (lf 1157564758855909600) (lf 9002839861568947552294) (lf 90119)) (node (lf 129204227498123) (lf 900806796556959774) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893181639) (lf 113261241024556) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 140753864646772) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399558) (lf 3506485) (lf 7010591508201761865778) (lf 7379454317793767399558)) (node (lf 1089973376620322962) (lf 954873081829687368) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 990906280989769924) (lf 109963377180726) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 7231979435594699227144) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893331) (lf 3539321) (lf 8781505966376422457404) (lf 10268893331)) (node (lf 136902151184567) (lf 7822257240352062128152) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855446076609772716176) (lf 131954281152576) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 855787287454646284) (lf 1974385) (lf 1974385))) (node (node (lf 1843359) (lf 139651063988270) (lf 1843359) (lf 1843359)) (node (lf 34638576148511) (lf 8265060166213724373022) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 116008409006092) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 8707908115977032499214) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1153035864956862502) (lf 872488965)) (node (lf 12684992683) (lf 1008898685172187176) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527527676485877768) (lf 12482723886) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1152999579059339272) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3178821) (lf 8707746006181656166450) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 1117009265485086804) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858300559) (lf 8265006138411358617658) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1153052355618258952) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560971784) (lf 13087408174) (lf 9003074060844199149628) (lf 10330573028832560971784)) (node (lf 34638710399019) (lf 8265060162915189489688) (lf 34638710399019) (lf 34638710399019)) (node (lf 134705007206549) (lf 8855446071655795523656) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363537) (lf 1062977062656868364) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15369347241) (lf 1144021520621748288) (lf 15369347241) (lf 15369347241)) (node (lf 864796144299327646) (lf 94569274638376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810635) (lf 950367283447365652) (lf 1810635) (lf 1810635)) (node (lf 141303956283577) (lf 8707628896098669903892) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 6936804527508742930474) (lf 9597689991)) (node (lf 61026049810471) (lf 113259361976366) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 1080976068271767598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 6789167505832317108232) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 3359067) (lf 8560136028093227171896) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 7379409281792660979736) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750412361) (lf 8855446063959214129210) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 765703198936973324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959676955) (lf 900827138058944536) (lf 1153051259730493502) (lf 3959676955)) (node (lf 138001528610987) (lf 7084306415907579953182) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 136353133035596) (lf 1827033) (lf 1827033)) (node (lf 16846348531) (lf 6936741461720796839950) (lf 16846348531) (lf 16846348531))) (node (node (lf 127004935774343) (lf 14227767331) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197728441) (lf 7600923341861002149928) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 1098994318964588586) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 7231979442191768993812) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 8781505956480817807402) (lf 79791760605869319544422404)) (node (lf 1369155862459154472) (lf 918836588229263418) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 59928820162573) (lf 8264979114614571089974) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 6936804508817045258248) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3228009) (lf 8707800052675719594040) (lf 12013756563)) (node (lf 66524816023607) (lf 864774695634190360) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573265) (lf 8855355995265201438784) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438291503) (lf 140748897206284) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832607381) (lf 1116999920575774750) (lf 1153052360450097232) (lf 14832607381)) (node (lf 12953559227) (lf 100066161770526) (lf 12953559227) (lf 12953559227)) (node (lf 5973385289) (lf 139652204838996) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 7231970431693979353102) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12416524455) (lf 756688309945958424) (lf 12416524455) (lf 12416524455)) (node (lf 117111747322053) (lf 139649252048936) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 140751649865788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358887615) (lf 1153051256911921172) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1106053) (lf 9482770504547611443392) (lf 7674692302657953431590) (lf 1106053)) (node (lf 1053944578930204810) (lf 1080950781652107294) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893165191) (lf 136350985551916) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 801715503818178568) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3178809) (lf 8781478939281100046386) (lf 2885787659)) (node (lf 4094058517) (lf 13422952520) (lf 4094058517) (lf 4094058517)) (node (lf 1062970472298815684) (lf 113261912113206) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150634525732254580904) (lf 7674728314962298044424) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3359103) (lf 8560172059089269456956) (lf 10671546515)) (node (lf 106115288604825) (lf 7527136356769936703512) (lf 106115288604825) (lf 106115288604825)) (node (lf 1745107) (lf 7600977402648716738632) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 1062952873400696844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1581209) (lf 878307492936286266) (lf 1581209) (lf 1581209)) (node (lf 69823216705567) (lf 8265069173412979130398) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 116010825220108) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 1153052356020912142) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 9003074048749571244070) (lf 4630618117)) (node (lf 129754989961386) (lf 1144006673993547816) (lf 129754989961386) (lf 129754989961386)) (node (lf 110514274869385) (lf 927847081589604398) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908965) (lf 7674512142180183867400) (lf 1908965) (lf 1908965))) (node (node (lf 25840603750407) (lf 3342661) (lf 9002947954557074407474) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 15033565280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 113813078204559) (lf 7600959380553625829434) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 855761998686830604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416393367) (lf 112163273441356) (lf 1153055657642852412) (lf 12416393367)) (node (lf 34638576115755) (lf 7822347312344609701912) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 131954818023496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 140753461166092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15302230184) (lf 1008916280780783688) (lf 15302230184) (lf 15302230184)) (node (lf 1144019871287656606) (lf 1008898681950552104) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056415) (lf 140752454844436) (lf 2056415) (lf 2056415)) (node (lf 141303956185305) (lf 8707664924895688933396) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 1153022671085568042) (lf 10134610055)) (node (lf 61027123585039) (lf 1179694) (lf 61027123585039) (lf 61027123585039)) (node (lf 1663051) (lf 13825065006) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7674611221371986198536) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 3440993) (lf 7231979461982978293816) (lf 927828394254614662)) (node (lf 7010591510958326464662) (lf 9150296712871999160344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62127843418185) (lf 131953878499386) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 1044926379994693644) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1532059) (lf 1116999920173121560) (lf 1153035866970128452) (lf 1532059)) (node (lf 9224227824150620029098) (lf 94568603549726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 116562057658446) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 7231925395697705566222) (lf 2007157) (lf 2007157))) (node (node (lf 126455112851590) (lf 1117015865977405536) (lf 126455112851590) (lf 126455112851590)) (node (lf 1597507) (lf 105564391079976) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1004407182454145074) (lf 14832804045) (lf 14832804045)) (node (lf 16846250171) (lf 1153025968144105492) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 110510650499207) (lf 3309867) (lf 8560172049193664806954) (lf 110510650499207)) (node (lf 3959873587) (lf 1144016569598197818) (lf 3959873587) (lf 3959873587)) (node (lf 100344237589254090412032012) (lf 7379562420672666271798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404841) (lf 8560117987306438590472) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46730922074131) (lf 3195245) (lf 8707908139066776682552) (lf 46730922074131)) (node (lf 4362543129) (lf 7084369463003828371480) (lf 4362543129) (lf 4362543129)) (node (lf 114912724066449) (lf 7822347334334842257472) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192090831) (lf 1044932977064558604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960982613777399830) (lf 918841537642201128) (lf 1153051262549065832) (lf 10551960982613777399830)) (node (lf 1564735) (lf 9150422816960100646942) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 8781496933888400261134) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416524425) (lf 918817896531591192) (lf 12416524425) (lf 12416524425)) (node (lf 117111478853765) (lf 7379517379178834346028) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1099000917376532542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099733975230) (lf 7674611237864660615206) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1153024869840420902) (lf 1138823)) (node (lf 3020251149) (lf 92368640786472) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874311) (lf 954863182198259758) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1044909887320064008) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3195197) (lf 8707709977384637136946) (lf 13624270987)) (node (lf 7852236857) (lf 1080976070419546188) (lf 7852236857) (lf 7852236857)) (node (lf 61028197556239) (lf 9150593966940080570422) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3473791) (lf 8560226102284798001212) (lf 12282159239)) (node (lf 864792845495894168) (lf 9150449835259330035736) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1744981) (lf 112163608428616) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 1044939574134423564) (lf 7584194665) (lf 7584194665))) (node (node (lf 1843393) (lf 1116999922454822970) (lf 1843393) (lf 1843393)) (node (lf 69823216607263) (lf 8855446048566051340318) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007699) (lf 134154579509260) (lf 1007699) (lf 1007699)) (node (lf 13872496542763149099064) (lf 8707610881700160389140) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 1153055656166457382) (lf 13221568645)) (node (lf 7449468971) (lf 1080958478233501740) (lf 7449468971) (lf 7449468971)) (node (lf 128107668906181) (lf 12885426222) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 6272640657369000624136) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067773902854) (lf 3359055) (lf 1153049059901898802) (lf 9961593097067773902854)) (node (lf 101717107957927) (lf 1144046256412147824) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191291231262545068174) (lf 9371846811632964010042) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144620) (lf 828743699054886924) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 101715094446217) (lf 1179683) (lf 1153029269497610302) (lf 101715094446217)) (node (lf 105016045559979) (lf 116558433779736) (lf 105016045559979) (lf 105016045559979)) (node (lf 974937) (lf 8265069198701746569292) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 1153002877996924942) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1368103) (lf 927853686511222860) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 8264961092519480180776) (lf 4362592313) (lf 4362592313)) (node (lf 1728667) (lf 950357389318963242) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360888) (lf 7674674278363839266836) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 7583686697) (lf 927841588460765238) (lf 7583686697) (lf 7583686697)) (node (lf 15772262603) (lf 15033172014) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 6789203534629336137736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 3539297) (lf 9002866893062316474424) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 7084306412609045069848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912858317001) (lf 7527172407557188288576) (lf 114912858317001) (lf 114912858317001)) (node (lf 1067481769849749676) (lf 828755793682972684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550627475) (lf 107212987285534) (lf 1153051260133146692) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1008893184392413214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 9371954909019137376334) (lf 2023647) (lf 2023647)) (node (lf 8121131093) (lf 9002812826777043746830) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825541159) (lf 1144037463741677664) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 7822338313941447966760) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 950362887816708152) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 1153029266679037972) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 110510650499205) (lf 3244337) (lf 1153035865225297962) (lf 110510650499205)) (node (lf 102816619585683) (lf 954868683783176256) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724082885) (lf 8265006136212335362102) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 1153022668803866632) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408787) (lf 3342703) (lf 9003074058645175894072) (lf 14295408787)) (node (lf 8120639513) (lf 8264961083723387158552) (lf 8120639513) (lf 8120639513)) (node (lf 132506252353737) (lf 113262583201856) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 846777889042399244) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12819095703) (lf 109964249595950) (lf 9003083094431732973676) (lf 12819095703)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 1004384089891045384) (lf 8120901657) (lf 8120901657)) (node (lf 16712130803) (lf 7674701296663068655630) (lf 16712130803) (lf 16712130803))) (node (node (lf 1400875) (lf 1080947483117223960) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 105564659515436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 140751447679056) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358969585) (lf 1153014974235623462) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1597579) (lf 3260675) (lf 8707718977986822127654) (lf 1597579)) (node (lf 4094009357) (lf 900812294115098664) (lf 4094009357) (lf 4094009357)) (node (lf 57729259970569) (lf 864793387331960878) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206988890263601156) (lf 3440961) (lf 8707718984583891894322) (lf 1206988890263601156)) (node (lf 1387172460931514418) (lf 1008919575893114958) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 100949364644900102929465358) (lf 9372026953419035902006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 8781695088973470040072) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428896601853558792) (lf 13086605347) (lf 8707908141265799938108) (lf 10330428896601853558792)) (node (lf 9150449853405433495704) (lf 7600959361861928157208) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 102762974726248130400632852) (lf 8855365006862502707272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1062957271447273484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 9150666011339979096094) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 1071979316391034894) (lf 1007643) (lf 1007643)) (node (lf 141303956300009) (lf 6936741465019331723284) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1105927) (lf 3162383) (lf 8560090984400371990570) (lf 1105927)) (node (lf 4228243471) (lf 102264245534766) (lf 4228243471) (lf 4228243471)) (node (lf 119311039013001) (lf 1080973869248479278) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 7674593206973476683784) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3391829) (lf 1153052358436831282) (lf 113810124972175)) (node (lf 105015777091735) (lf 6198817661073102192664) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 13429734148748914294828) (lf 1044916484389896204) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7969822186296669536392) (lf 878288798956634136) (lf 8781695118660283990078) (lf 7969822186296669536392)) (node (lf 138001394393259) (lf 136349643374616) (lf 138001394393259) (lf 138001394393259)) (node (lf 581655) (lf 116561923440716) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 8560036925811680657422) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811084653856798556166) (lf 13691805772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575613) (lf 8264979106917989695528) (lf 12953575613) (lf 12953575613)) (node (lf 9224371956932425629850) (lf 950367284923760682) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854496202495295672) (lf 7010609506107596963860) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 40133852209157) (lf 3211559) (lf 1153024870108856362) (lf 40133852209157)) (node (lf 7583834157) (lf 12214992950) (lf 7583834157) (lf 7583834157)) (node (lf 8634004080183119200394) (lf 16643981358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 8707664918298619166728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422773267) (lf 3309923) (lf 8707746009480191049784) (lf 3422773267)) (node (lf 3825655849) (lf 92369177608216) (lf 3825655849) (lf 3825655849)) (node (lf 123709085573321) (lf 8855337980866691924032) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574767) (lf 936842186350477324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12684845205) (lf 900827138461597726) (lf 8781695128555888640080) (lf 12684845205)) (node (lf 4094124077) (lf 6863008537417445982238) (lf 4094124077) (lf 4094124077)) (node (lf 2023575) (lf 123159530176596) (lf 2023575) (lf 2023575)) (node (lf 1117027414004498644) (lf 7674674275065304383502) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 57727112241161) (lf 1144046259834699888) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336097181701) (lf 116559507521576) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827023) (lf 140751649833016) (lf 1827023) (lf 1827023)) (node (lf 141304358985975) (lf 8781695095570539806740) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 6198790635083801870468) (lf 3227955) (lf 1153051258388316202) (lf 6198790635083801870468)) (node (lf 102266796662930) (lf 12886081600) (lf 102266796662930) (lf 102266796662930)) (node (lf 130306155323589) (lf 9371810780636921724982) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108474212521) (lf 8560136001704948105224) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3408249) (lf 7231979464182001549372) (lf 1237015)) (node (lf 66524279021593) (lf 9371765728147973521432) (lf 66524279021593) (lf 66524279021593)) (node (lf 8265082710607389065360) (lf 8855446067257749012544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1080995317913796814) (lf 1044936275599491084) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 8191210140077751713934) (lf 123158389325870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356146207) (lf 9371810767442782191646) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368537) (lf 950373879711924232) (lf 14564368537) (lf 14564368537)) (node (lf 17114783987) (lf 9002866869972572291086) (lf 17114783987) (lf 17114783987))) (node (node (lf 90068884478223274941366282) (lf 774706006990356510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 9371846803936382615596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 1099008065611399276) (lf 843843) (lf 843843)) (node (lf 141304358904001) (lf 7010591501604692099110) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 155655) (lf 1157564758855909568) (lf 1153022670817132582) (lf 155655)) (node (lf 102266125508746) (lf 918821195066474526) (lf 102266125508746) (lf 102266125508746)) (node (lf 15503794375) (lf 116559775957036) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 666607512983797768) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399556) (lf 3359031) (lf 7231952437086679138354) (lf 7379454317793767399556)) (node (lf 4094107699) (lf 1008916277358231624) (lf 4094107699) (lf 4094107699)) (node (lf 1062963875027697860) (lf 8265060179407863906358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052579048063176) (lf 7674701293364533772296) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10671562903) (lf 3187075) (lf 9002866895261339729980) (lf 10671562903)) (node (lf 101717107875993) (lf 8264979098121896673304) (lf 101717107875993) (lf 101717107875993)) (node (lf 696403) (lf 9372026958916594040896) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 882808885621522444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100797081) (lf 878307492667850806) (lf 15100797081) (lf 15100797081)) (node (lf 69823216705591) (lf 9150503881753393463326) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 116009885581324) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968363702) (lf 1153049057485979662) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 15906218155) (lf 1080956279210246184) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485861384) (lf 1144016568389681198) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006484530044932) (lf 3195205) (lf 8781532982476628590642) (lf 1207006484530044932)) (node (lf 34638307680295) (lf 14228258900) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405666967751) (lf 8855301948771138011194) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1153055654153191432) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893333) (lf 107214598701110) (lf 1153051259596275772) (lf 10268893333)) (node (lf 33539064487979) (lf 8855355973274968883224) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 9150593976835685220424) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 140753058463756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15369314437) (lf 918844288233209928) (lf 15369314437) (lf 15369314437)) (node (lf 1144019871287689398) (lf 864783491727212584) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056413) (lf 1004410478975811604) (lf 2056413) (lf 2056413)) (node (lf 136905641238745) (lf 9002776801278559600660) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 7010591503803715354666) (lf 10134560903)) (node (lf 61026049810447) (lf 123154966773806) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 1117004865827602478) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 6936741458422261956616) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 3318163) (lf 8707709980683172020280) (lf 927820697673220230)) (node (lf 105015642841239) (lf 7526983234382605828120) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843434569) (lf 9150593969139103825978) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 846767993437601804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302683) (lf 918841536568459288) (lf 9003083069142965534782) (lf 1302683)) (node (lf 102816351084699) (lf 8264898036627138740254) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 9372062994310682837068) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8781415869095107444750) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005875298439) (lf 14227767363) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559293) (lf 7822284270745919422504) (lf 17248559293) (lf 17248559293)) (node (lf 15101305045) (lf 140752455024682) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 8707718968091217477652) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152083657170950) (lf 3162411) (lf 9002866885365735079978) (lf 9740205152083657170950)) (node (lf 1369155863667130408) (lf 927843787484020794) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 59929625468997) (lf 8855274924974350483510) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205487591464) (lf 7010591485112017682440) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 8781587028970692018232) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 900803493190025240) (lf 31339772715033) (lf 31339772715033)) (node (lf 132505178595473) (lf 9150503900445091135552) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438094895) (lf 828760191729549324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120958896783508) (lf 13087522846) (lf 1153055658985029712) (lf 120958896783508)) (node (lf 12685107373) (lf 9371765731446508404766) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 9150666047623862812768) (lf 8120901717) (lf 8120901717)) (node (lf 136355885383892) (lf 7674692289463813898254) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 11342766217) (lf 83572547764248) (lf 11342766217) (lf 11342766217)) (node (lf 125907840344261) (lf 918828887084220460) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 140752455172156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578824383) (lf 1153055654958497812) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138821) (lf 1157561459784024256) (lf 8560136018197622521894) (lf 1138821)) (node (lf 128655344099466) (lf 1116979578671136798) (lf 128655344099466) (lf 128655344099466)) (node (lf 15503777927) (lf 139649520484396) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 828737101985054728) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3359035) (lf 9002839868166017318962) (lf 2885804043)) (node (lf 7852236851) (lf 1144024266179592264) (lf 7852236851) (lf 7852236851)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 1153029265873731592) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282159251) (lf 3383707) (lf 8707746011679214305340) (lf 12282159251)) (node (lf 136902151184553) (lf 7600923333064909127704) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 7584211049) (lf 1071960072789655564) (lf 7584211049) (lf 7584211049))) (node (node (lf 1843353) (lf 900827140340645946) (lf 1843353) (lf 1843353)) (node (lf 34638307647519) (lf 113260301500446) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007709) (lf 116011093688332) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164280) (lf 1153055654555844622) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 1153051258119880742) (lf 4630683653)) (node (lf 3154468903) (lf 94567664042028) (lf 3154468903) (lf 3154468903)) (node (lf 128107132035271) (lf 954868679756480558) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 8707529810309797806088) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789794823) (lf 3424585) (lf 1153035865762168882) (lf 43432789794823)) (node (lf 93696104703966975552176150) (lf 1144037460319125600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131405532717199) (lf 8265042167208377647162) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 140747017928716) (lf 1941613) (lf 1941613))) (node (node (lf 10268876937) (lf 123158389719136) (lf 7674728344649111994430) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 8265069170114444247064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 9372026963314640552008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107210014928) (lf 140753863868428) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125355869667460) (lf 1080973874818842696) (lf 125355869667460) (lf 125355869667460)) (node (lf 1144019321196298398) (lf 1080956277062221864) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826971) (lf 950352991003951142) (lf 1826971) (lf 1826971)) (node (lf 141303956185273) (lf 1153019371074240532) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 7010609518202224869418) (lf 11208351879)) (node (lf 4362461229) (lf 139647641436206) (lf 4362461229) (lf 4362461229)) (node (lf 5302231115) (lf 14227767342) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 8560054936911655288840) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956873) (lf 3473761) (lf 7674701319752812838968) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 86871619387416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62128917192781) (lf 9372026955618059157562) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 1062940778772611084) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671579283) (lf 13087473688) (lf 8707908145663846449220) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 819741997224280094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023635) (lf 8855446074954330406990) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 8560090969007209201678) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1035927981128999046) (lf 15033172003) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 950367285460631602) (lf 1810645) (lf 1810645)) (node (lf 1144052310303654074) (lf 8707745989688981749780) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 110511187370119) (lf 3326251) (lf 8707746001783609655338) (lf 110511187370119)) (node (lf 7717969971) (lf 900825488254632000) (lf 7717969971) (lf 7717969971)) (node (lf 100344827885064449117683724) (lf 7527136373262611120182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915977) (lf 8707691939896383438856) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1677893637) (lf 3244397) (lf 8781695115361749106744) (lf 1677893637)) (node (lf 8120705081) (lf 7379517368183718068248) (lf 8120705081) (lf 8120705081)) (node (lf 132506252353741) (lf 8265069192104676802624) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1062947375842476044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960982613777399822) (lf 1144021519011135528) (lf 9003083092232709718120) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 102265185058846) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288921) (lf 139653010145376) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 9002857862773317533710) (lf 8523800691) (lf 8523800691))) (node (node (lf 15637881001) (lf 927825095786348568) (lf 15637881001) (lf 15637881001)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 140752455188542) (lf 15101272273) (lf 15101272273)) (node (lf 9445881521099197104318) (lf 8560054953404329705510) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7231979452087373643814) (lf 1204359)) (node (lf 7315234859) (lf 819747500822282280) (lf 7315234859) (lf 7315234859)) (node (lf 57729259986953) (lf 1008906378532012078) (lf 57729259986953) (lf 57729259986953)) (node (lf 1089999768121016514) (lf 1062924286097981448) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11476885643) (lf 3350935) (lf 1153024870645727282) (lf 11476885643)) (node (lf 7852204053) (lf 1117004867438575692) (lf 7852204053) (lf 7852204053)) (node (lf 61028197523471) (lf 123157516910646) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 8707800054874742849596) (lf 6715326495144419672198)) (node (lf 1116998273120780456) (lf 105563317338136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 64327135043605) (lf 9371864833728054919240) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 1062953972912341004) (lf 7584194641) (lf 7584194641))) (node (node (lf 12953264273) (lf 900827140743299136) (lf 12953264273) (lf 12953264273)) (node (lf 106115691405495) (lf 9150593953745941037086) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 17181597708) (lf 679963) (lf 679963)) (node (lf 141303956300021) (lf 1153012774004375572) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1220741) (lf 3244301) (lf 6789203553321033809962) (lf 1220741)) (node (lf 4228243495) (lf 1116987275252531244) (lf 4228243495) (lf 4228243495)) (node (lf 119310502109321) (lf 1144019866924613678) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 6789149491433807593480) (lf 2007269) (lf 2007269))) (node (node (lf 9961593105863866925062) (lf 3457359) (lf 8781713126461723738162) (lf 9961593105863866925062)) (node (lf 101717107957911) (lf 16644178040) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092566125297806) (lf 8265060181606887161914) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 846758097832804364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12416393353) (lf 1179715) (lf 8560226103384309628990) (lf 12416393353)) (node (lf 103916399648939) (lf 9150593950447406153752) (lf 103916399648939) (lf 103916399648939)) (node (lf 729111) (lf 8855365009061525962828) (lf 729111) (lf 729111)) (node (lf 1153054011731804368) (lf 6789149494732342476814) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575929) (lf 9150404808059149271080) (lf 4362575929) (lf 4362575929)) (node (lf 2056395) (lf 950360687853895722) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812229816) (lf 8707691946493453205524) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 8707709972986590625834) (lf 7305658333200028598407)) (node (lf 7583834159) (lf 1008906381753581622) (lf 7583834159) (lf 7583834159)) (node (lf 13758980235) (lf 1144037459110920238) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7231925392399170682888) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237384) (lf 3162467) (lf 1153025970560024632) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 7527028270378879615000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573325) (lf 7600959383852160712768) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994217999302828) (lf 846770192460890124) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12550627467) (lf 878301993499017246) (lf 1153052359644790852) (lf 12550627467)) (node (lf 1548349) (lf 1116979577059917854) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 131955220676686) (lf 1826967) (lf 1826967)) (node (lf 7852564565) (lf 1153019370671587342) (lf 7852564565) (lf 7852564565))) (node (node (lf 2751782921) (lf 16107044899) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 9150503887250951602216) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 950373882933149752) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 9002947938064399990804) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110511187435657) (lf 3309873) (lf 8707908131370195288106) (lf 110511187435657)) (node (lf 133603213631667) (lf 1008911879311720512) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323595) (lf 8855301946572114755638) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 7010609499510527197192) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14295441557) (lf 3482023) (lf 1153051259327840312) (lf 14295441557)) (node (lf 35737953443865) (lf 8855256894083166552088) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709085524113) (lf 9371873836529263165504) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 855785088431357964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12819095695) (lf 112163272884270) (lf 1153052362329145452) (lf 12819095695)) (node (lf 35738356211759) (lf 7822284265248361283614) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 950352988990685192) (lf 15101272277) (lf 15101272277)) (node (lf 17114800375) (lf 8560145012202737745934) (lf 17114800375) (lf 17114800375))) (node (node (lf 32438747504683) (lf 1116976280136253464) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 140752455336016) (lf 843877) (lf 843877)) (node (lf 141304358969569) (lf 8707664934791293583398) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 8781505954281794551846) (lf 1597587)) (node (lf 7315365933) (lf 918826692624613416) (lf 7315365933) (lf 7315365933)) (node (lf 57729796874249) (lf 900822184887795758) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 7010402333927667777544) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1153025970157371442) (lf 1207006482449645572)) (node (lf 11363716799950966112276) (lf 1080977169931173966) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 100949364644900102929432590) (lf 136351656640566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 1153049057083326472) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573011789929414664) (lf 107212585435160) (lf 8781695117560772362300) (lf 10330573011789929414664)) (node (lf 1116998273120665752) (lf 7822320290746845429784) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 134704738771141) (lf 113263120072776) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 140750642249740) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 140200551866551) (lf 131951999451166) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 950352989795991572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956299961) (lf 7010528441314304147476) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 8707664936990316838954) (lf 1006706695)) (node (lf 7449600047) (lf 105562780467246) (lf 7449600047) (lf 7449600047)) (node (lf 128107132035209) (lf 13422362670) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 3539285) (lf 1153055656971763762) (lf 113810124955787)) (node (lf 135802505339063) (lf 711652307095502872) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523156041) (lf 113262180548666) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873101) (lf 1062930883167813644) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 107212584632344) (lf 1153049060707205182) (lf 1269787)) (node (lf 105015911276715) (lf 9372062965723380514840) (lf 105015911276715) (lf 105015911276715)) (node (lf 974871) (lf 8855446073854818779212) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 8707610878401625505806) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120682653817520134) (lf 1144026468625399884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 102265856147496) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 1044951123436044330) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 7674701312056231444522) (lf 40134926082057)) (node (lf 7583834153) (lf 1144014370574942262) (lf 7583834153) (lf 7583834153)) (node (lf 1679437) (lf 1144050653250650158) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8781451894593591590920) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3342691) (lf 9002893914660080746552) (lf 10134659219)) (node (lf 3825655833) (lf 6715389545532692463640) (lf 3825655833) (lf 3825655833)) (node (lf 132505178595529) (lf 109964048269376) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856700463) (lf 1044928579017981964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1548437) (lf 918841536971112478) (lf 1153049061915164752) (lf 1548437)) (node (lf 4362575917) (lf 7084369466302363254814) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002143725928598) (lf 9371954912317672259668) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136355885498596) (lf 8707691943194918322190) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3825541129) (lf 16644595832) (lf 3825541129) (lf 3825541129)) (node (lf 97926681079912863791333380) (lf 9371900844932887904296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 140752455139384) (lf 2089183) (lf 2089183)) (node (lf 141304358985967) (lf 1153049057888632852) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7379382255801213173892) (lf 3277107) (lf 9003083058147849257002) (lf 7379382255801213173892)) (node (lf 133053390700723) (lf 1144019868133081152) (lf 133053390700723) (lf 133053390700723)) (node (lf 130306960662733) (lf 7527172402059630149686) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803273) (lf 8707709954294892953608) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080579607) (lf 3424633) (lf 7674701321951836094524) (lf 2080579607)) (node (lf 94300641436780481776779288) (lf 7084387477402337886232) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8855378520966094717072) (lf 9150593972437638709312) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144046262788374734) (lf 1062950674377408524) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1302681) (lf 131954482479150) (lf 1302681) (lf 1302681)) (node (lf 69823350956079) (lf 7527172388865490616350) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 1004417075240370184) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 1153025967741452302) (lf 16577880247) (lf 16577880247))) (node (node (lf 90068884532266470469812234) (lf 86871082647582) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 9150503889449974857772) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 140753327775852) (lf 942187) (lf 942187)) (node (lf 141303956250849) (lf 7674674288259443916838) (lf 141303956250849) (lf 141303956250849)))))))
set_option maxRecDepth 524288 in
private def p39493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c4528871054249948f48e2d2326499e1b38e7aa3273a4c0d2821103a60a541db8e9704c61c1438a91831d223a6432181e90f4238f48c991d7037206ec20985150a4e000400485f707c23a32931d2631c99499692d8e4d042247a471680e123fe09f474b82a1247a39ac14a8e7b0456384c749808d0d2e07fc43388691026205c438885d02ca498e8e68231058a3a1a0b2ce6b01c20a0c3a4861504fa00dc0e9816524c307a41628e911d0e1c541da826282cb0a846be8d7f1c7a06e401e80430042388404a809102ca16f291ed23d1c99496e8f48e2d01c2089473d925b23fe09f474b82951cd60c041598e87076632a292dc2271d26089473d81a50422038401b81d3067e0d241a3820104063a1c1d9925b0c2a1d0c0108e97007a0a5473581e503de38f474882370c7e1c540de925f84c6497642d890710e1496e73d8e87076645f492a8e97052a39ac0f283011c7a08dc61a5255a2fa3a1c07080371afa35fc92a925907aa16f42928764a4b3185c01081c70c2e00843c29257822a0b5292ad17d01c200dc6be8d7f03ca0c0415b82b9060e38f407d82370a4625cc2af8617081e00828f4c1d323d239348f98211044a089c0d28e7b1d260a4c14c8e6b1d2e07940f787431c7a3a4431f861b0e2a495419f8e87046e0ecc13188751036239433187890ebd49563a1827f06121d7a8f9d1f30c0a181c31b8e97053239ec19b92538506006c10651f38366003c00891f324a30a0c308820ca3e747cc73580e9066e0d1c73d82991d2e491418491d70b9e059a925ce13001e08741108e7b1d260cdc91251e9a3d248ee10a8e12a3d347a4150923b248a3a5c14b8e6b03de3a440fa81e5239a38f40e9924b0c663a4c34b871503f6493e433924d902621c4132524b8c7e06cc008802300760a047098e8d0c2247ac22f84690daa3a4a922c6370e8606cc0088280a47707d410881a5248a39ac0f281ef239a3a4491d8e930d2e186c38a81fb2493219c40988eb2331491e3a1875ea47708ac73d82991d2e1d0c3af87a51d3147a60fa81d323d2491491d8e6aa48b069410881d305260a5c73d8e9704561d0c7098e93011a1a5c0ff886710262384475924303d23a4430d87150d6e117c234875f1d1a1e2491584130ccd490e16c81f31d3249063d0875ea3d348fc7358293052e39ec8f48e96a47f07d491ec1d3247707940f78e3d239a3a4431f81bb10ba205c43492399c26488e046821503f147a60e986370e8606cc0088013004600ec8ff8e131d1a0ccc04682151d0e08c40fc886710d2204c40b887110ba48dc71e81e503d239ac74883b504c647a4382871508be488a91bc1bb0c7619048f486171d2a11a434d8e92a46b2174919c90910d147f68fd8e8d035a47f40d552318d42082a43fc00f0365207e40f887ea45f05341a7522da43e20ca915c3d1007618e41fc52298fca2032913c3d1007618e41fd52258d420832911c6d31d25488631681aca43f241c433521d8c6606ca90dc77b05a6152c3dc448d802a082a243c48d0b4a121a90cc3d107fa00842e8921788ae122290ad1b902cd484e35d9211814a483e478920d918e20e2905c5792413173c296520783fe48069008866a40b20dc901c8f91151480640991e8a3ff1d0c14151fd806e38b47098023001e0f3c30286190c6618dc7498e9708d2145c1f188a9103620dc1058e4d011a086c05251fb807618e40d751f9851239ac0d681e517cd47de3558099041947d619b8e7aa3e70a4c14482971cf6396474b833723e318dc3a18283002206ca8f7c0e1050547b604981b30c0a082a8f5c08d23d2204c42d8867037607e4150826d064209f472c51e9906602928f3c81b11b618025f3ce3d17ce47968e682390476388474a91e381264786353820aa3bf1adc8eec867120e23aa8edc27d04fe004430381b28daf035c51846d38da6181436b51d9833e010c12181bc8197243c42740c98192005406551d78e861d8a8e9d1d723a6133425f8a9ea3af474c54484c3150547560a4814d0505474e5488a95098e2a02724c0410c7e06f271ad1d31c6a08dc72451d3845e08c471d51d18296473e04c85bc8be3176c2f885ef0fd616dc25948b191ee22c28e6ce3d045e3932348c019001a18d41fd468f8d22180c34751b18bba46c221ac4350856157a8e5c6a70df9472619f82830c2208228e3c6a90415471638c871721d9470e35186f88f0f157c2de87450c2e1f1c3c351c186a6112e3e687cb0c2d11162258547088946fe1e885270c6a0ff28dec63903651a8e35286a30b7946ee2c2813ca37305240a58020a36f232c334c90b1179199e33485f70ccd46d62ef855f0fba16f229cc53f0a721f528d9c5dd080a114c26a84b4a363101425c51af8f921fba8d6c5db09d217242fa51ab88a6120a8d4c7c9234f1d2414147018d4e083a37fc7010c161bfa8d2c84f121e210a8d1c783075546863ea919f90ae234c48b519d840e082c0a686a923371aac2de434d8676025c106434b869a16ec1a551998d2e1ad28cbc00f04154656086814f02f9464e3148686a3230bbc1ac83b8a31f09b4156518d80f6111a14fc26d06b20a7a8c5c57505d21e428c4c3792309461e2e985630b8217a257ccaf905da0b7c63c4af9962a0b6c57c5185820605b28c1ce950e163a4a2f2c56f0bc94606302917f806e06ca8bec0e10501) (ReplayFast.packedGroup 6 0x79473581a11cb2067c72691f31c5a00dc07081b30c0e18dc1418e97066e0a5473d4693833e3934349826f104718cc11381ac8d27068472c819f1c9a084492581aa84df0024349826f1d2d001e0038823042249940d64823800e206c74688230c6606b40d8822b044e00440098023006e39ec7098e4d1c5a023414c8293051a3a5c7358e590e860a041509263056a48e471e886710d2204c40b885d246e1d7c0ec87a91d21208e003881b1d1a3a4c0048e9705fe1a4c1378e4d104606c40118e13011a11a49034823800e002474b869304de393417f8e930c42206c746862d1d221c54709808d08d2477c0ff481b807618e40d846bb8c4211a435d469380123a5c74991fb035a06ac7468603001a00dc70984871c5a11a4148829717ce396473582b503a10bfe0048e971d261a4c34b8e4d04de465c0d5426f9d26089473d8e13052a0a3c14c8e6b1cb238b401b81b10c0e18b431c917d1d223a3424382b5056611a471e82ff1d0d00267498637035a06c40088013004600ec01b8e131d1a121c716846904de002434986950d2e3a5472682251cf60a4c1468e6b1cb21d0c8ff82810c2e0cfc15a86431d0e38f474882ff83b208dc5d4426f9d261c1438a91831d223a640d3c6430f421a22004ce930c4611a41e786370d6e23bc478881b104622a441c83e30a2a03c4052808d1c9a089473d8293051a39ac72c874323ae0a043d487a506161ce4593400783a60bfc72c91e5001239ac14382890516496c9338e7b1c5a3a5c7268211034a068c11592391c263a4c433886910d61a5c4098817103621c4475885d10fa0d8400382630d6e0b6c2fb861b03763a440f48e3c800f074c38a8e911d3207a49208e3d0e760a8c1398007037100268f282ff1cb221840d38009044a089c73d828d051e38b474b81ef1d223a4c38a81e51c7a18fc0e9826f03760a9e926885a84df079471e82a1054e464c743400990c207bc74881e51c7a18fc8f282ff1cb2074c726923d247209bc434881710ba06f4004887b1d26186c91d487b83ca38f40f78e910c7e074c8f281a71c9a48e4434881710ba06f40048005000221ac40d88db10ce204c41982ff1cb248f413781a3034a21841158e7b1c260a341478e2d1d2e21ec74691bf08be029243dc8330c3e180434986991d2a21ec052845f0d9921ee38e8e98834f21840f78e9103ca38f431f91e505fe39640e99271001e0044011803b034e00dc7098e8d1c5a0f3c30f828d052239ec74b887b1c9a48fc91191eb04de21ac22f846910363a4c46d86010d261b5243dc0db1d1a187c1e7863f23f21a8410686d50d9e0cd422f87051d0e0a9c0dd885b10ba204c40b88a511c221ec1f1866304e614543c4873b0ec547e67468e131d26121c23491f8a4e321840f78e9103ca38f431f91e505fe39640d986190c6618e431b8e931d1a3a5c1e7873d24761b5c72651ed90ea06ec42fc81b10bd1b5e0d986391d1a18cc7498e13090e11a48f686d6a47707ec34b886f11bf180441288de90c3218491d8e4c90c308440f78e9103ca38f431f91e505fe39640e9926d24e23a5443081b30c0a186431986390c6e08347498e8d1d2e087c34a83cf0e7a39ec300833511b23a1c40b82a710ba06ea430d27124da08440f78e9103ca38f431f91e505fe39640e981a7006e384c7168221043a0a4406d8e931cf63a5c350820d0d9e0cd439b8e870f4a0a9c3af81bb0e76218440f8272a4e349b4937c21123c149b6108800f03664996709863304423a4a8f2c2ff1cb2499410892671cd607948f28e3ca4cf0a241458e2d23ea3a5a932c2ff1cb20afc72691cd03ca07a47358e91050e0a241458e7b1c5a3a5c01b8637036608ac7098e93011a186c38a869703fe219c40988eb0d6e0d8622f8469237e3a3215fc3611d0e496c73581e51c7a08ec11c8e951c421a9c049820f066a39ec146828f1c5a3a5c15f9193877e3a643d29192a4b70a1c144828b1cf638b474b822523eb00dc8f4c63703650afe31b83611d0e35f46bf83351cf60a1c1468e6b1c5a07940f78309057a0afc71e823b04723a5471087672393148c293855f088a22561e98051096219342084361847e08dc11e8e951c7a388435381e5012639ac1058287044a39ea17fd1e91c5a00dc07082ff230206cc303862d0c6645f41418e911d261c5492d889506c2498c10591c901263a1c11e8e20912b085c10f91f51c990d860e9826310e221cc409881710ce22540fd8e4d066e0d8473d41fb8d2e07ea92dd1e91c5a00dc17f81b30c0e45f415086371d2e0384141925b1cf60cdc1998e4d1d0e48fc1da8e6aa4b70a541d98e6b05663a1a17fd1e91c5a038401b81d30422496c726926505fe39ac0f281ef247a38f48e68e91054248e431f917d10ce21a4435860d0c22185439d87430f96204c40b881b1d2e21c4470885d11b618740de8009007a180401086990d2e055c74a8e9304560d4444682630cc60ec43c4919382620c62446c7050a4b1bec3f28e9885ff49948f48e2d05fe45f43a18e97052a499a17fd26524b639340d2821123d238b4070803703a635f46bf82a104ee498c91c8867102620cc438888d232608ac73d8e13052a0edc0468e9704c61c143af878905fe046407d85270a4a0534746802d014a117c935c6cd24d31a7434f85bca327496c7269263247221a440b885d10ce)) (q (ReplayFast.packedGroup 6 0x49e633a92789d0f190c3138e86a56314dc2f452af8dd61bbc30b52ad8dba1f5a955c2df05594a962eb92a4a553243c464527d8bae49f2953c84f02d94a962f488c9121e49f6427890d24f922f62b4850711794a8e8c383b925432344469889ea53f160c33f87baa53b232494dc90f12194a662eb877306f61f5294bc8c9230d4a560918293023d4a4e2eb877307261f52948c56f0bd14a3e3ea928d921a243c44c83b8a517101422452818ad2141c2e09280a51346dc28e52878bb20dcc0a2816ca50303c4940528584da0cba941c5070ac64a0628e927fa36e461a45ec51d0242211645e890b108949f60b6853f0fa949ee3e487770bbe1fe41cc87eca4f31ddc2ef866b0c2e1f1c37587eaa4ef14343ad86a30c2d215e4698856a4eb23444698902a4e70ee4938c84f121e2262936c10b0f060b42933c57b0f6d49962008422a4c715e42e7852aa4c317341f2852aa4b70bec2ba812290b7018c329c85b120e20a2328c6530ca2157a92ac6a70df549363e4924b8f061fb271ec6531c7938b671682c323cb157c32991e49c5b072c18b87791c59039630880e5050549261a691cf0415490e481884b91a6212a72cc6351cb148fe3138688a47b18ac21a868ca477117c35b52398c5e1b5291bc64f0df5025e04b85bca423160c2af448d8c9e1a9c24681d0a40f1a8410452018c221b3a8fec699048e023c0fe51f9809a157a2f8c5470a9217c28f9c6430df547b6047824303f947ae0bb83a4a3cb01540e651df8126082a8edc13101f50f8e1e7846907c520e643688c7107202728ebc743050122ae46388aaa39b181c14051c9880e11228dfc08d0139464e3228616a30710240105181879e145c1f04e97802e0a02142c60b0c22074400b82849d2b005400d81d10c1a0a12749c08b01393a4638286cc9d1b15e42af4e878e361a2a72cc5270ecd38f602a81ce9c5b194c2af47bd807246fa3dac7b50a921ef2472c8f911c9388634d86ce9c27055c0aa80209aff104c22f922a906b242441a4d7d921e23ea5f3c6110df52046408800a964f013c105860b03a11a4e32187210d2523ce42d890710e2098240ac815001523be31986ce91b71c3c33148a98d5216f2446d25d04cd21ee1e786250a2e0f8a434c48108f216f2426c123104f209c42648678b6e122240bc62d0361204e31981b087fb0f441fe46d780aa157a349c7e50df50eee321868a84df09bc47640098d2e067c046846900110bfe02781cc84e320d4137c90910e5059631b81ac8013477c0fe40078d26001c190816504e2084413781b100220bfc74b800923fe089c1158e591c9a0c9c73d42ff82ca09bc0d880371c5a384c011801104e2084440d8e8d0d26001c19082910532396473d827d044a08ac9318e4d1d260bfc0468469240207f2137ce1304e208440b2863304de39343168e911d261c5417f861910363a34016808d057f11a490886b684e347f40b2c693000e0c840b282711cd6499c72c91f11d2e0a5c40b427182ca1a4c003832104e218dc0d98011006e47fc7168e59051a39ec15f8e4d065a3a1c1dd836a857f1a4c00383210c6e06cc00891ff1cb200dc7168e130076003c10686a11d2608848fc427182ca1a4c0038e9704e2396415f8e7b10260a6472686d71c5909c60f78e910c3a079471e863f02ca074c349800704e209b41488e2d006e06cc31986391d263a341e786d71c9a473434b81bb0c02217448488d88daf460401b8693000e0c84106926d0dad0afe0b28693000e0c8415f91da902f38b41b0c03701c206cc3038282857f0594349800706420c041b541658d26001c10882bf1c9a0d8472c81651cd607940f791cd1d22204c73d822b1c263a4c04686970c361c5492481fc90270c841928e87056609fc13e874301c23a5c14c8e2c82cb0d8472c8693000e0c840b28e93045639ec14982951c5a3a5c292c0e123fd059616c83611cb20afc72682110d26001c190869710f639ec709808d0a4a3a5c14b8e2d01c209f493181fd10ce21a4409881710e221740b24525857e393410883611cb2384c0468697034a074c349800706421d0c13f926303fa219c409887124c2490a1b0c2bf1c9a0844349800704da0c9c73d822b1c263a4c0468697115239ac1458e97051238b43498211057e001c1368e4d064e39ec709808d04563a4c34b88a91cd60cb474381a3034a35f46bf8361111a07a4748861b0e2a1adc475881310ce07f411982351c423a54027864f03a20b2416591c90eca35f46bf86110a4a1ce43f287670e061e8c258855e8a4b1844292488d9c9a1a5c0e98e3d239a07f443388691026205c475885d248606ec30686110bee190435b888d1d2922a672681d303ca07bc71e91cd1d2218fc0dd923503f90afe0d1821103a61a4c0038227044a3a4c73d8e1310f63964146925b057e0a3c1368e2d1cd63a5c0f281ef06c238f4748863f0376186c38a88650d7a209641288f290f71a4c003835903a60c8445480e11c5a0a641498e971cd61d0c0f281ef04fe38f474882a1056621ea454c693000e0d640e9832123fe09f474b82a1052a39ac0f281ef056638f4748887b9d0e18fc38a823723da098a430c90710b51a4e0ce819f034238f47268e590d2607947358861034a089473d8293052a0edc7168e9701c247fc3a1820104060cfc1a4834724a921860ce8e3d0d26) (q (ReplayFast.packedGroup 6 0x46dc28e5363821a039a9b0c64f03a1167e35186fc86570cac2cf48c39042230a9afc7830fd94d6e31583f8a4af070492b5359a6b61e329aac8c726aa4d641eb874d0a614d0e07f9342a37b00ec8de535da4ea17b29adc53b08414d6632c8794a6af032c46485eca6ab22bc4638659084214ec3c95353889e126299ec7550a394cde01c83f8908b211428d531d88ee16f2969c68508894ac631583f4a54f1dec3dc40ed804e03b4031881510554a0e2028440a4f30b9c99b5277822a012e025855ea4470fbc95d52198b8e17d28f6c10f0041392622a86ce946b00e490c490f8eb249da485c5d5267924262e992d2920f174c9584901828a4c7247fc56f254d23e63fa927891eb170494140098436002214fc2db053d23b626f8a34824b096409248e9833a47b21f1c62307c523760ee8e4891b3067c91141fb833e07ea0b7c5d902dd06e60ce81b88bdb174c2f64273834209ca0dec19d037906ee0ce81ba83fb067c0fe41f9833e07e20ffc19f03fd0f7e1e783de87c30f3c1f0449b8baa126a28ec5070a39146628385188bd7174c2f547d58bae1f520b5c5d902d505c62ec81708faf175c3eb47d38bae1f4a3edc5d70fb512862ea84a0893f175424f44998baa126224ec5d50939206647c8818905b23e4416481d9212207240ac9091029229e48488a691af2424476454192021502463c90111fd22ce48588b29107242c441459f921e167a447c90f111d225e44b88f4918b225c47448b9912e22e2456c897115921064638840905f231c4174601920e1802408c907102120f6483883c8c03235c30048c391ba180240ec8d90c01167e462859e8a83230c2a0400b903a002a40cc81900154d463b593038f860514981534f8c7e06fe0ce81bea48318a4920534d820605b62ec816ca69715bc2f3c5d30bcd14a62bc85cd0a511f662eb87d8a3171db48c551898bb2462298fc587263d498e286926290f700bc43d51fd833e47f29a4c64f239546be2ef91ae87eb0f441fa43fb87a20fea3a5c5110e95039e28980e68beb176c2fa45318a1a14c2295c50d0a5514be286852e88bb0f5422e43f787a20fda1fcc3d107f112d62ee84b488230f4c20844b78bba12da259c5dd096512e62ee84b88977177425d47f38bbe1fca3f5c5df0fd51fbe2ef87ee8fdb177c3f647f18bbe1fc2980c39d26014b1e3be92c6a35b15fc8d651958bc246529a3c5830cfe1ee20bec5e102f94d160a68166a68703c40905341880e157a99fc3d908454cf60b5859b09354cee20284e108914ce600b80faa66f04042f2c56f0ba6048c96d85e4a66b114c244484d909a235298cc0d501094c5e0789318a5c722444285291873a044c16848d38bb64b8a468c62d0d15211e0db901485fb174c94888d1119a234c4808903108e15d417e805f0cbe4c5a2f4c5d30bd14cce2e484d709054cc62ec80ff02d94cbe2629314915f2404457532da5b60472995c57302454ca64238901113a0ee298bd31702454bf62eb87c325f94c9e3c988fb121b243c2eb890d0fa921f647c887ca64b38f42af53238f86175c1c387730fa94a9695293218a6e14d48d0531f8ef60c2c3dd531d8ada1f0c1c692a4a6371db43c9524b8bc20e8c925451b8a0e146a98cc75511794c5e29f8792a62b1004212530b8eee1eda427c3810ed60be42ec80ff0aea4c2c42748218016231c41052df8bb24b7a989c0ff024146162ec8393230949362ef924ca59f17641c79184946b101496748b5921e22d237cc6430df1049612f8a34823b049429b811ca6231ecc9639278a61f048496c889c8a53143429452618a1a4982986c54b0aba1eda976c78325da4b12985c90f11f6210c3c981e302454c2626f91b0a4e71764939530786e603fc982c3b924e24a1a976c7c9073e054c9769300a6070e348d0c5d723410b3e2ba82cea5f34be43c8528f8bae4a3a980c5e10226054c0be52ff88a616f2979c2371e714bbe9798790a48715b4977484f909e24340b6859d0fa90b3e09092430f210b36166855d059d46868d0816ca49b0e7c92652fd8ed60dd494752fb8956032297cc66911f9482e286920a9123242c44852f78a0e0f6428c4d7d9afa0ab2443c90f110d4a2628385c1230e1d549444d7d9afa221a460c90f1182150297ac77d0f02185a979c299024148262869208a5e3167494948a38bb613d42bf85f49143228c45052efa30e234446989030eaa1e4247bc915116f23dc45b518f8eda0b848c752eda3c60d42975c6590f254ab62eb839525594ba628885bca5cf144c28680faa5cb1dec3db52e38b9213bc2fa52e18a7a047a958c899113e243c469884f11a24ac40b652dfa52203fc46a816d10b3228c42c48899202222296ec12125b7233496cc901108d4b5e3bc87750c2d4b562e592c2a4fb243c93e5273a4e605b2969c899113e243c469884f11a205b42c885e8a5a30a3c487888705594a361bd928d25314b3e37984b2a59b04041c292cca54f174c0a285e71192243c07f8389254d4aa6954884ea59b15bc2e98145256a05b2965c4ab0df94b263e387c50c2d4b1e28887c50e954b162ef87c907421fca296c50d0b9a14b2961c50d0a5914a61f28528a583174426d845309094afe31386cea57b03a409052bb8a1a14a295cc8d311a14ade070827ca56b4694090408781fe4a1a042c085001a021a959c7c906d5) (ReplayFast.packedGroup 6 0x51162b19444a9bb135c2fa54db8ace0c6aa6cc22120c5535e10a8ee6a4eb49d43c954d58d4e0822a69c63322fd534631981aca7a7193c9e954cf8ada17a2a66c49d299716342f354c981d2509aa63c7ef0fe21e0496454c58d06513aa61c5c30bcd03062e184cf0bcd02fe06080bf0041530639c84ab0e6152fe01b8530a97b00dc01d852aa977183c30986fca973181437e54b783a21e0432787f2a96b173c95d545b8de6139c39b545587ca520aa1ad45b26bb50d42f452eb8ada13449ae92eaa4c315e429492610e9a03a4a2a54b3833a06841575471a8e2232aa58c575024151563b69454a95f18bc3af54ad84fe1d243a387eca9571d7c31a852aa95313e43418448a94f19440e854a588b60082a13c57924c14d8e10586a70d421cd2970c35125c20d2a9a6d2f50fe1490e2b785e895fb181c13f4aa58a96156c22348fda84e4d3245fc40d017612d22b3caa526c60c340ca856728de2bf43aa85c101e2147433488fd117e209c9ca4afd95fa2a94186830103062bec584918f159d2bf61e483bf28de0c34552936306020b64921876927362bf2a51c6110ec5520e03c9482a8df06445535469a5524d2a977c5e9119a231c96c92ee954b0c3ca34819115494b8e971832ea8d30c3c1869469032227da9bbc5c126ed51a618793630b82158c18082d901e2327c0809468a6c70654187946f1ad5053e0a79362a8df0654186946f294306444f9546f832a51bc0c18b98a8df0654180830d1aba0b6464b80f101fe1d542b38121104e24143b6946ea93f2bec1368b08a93b1994031949b905e239aa4cc4ab0a01525e2609495889e1272a49c6f31661521e3a682cea31f463ca4393bca5a34b44421410d82220432a48c8c70f25523e25f911aa91b0164221518f8206463aa45c149291311742de548790ae222a95ac103256a4d32a42c7c70fe5520e34184f90889520606f8116a673003499c547f801e006c07d45678ada159aa3ec0ff256a4cc2a3dc58f0bd151e63ec929d0bcd159e2b38575166510ee2e2851c885f10ec217855ea8ef191c322855ea8eb170428e54738c6e1d8aa38c8b308e151be3c8918b0ace2cca486c90d0bcd51b62f085df075d51ae0808120a8d3048496d85e8a5f31d542e292f8a8cf0f6428d54658f2249d693a85e695fb1dac3b68afca8c71dac3b68c98a8c315d446392d90f2614fc090545f8e8645f2a2ec34f238e0d2a0fcc08f046607e2a2dc5910b1e4682a2cc2030c2d515e96c8120a8ab0404167545390960482a28c755166948ce9198872a89f101426f8448a89b0de4081944b92120ee2a24c14d28150fb61f680f924c5511e41286b6a85b0c143bd942c921b24344645445a55250aaa21c5830cfe1102a20c4f301ad50fe1ca86dd284a4cc2a1ec2770ec94b9618292e4a877024c0104b2781262c9a477c6a111dd4a5608f929502460a24197543981e250de16f8120a86b4bc44645433855a221c421543189b212daa17c3d50b7950b6400929ea85717042f354298de612caa13d2a9230d50968cf87d8a847190c96454218aba05f2a07c3050fda1fc4a0787bb0f8e1f14a0fc6430c52185aa0ed2c90fd5506e065934ca8331aac04c820aa82f222c4448857230b244c8c252a5828a0e343e192a4a82b1dac3c8467d8ce619f430b54138c5e504634d8616a81f1fe4985540d832228e2a04c00f2811502e3e4834ea813174490a5407a40a0f7aa02c6850f75500e1cd92c90fd94ede0a293b6a8031a043da53ff8dee1bd430b53fd8c620fe29fdc4110abd4dae081936aa7f318343af53f78c6a0fd29fac45709154fce48193f1a57217a29f7c7410ebd4fb63e487f2a7d70b843c853e98ab211229f3c40509654d6646388af26b14f9637987eaa7c713cc24453e18eea1d2a9efc5b909114f7631a83faa7b710049a953d98b0e1a0418987baa6e717042b184cb07b24dca9ebc0bb00414f5601c83faa6ef4ddc28e53d3809e07428d5c4d923554f461cf87f2a79f1fd43bb87baa79b1ddc3f553cb84ee1d2a9e4c5470ab604f29e3c67b0c2d4f162c3831302794f0e31c83fc919f22dc46753c189824d4a9dfc0a901ad4ef61c281452699463e1c2918ea77722dc48a87d8a773190c37e52f9a5f214729dbc38d26614b863a4917c884f109c212851725c14ed6089878307460b429d9c3d701d214aa9d8c53d02454ebe2db848aa75b070c3c28654a7571dec3dd53a9806a01fa9d3c5790eb60fac95d53a58f060e8c3f953a38a761e429d0c6850cf60fe29b5c14526d54e7e022807ea73b0e849cdc7c90fd94dd60a687c926e94e663f687eb06da1b640b8849d272f22dc42a48bd81e222f29cac2f502424e4e29f8790a723115430b47d3916a4a6c24c85990fa54e3e2ce87d4a5e3032c94d9185a5e2461290cc57724314e3622c86ed09654e2e0a9817ca7131dac3ea44af8d4612bc22e531b85d24c6a9c3c45709094e1608082e902454e0e200849a903b198c40e88e2a70318bc367537f88aa16f28f6c11523d94df642b8170a6f716043ff85f4a36f46dc28c537980f2160c342933aa6ef19a446585e8a6cf17049b353758fd6128c2de53738a3619a446585e6821b043401053718ade17b29b7c63507f14db622984b28ecf1b7c24f47618ece181c3b0536b8f860e148d05369889e126a9b3c5e7119619a499e53658bce)))) (q (q (ReplayFast.packedGroup 6 0x33eab0dc20d0c0a06cab0cc3d30a1e157aa45c01b0a26522ab0bd4e90afa4dbcb045615a1c243dc2348f02ac27088410a906eac231814305868cac1f0414073560d8a9e144414182d2a9b30854a6c55cd8812015a3cac3732b9901a626784c31539019e033800100d11e3e3c785350f29582e4b38020ac1303dc90454a38c0a528ab03c7830efa0a0297cc57501e24be2a33c5c528cd57361b7837516cd54560ec9514895f16942575571861e5732aadc37b2ab555661ca9570995732acaac550b842a542a68ecd0d1a39343e2648d0e834f18a40d353658b824d92a8fc6a12a3d4c6e2ba931aa7c717449f153858aea4e12af8c5df2be156ae31a95aaa47f190c91f54dd8b92537269bc0531a6d04a60238128ac0b024c10356038ba24e1a476c5df11d90f8e01683e2ac031d1c308860d0dfa1d243f955ad8aee56b2affc7c306ea4e22aeac4f50df9244619788931122215c48895d4a94b12e425b840d294957f63fe83caabf71e043be92c9255e1fba746c50d1d1957e62628401093157de28685cf2beb16f4257c095095d577e1e886150c12173caef55f3889e541aaf8c50f07a6161c3bb855eabdf43fc1da90c2abdb431c1459124abd71d544e455e987a20f542e884f30909579e2bd94b4abcb0d940a68399281553a62e794e8a6670f441ea93328b8f15dc2e392baabbb0f5430983d30c1e1394aee55e387a20f4c30786090afe13dc220844300f21a22af0c3d10c2a18242be95df8ebe4aea8aec3d107aa122a8add15b0e1645729b3c56d26cd577637d84b2abb713b424255d98df612eaa71c5c329c5575e27c95c6abab0514ae9c38d2ba31f54ae7c53f02d9573634081f286870d0c2de55cb81e23ee2ae4c5df0a1e0f4cadcc7832b7126d67b2823320a126a64da84c1099626a24dac9b5098a269aa74c57d29d151c62e184c1089e51c4a1555c787a20f4c03b85850885570e27395c2ab8b3bfc10b8ed4ab870f541e99428a8870f441e99442ab8315ecadfc5cf0a5556f62bd852aab77161c28783d30ef656e6085855ea88b51140b655b782260b524cdc99907b2266aadac2fb296156ce05c845b096956c63fa93ccab5f540c366869d0fd54a0e26f9282ab5b171c29555ab8a4e0fea9e3c671278d4b7e2c7859d25bd56a623e922aab4f003400780ccab4b260c30b559d840e0824007959cab471d2c30b55a18d5a185aa89c0432a2523760ce88dcab3f012403e54358ee650d2acec605035d566e32481caab33192415d81caab2f366410a8dc6ab2b051499855938d02202aac8c4c529e95636316958cab1f20d4050558d83e2562e01981aeaa3b0854a8e4bf788d22fdaac4c64f039d561e21f8080ab0b00b47494ddf9bbe379aac1ca1306e629b26d8cdb116f956061c68c628013188c004557f8092073aabec69703f932ae2f0954f19560e541c58b689957177c2f08b7d071232aaabdc8250d6955e636d8c4c9aaf1b9c6ab55778c9e072aab7c04f0391553eaa7956eaaeb0e5465555738d2a1adaab8c3810726304aab7c5df0bc255bc613838116a155be2ef85e106e60dd45ad555f8c92557aab6c049039955ae02481c8aad30124ab3c6490399559601f8060a6d71dcc9b54de98826117c27d4d9d8f421d726cdc41309f50cae195823f1b350cae6ce823d1bd10ca6194832aaac715ac66c556187020dec1ba8b5c9bbf0edc6ef555f839a006430b555d8b824a925e7c38d179d2d2e1ba8b4aaab70e4c1c38b68aab3177c2f08c1d16a60e3461b555787560b42a94c0412a7d36c61c28caa9b37090411d8d9b2a5236c2aaac0492aa7193c0e642a5854a06eaaa8c5df0bc20eaaaa7c5df0bc20dfc1be837116e1553602081beaa97107c33255498bba177c37f55478d3207f2aa2c70f0c7a1992aa1c043049654fa5e0c381178154460029510aa83217c0de553f8c8206f2a9ec7052a0554ee3618616a46b476491a91fcaa6f1a9ca9b553981261c02a15c563285554de3278702aa6b2f245e284c1178554ce3329531918a2192a97ca210982287aa96c08f046648ce9198260aa57193c17f55298bba1784a93c093009e03328a3c5870f750aae1559147046a419a155c231047e41fa154c2ab0a7e0aa2a92c5830b0e020a094c12929013a7674e870b1d35548e01683df240a027aa90c055009e12d2a8fc633044e1b52a8ec08d2a314b2e34d864f0e3e4b2aa8dc4332455546634c823504ca48ce91981fcaa2b010ca8a551784ca09c405055158c7e544e11c82652a2349740de550f8bee17ec35b550d915a20c2a85c08d045e07f2a84c6e70fad541e20084c50935541636f84c9093934de2ae87eb0fda193c16481d09a3b347468884c51a6d34362678d0c9a1f130c2638d0e9a1b13242688d0c9a3b13042658d1caa071a6c36655018de2102c25954ff8b9a114c26c86c529fb0fbc24154fb887218ac01a83faa9f3189c31787b2a9ef15ac26285e6a9eb15ac2f647d38ad6100426286e70bda1f4c46454f3809e52daa78c5330a7a179c954816ca6b317440b345718ae219649ac54ef922a245c45b92b9093214cc2f354ed806a18ac21c83f88da31a8431982270da153ae17082f515e953a607b852aa9cf104c34354e58de613f439c54e38ada133ca32523f8e3648faa70c32720d14d962b19364a9bf537c196832320a9537e880832720c1) (q (ReplayFast.packedGroup 6 0x296615b855e94ab5bd4b6987892dca0c6452c82fb0b9605a43fd85f103262954b7d80b12dd529660c982fb1afa2962b7dc19305f635f451d52d58aee4b5252ac2fb0b9617c40c98d7d14a95b96b7296f5249a1fecb7cc19315655bd6b7a96d2adef11048c1c3d323055bd6b15819315755bce1be8a4eade30e3c61b56ef840208b2b76c76b25695bae0648f60add320d441556e5ada65b8cb7256e787b2330ab72c19314d55b8e17d96308be31fec37984e30be217d2b70c7830fd55b661c48c36ada7064c53e56cb8ff6228a8e7d1cf23395a463b682e50f21589e3138686a9d72374020885a97c32f84628825f17592f86129825717c152c62d396d2a8670e04b1347818f021fca8c5c5b902cd3ab67568b389afb0de407f96d71afa0ee2756cead29d65b64b654d7d8eda03fc6be8299051e50cca584d7d8eda03fc8c58d7d2d215b660a68f7525f203fcb6f8d5d192e173c3b696d707720d5c0b380e92db252c2b6fc37d06f2305a756cead16715b7620786549d5b3dd4b15850b2d961e24756880f249a35bab13c37d18ad3ab67ba96cb2c564be40a696271aba35bc62a85df073e1e0c92687c927da1c7439286f31aa602c4756562786fa31527bcc0cb2536589a7bac50b1a013ab622f95f71ef23dd42328eacadb7340c1ca8c30adb34b44b4856d78eda15d444c889d110e231c96c82ad23160a440905637898602c4b1b56d5829616f2a29d45311095b2e28596caa8071bcca0156d38b76059ab66c37d06e6308ab65d6cd2d955b461c48c30a7f3180c9fc56cfa3da5aa2b66c2ef05ea2c4ab65cb39199258c468056c98eaa3582b63c1d10816193c25d56c58c12183c34355d98c1e0f4c30983d52bb15b0e8768efd08d2436ab60c28d216942661439098ad7f0f646574d7d851a35f2b5ec04501855aee16a82cd0efe0a0ab5cd29b0fb14f0e01d93c2ad6f1c7c3f54b0587b22c12b5ac03703615acea0b83930559142e0ca850aad6347d491585c6ad5f07240e580530ca15ab62bb92d526de56b2873c70b21cd5aae04c820ead53102474656a7a3ee16f2b52c3950726305ab51c27524b111ce1b486d288df11bc2c68472ad434424146909ead3f0a34848569dad2e18c42de87cd0d994d6e218935aad3705343e48350ad3343cc38890e4ad2f18c434f86ccad2b00dc07d56938a92152c168569181fe0b3ab47c6050c221d7ab46d67d295d5a2e3a087cf0c0a4fbab44c04500f94d7e1cd935ead0f0b3416a810f05055a1630681ccad0743b438790f2ad0315142de567f8e86595ab3ec6070c221b32b3dc409089159e68c78b08a9871304a61529387264a4a02dc05b0a1659e4b2e53d781724f5ab3cc56d01d2590446692d92ca959de1008350acc7070c0f956498c6e06c2157c2af071a0e5461142af855e332aa01c4e7096d4b3e2e79185a416592240ac8532309174e2e785bc8b270644505405b80b6142e0c88aac8a131dac981446d8b9e0faea559208855f0e2462b405bacde0facb2d965d280606442b682e92c82233496c9313270a009c463918b26361db408188c9110e52cc46588b30196170c2e98a8d0996016c20b841d1182165c2c985090a164b3c0b5846d01160a4440a82af10ba2372a01d641119a231c8c5874d05421e2490594db0ada0ba4b2088cd25b24c4c463918b1192032c9de85c326ba500c1b29662a807500c3fe8299219559d62e7853093d7132c4f543ebacde0facb2ec19113f14d162b685c32cb90fae0c883eaa62f0e2463043ebacb659c4b2088c901960fac17a93172cea4d1455d93b714d54d162e79344aceb590446480cb0b86117c1cd87fd0f0659a43f886f309fa59d426582fd21d60c045155675996630fcb39c3892b294d161b29344ace3064452e43eb87d659be0c88a1087d706441f5566d8e061cdab35c3d72905598e97c8cc2a8074be46b253e5871a598a480c7fd27c90fae2e1878914ba59ac905926307a20facb36966f0f122c243af890128062d02b37c74d0ada1e24b2088cd118e0bd43c8876b0ebe2aeca01c77f0c1a1ff4a01566d86ca05341cb964aacd727e498bc0ff05ea4c5c55356698ffa4932afec39b2bf9599e47f8a4eaccb1b0430b54e5a9ca1cc2b31c76b2712590c3e18b08acc30e649cd565f8ffa0e641e5565d8eaa46da9cac56d0bd2233446392d92729596eb268d04a7d71db49f55659809202028dbc4cb07b246dc2f356578c6e1d7ab2ac2f52625594e2ef87c9239e0d42b28c3c924994be617a92f8ac9f0ba4989564d83222acab25d3ef0ebe09dc1a75649a45614c2544c4cb1511591e2be9608ac8b0d740fb8330ac874b7c3ea56418b86490ab1fd2db248558f62e185e4ac77095c526563984be28aaab0c35925f94c0e07f930298d70de41b98c6a8f2b55843ca8b70a5f34be429f9316ac6f1b7ca4a5635801a003c06156338afe13749455397a72e126a5d2c25f04ba2e92b18c359260d58ae07f876b070258acb14c0cb253658a295ac38124e6167494752938202048495a88430b3a4a6c949562f86b64c1ab15c2fb113258ac1dc53178b8a4c5ab16c0f501f20082b15c2fb0aea23ec4218791053256d2b14c3812c4f4e242ce93308be7449c2f99116a34b0dcc07f9595234a496ab12c0cb253605bc2ce9388ac471ac466656218aea0bec3c9561f8cda19dc964561d8eaa) (ReplayFast.packedGroup 6 0xd941cc9661289215243be917d08da536cb2f52efaf7229727bfc8ff0ffa0644b34878307361fc43798a6b02d2032452683891efe482e0588aa291ff23fcb2644d588a61354bb548ff91fe430e0c6965c91ff064447f97d926aa0d942e780ff0ada178cb33876b287e0bd45d297292416141454085c3099e4bbc88d83c92185482e2b6920b14855ca607f8191290e2902a1fc76b0ada5254a1f978b122d599e0c88abaa6ab4d542e780ff0ada1dac9a882f5174a298ca4397d724175e84a7188cd0e9a4b64b94920aa90f509c29480e9290d4d562e780ff0ada29b417a8ba5151e4d54beb85c3099e599a9aad42701d24c4cbce88430712032cbe74ba58ada1964bb184d1119a2e949aa57d983224e5455357d794ca4d4454d53e596824f9458457d58ba216e424557d394d64d4455d57d18ab2015abe7ca4f276e28f2afbc66507be4e8e45388e291ff23fc1b28399289209ac0c6819113f22acc07f93a314ba1db417497cf153257dcbd057cf832206344fc82e90eda03fc2b697d12bef232444382ad071e29329d1c18d032227e40a683650f920e641a885df249a4f441e486d90d4e0bd49ca8aa70a1a173cb2985bd27462a64afb845d099e128c52690cf047a3d729d1c44d272a2a9c2e782f50ada5f4422988c9119a2a8c45a88c72fa6132424c874d274523fe0c6819113f2064455997cf14d62a642e184cf11fe2932be7d7cb032215b4be797d0afa74b642b682f5272a4c4c55380e90a52518454657d1a30e17b4bb18aa7097a13245468aa308a65daabe7c1451192032c99897cd87122932be5c19114d55f2622984d527cd532e42a80cb116e2324a65849aaf8f1774a8092e8af4b16dc24484eb0b7616dcbd28166893b1fac3f686d906da53340b785910b36179c467849caf8b53fcb7e51ab89b2114ca8085dd080a4e3497486c507ce46aa974c61708964ba2be1c5910bcd5f063c1839b0fe15dae2e8976aaf7f22d4bdec8c926955eee0a2816f02d60e2407f8aeaa99b215406588b711925332bdcd18f14d55326a649312a853139ca14518ba3161212bdbc27501cd5eb626897acaf6b132466b57b38dce30ca9ddc40b0abd4d4e36d93bb26a55ec63a693eaaf5f4b1c95755fbabf61fb29cac5c101e21d549ca57ad898a33c2bd5c2f505e62b52bd4c1ab103652fabd3c3d916654f463c193d0af4b122cad5c0392b555e8e0e08056af1b5e341dc57a1ac823ab2bb1c4d10bd9240e1af928c91f723ecbb18902af3f2324a7a579da8fa4c4c2c8963eaf37099492e81b8af33042c1d44bc186e62f02bcbc52b26de4b0a9f9c14506e64fcabcac40129ea232445a93c0a9234fc444f53f386b24644939949111394c9e3b593270f26163c9f953278ed64c9abc9c03703552c161298ae896072c14581578d8ada5e32bc8c10306f205c2bc7d2a1230d5e3644c889f2ec74a6c95c976298230de46084c6b870231aabc5c59127e15e261b9838119695e1e0eb9528af0b58b4905573591aa2284b90488b85de15b41bc944d2e6a0a3c44555cd83825732bc1c0372c912b9e12b8ae6af0318c431792baaeff4ce4066577d89125dee31886ceaef3032cbbbd595071230d2a4ac76b072a590a6a5c4c101625252690c783073e4abc9f64cbda59216f2658c60b0d9d32b665684d1098a32f2656ccad099232c268ccd1909a213146a54d199a42132468c57758d420d32bb9c5b927c55dc635782212b891d9e2008766aedf17442dc91b907e21212bb6c4ed2ed70f9424251f980a247e2bb4cca326a233aabb3c0ff02062beab73ccb32dce32e2bb2caa7151a0f6454c5763a8f64e22bb0c49316615d7e526825715655d761278a4caeb7094c12c8beaaeb3095c12f8bb0aeaf333412b8c24ab67136cad95755849e2baaba9c4f3090d5d4690786b6ae9f18240104c1186fa3042ba6c45309b61222a30c4d126a92e960749460824b04945d28a26ae97013c06145f18be21bcc27185a50b4e12cc2ac87eaa7b712fc9ed574993ce095c4fa56298ada0e043b580ff2c524b7cb99c8c92e664682ba3c3e529d15d161ac8cc8ae8715342de574187ca15e4b9fd18300da110ab9ec04110be54fab9dc3e5284e580c8c4573985f651f2b67c2fb260d46261f696cf2c59222e3b68103055a222c95c885723115cde6448c930a523212b9ad69111f6240c06592b923134624b99c5910bd15cc61b5972f8d921222a32c56d28c95c569269715101d5cb61be837918315cae253855eae5303a498954918a7e5242b93c37d18495c9627c8738ae4722542af572186e646429b4c4c126d15c7e38e93ecae1715b4172944cab030e4cac04a5385c2294a756d70b031e3ab2b80d7010b795c7662886f318955c6e1ec8c8eae33173c07b8166a98b01eca6257178f0a4d02b8ac8090e4a5c4e3c1839f27d95c2eb858aacae2318c41fa570f82160c1c09e570d874a1fb2b85c18b1d595c16085807b060e46eab04c57d2c121d349c9c2ef028a0dcc1ac93930a6e49ca9c9c373028a0bbc1ac919124e64e4c44e4ead8a165c1475657098162279ab83c85f106d5586177956089bb15fc26e85f4ae0b2954b81c19313f1196e32d878eae031f24b2983512dff1aac22e5271a4e205c2b7ec44b0b794e4e4639392adf7231cb7ac2ef0f215bae17d8d7cadcb0d9c0b34a5594aa5b4cb1dc1932c75))) (q (ReplayFast.packedGroup 6 0x135420b4bfd882a0bec07f8d7d0b1617442b688c9119a235406592d911424a1c94480e9284e32d40a68bed02ce0d5c1dc837d17fa518462d4bfd9a5e09745fe4cb5999e2e9465a4d7d8b1610542b696290ed60e0459d8c730fb2245c95c85ed2ec6132420b84d5166131ce36e8aea8b1710542c5918718e6324659a96291ac931ce0b485e300b6066c20a85d1192231cc4218d7d1682334c17d92892c5e4c1c0748c0f06ae59826becc73113258a4b908b08992315b42c585ed02d2178c02d819b2bd213cc20a88270ba205346488b41287e03fc17d8d5b098a105c1f2942707da5daca4396032c5a47b42d587692d5132462e881690bc6016c0cd814d0ada162c2f695e9082a58a48c784c51bea105a3e9c7550a31162e2c588c9082a31cc64891ab253658a43b583812c4a1f6405486d928622cc43e98aea9923016c2e8841502d2178c0cd84f3082e162c46a88a1119a2324af4814d192235f48d5cd65272a2d026bed29b2c521dac1c096250fb246acbb04c91829a1e242f1805b1012105441385d10ada32441ab815f1afa3f646b280f11681162e46481690bc6016c0cd95e9082a17442c58c73029a37d420b84c5231e58a4a1f8d5aa31f50fc5984df5a8aa14a41f696488b171e242f1805b1012235445088cd25b2232445a80cb02d2066caf484f3082a209c2e8856d0b16105c639814d19220d5c6be8b41287e03fc92d8d5b00b210049df890a9afb0e0464ec2ef0771324696c88c72236059c074928916821dac1c082ef0f2244e4875828f056642ba639d29b01964f9407f9629250e334a2c5c4f30f12515418f82ef21d5105e69996291645105602d85d9082a15b420b9187104e016c2c58cfb0f06177c579c5ed097a268c682973b15e5162e0b485e300b6066c41384150ada105c2f6918719f657a43c185df097a1434b9d8cdf098a33d496084532a0253fc45f83f127c64b248dc8868882b016c2ec841700b610542b68d0b1a0a1dacbb18c72882b05a42f1805b033615b420b85e90b1616442f691870ba257a420a815f02b62c5c67d8d0b01fe509c9a8849119511056af4856d162e33ec68580ff05ea1dac9a884151951322e32686fc9907122c24384530a0531de2628a7294eb1cacb5b479386ba32a22ecc18b14f9105e20b818b00b629f220bc82700b6178c0b4819b082e176446692d9119222d406585d10ada268c58b939505ea03fc67d8123174a016468284f314ea035c65480a9029a1f249e8816b287e1b642cd95f919e9176602d88cd25b215b466f8b17272a0bd4a648cfa882f016c68581690bc6016c0cd876b18ee233496c88c7119215b43c485e30bb22c5c40480ff05ea4bac09187931a0a105c20f84f31bea230263bc76b18e7337c58b82f5272a03fca438cfa98cf49343e4839f27a21c741a786ef0dd6121c13b83ef0c2d2bde120817095bf114c25b4a75aeee2c5a413cadf11162b7c02d882714ea062c57b918719f6209c2b6805b15be29d40c58af70bda1324bb18cdf09aa2c3c60ac2f524c12bde2b688cd118e4b6457b8d7d0ada3054074964f162d3056a138cde95ef1db460a4a75904e016c2b68af7230e17b4bb184c914de29d426a8a7295ef05a42f1805b03362bdc56f4c1585c24baa57bc56d119a231c8c74827904e016c6824af3aec6337a56fc82700b615b452e818b15be03a40af815918f62bdc6338c151196233433492d925122bcc636c5c12679319e4138a5d03162b7c0af815900b603a463d8af701ea145417785d108be15b457d9629174a5e74b33973719420db48eb944895ef0bbc07485d10ada2bdc6488c672c564a24bce850d01ea327496c836d0bbe1f2446694490b7a17b48eb84530a52322c2628c8295bf016c52e818b104e17446368adf0ba22fb4177966726a9319e57b963118cd2fb60a696e495bf174463682ef0f120c642f18c9b15be1e2440787612e1243ea56fd4270ba22fb412e8ade97db0bec5d2825d17d931b663b8aed05ea4e546399427174a31b260ad18704ae3052944c0ff2b6932462b6928919215c263aa8c928a33170428c4c1186e63042b75d6fb1199209e02d88272dd6062c57d888b162d5bae02d8a7d2cf3222c52e518f9afa5ec4b234d7dac3a4faa413c05b0bc605a408c819b104e0bd48c78d7d2ccf58c4634518f98f6463c654566182ce597e3649772904f57a407f85d10ada0534413876d05ea31ecb968f7f92125e741dc89ef81d224161ab8166904f05342e8856d104e3dfc17a94db01d2059c1ab944d272a33ea413c14d01fe17442b682f5290e27bc2f485ed0b22162c20a835709225c2c642943f098a3232248ccdf287e131467a441581fe521c0a685d10bb2059c07493131086209c06588c1120a05ac3c9943f0922105468f49ef829a0bd42e8856d119a231c96c879113de1d34074853102ce0fc41f7836703653dfe2b689ef25b223348c38cfb2dd6324a4f7c0ff2b6a4c4c1748c7a91ff5c244f7405b832206344fc819111fe06347bf85e3076205a4382805b153159363418440a9b74e546494f7f832223fc7bf94db029a174407f876b12725f64a1f8aa305ea521c54687d3149950c62299430a9b703fc3e897d2a87f14342ee845309b25404be252ff8bba4bfa295c3f10a554d56b3c8afaa5df06344fc4f7f83222aec7bf88ff031a06443fe878925de) (q (ReplayFast.packedGroup 6 0x15b4b2a4415826615b420a818b0cb622fc20b8b2b1612170cb9a85e8882f0bec5fe97a111922354b9a80cb11424e546618c250b9e0df4998841707712ff6b188cb8917f196c20a818b0266016c2b688bf16562bac2e185e9119619a412b824f04a62cec5708add17da173c59a9451268a1464b358b22917f1e242f188bf0f922ff4926971527a2203c36c86f318323002602d6411891300645f87c917fa4f4436c80ff18025e8446488cd019622d496c925b00b24e546028bed01ae173c0548c4f183f0df40b84c0597d6352c6024c0198024e545f685cf1a79306617d80ff0422093c6248c4d0b865e849ca84c12f2a232462785e5187e22d4bad80590af24f045d883ff29512ff64458c1929b6173c1278bed17e122feb148c61272a359412785cf17da303a413d4b114e9196e20a818b0266016c2b6878902da232446680cb110e22d494d88c725b233a458b8c3501fe5254685967319520bd4989865b18f61db49f5838f05220ab232dc7c90bc649349e8880f0db21bcc6a58cf489ab0e2463144158266016c2b685e302d2066c53e8a4d15320df42e185e911aa22841298a2b2e6a0bbc4458a6b077229740a683572e0a5c645469345154d0fce3a696472c3905b62f485c319d104ce099818b104e05b43c185df082a174402d856d0f12178c1f980e902be056426a8be5028a0dccb9c973515d6253c2f491870bda5c842c788bf097a2264b9d888f0cb659146488ae089ab4934b8a880f2bd213525f2c56d16120becb93979c89ab2ff4633876118e50fce099818b02da105402d83f309aa5cd48c3865b284e22feb718b348cb715b4177963127e62cec32c8b2289ab0c842e884d502ce0d5c62d96cf16622bacb9080b11132032cbdd43f3826605b420a85d100b60fcc2db85bb0f92059c1ab8be5117e196c8c38cc2917f15b4a13865b0bda33342688cb28cb70bbc46a88a12e4e0ee21f9c82702da105402d87890bc60fcc407924d2ead0fce099818b02da105441385d100b615b427995e9196a0d5c0ad83f30bd2461c2f685910cb603fc17d927306fa309465e8c4e87e732d427987890bc6232c3348c1f0ec20fcc1b586c9090e0f5c45f8cc287e757a427987830bbe1744926839f27a22fb49e5871d27c6121c2d88457239e0d5413a8d2107ce0fcc2c491ed004249dc2af889501ad307e65a83572bd213cc2ef85d10a1a509c2de844d08a632f458488d51142233496c88c9116a15b407f82fb02460ee402c837d01ae307c61080a92a0d32f628685df0ba249341cf93d117da1c748e7848706aa0fbc13b8d20996b13cc2e88167029a32445f9824f1849327617d8ba497cb13ccb98490588ae026a099c415026605a42f1805b03365cd48c39609154d04ce0b485e300b6066c0b688270ada1e240998a6b249a203c2f684bd0f0617442f1814d249a0e7c9f6871d0912121c1ea890502be39646398bfc920b17442f684bd249a1e0c1cf93ed0e3a12242d886eb0f9205342ef816717da49241aa8277120a162a099c5e300b6209c0b687890266203c9268a6a8fa731b46614133904e05a42f1805b033605b420a85d10f121f4c07480f702be056409987612b922f946398c91097a4d9c6614c918d92122422a96ab045931ce36487830f925c549e584870c7234825f2c78917ca2ff63c185df0ba249341cf87c92e2a4fb41a8871d239e2fee2d884888fa7235445081690bc6016c0cd816d082a209c2e88bfb02ce0d5c3e9836717fa28f262dc45309b25cc23e9c5d102ce0d5c46a88a1119619a43c185df0f12178c1b5924d073e1f24b8a93ed0e3a122424385b108ae0f5c8ce835504ee24143e98bfd86fa32723e9c56d0fa6313a5fdc14d14d52f9651e824f17e524162be846c917f15b43e947d58a1e50ba3c8d4271645196e2ef8b350ae2143422994ff2a0232f22b8cb351662509c2628b2289ab57a42798373028a15b42dc93e30d92135442880cb1122226446485e90bda163c32d91870ae1196e1ad8331077207dc17d8aea8ae316e460394272ede2fec45f84c5180913560a2959502de2bac05480b128062cc220bc13f120905b60b6841703161054413805b0f12178c404857109aa1e4446688c70ec235946b982ef0eaa43ec32d830717c9196e17c865a89ab17443b583810b16232494d9625271257fc3ec80a90f7e1b643ea96c90db613542ee8453097615342de814d0eaa330a3eac56d0ed65bac2c54791a30e35922b8c415082e062c0b685710f1b062c55d45718ae2162e8c38aa68ae30e042b6876b1192233494d9625118e1f6405486d928625bd426a80b1149913563aa8d4c82db105c0c5841502da591c3a697470ada13542c585712ec635ca2b8d7472c8e1d34a7483d709aa23346b984d10ae1162eba396470e9a2a3c26ac56d09aa2a34bb18ab289ab15b43b583811192233494d88c70fb21e3426a86591565135669686dd187d05b620b818b082a209c55d94e907ae591c3a680f70afa042c2b6876b070213540b685e90b1e1f54b7d891282db15b43b588c9119a032c94d9625118e22bc9c487d901521e442ce86d905b205b4a18813d0a7a016421184c515451356ba38a8c882f10542c5841709aa2d049ca8c9089ab58a43b5838119222cec8c38c732d72232220bcd7d168235f42c584150ba215b417d8bfd0bda35cc2648ba51ab6) (ReplayFast.packedGroup 6 0x1ddc3fa8cfb249a4e6c0788c7b06da0b7cbce5355829a0bb45fe837d2e5a49343fa8c5ca3431f242ef87d51a1256c43fa857b0dde49348d046f58ba2136c96084530dea5df28f0d6a323c20d52938c103016249c41dc52e58d021eea65ac3990ffa59a49cd877d19693dfe065929b0fae1f642ce95ce95e703d407c894f164613b41f296032e7e58b2062c0c51efe2bcc956cb3b04ae2baa579c0c51efe2d040628f7f15e62cd42b180c502d2178c1d8819b1efe2bcc2e892e501d22cd48c388cb0cd21704279851b07ae121c36492aca5cb2fb4956d75515c1498631b876495e703140b485e30762066c2798f7f0ba2016c95680f901ea2cf42bd8af30ad62c8c33f976d07ca115cb7b4af38af60e0427992e50ef62bcc36484871036149c93049098702226444f890925364ae4985d47b0a714b9657d976728694ab62e88bed26162cf2950c2db25194986340915d86121ee27bfc5d1029a0bb45fe838106fa31825fec56f01fe3dfa062c0c517fa2c5a724c813045935f63bc87ba97fb064406289f895e703e48fa93668907016c59e40c5890635f40628bfd0322057c074856f0bc6342c4058c4d18f62bcc67d8c011196233433492d928ea4c4c14a828b0f9a425a579c77b03223414074856f01fe15ec57988c9119a4b6498982d90f6e149c61a92c102d633d2579cd050bda2bccbb184bd0b565dac66f4bfd83220cae02d8d08818b2aec6be8483018a4d447248c4d02d2178c0cd815f01d215bc2c588cd25b24c4c16c8bfd065629725fec56f01d2162c46692d926260b6462681690bc6066c0af814d0ba20f0452e877b17fa16dc8ae8037044e03ec13a834a9c9331340b485e3033603a42b7858b1196233433492d926260b647248aa728ea1d343da92598c5a45fa724c2d902be17441e08e490b6e29743bd94d322b939260a68bfd869e1f360709694818b05a42f1819b01d215bc07f85d101f203d45fe93510af6031409092d9119a17b425e92a12ed64e9c1f2852907aa115c22a87590c2e460c3378440818b4d440af82d905e20314930832b872e0f2a062c57b01ea03e42868c4d02be05342e8816907820cacaf383d107de29743bd80c524ee06c2062d3cb01890cae28680e90ade03fc0b485270eb61d643d080c50f7e16dc3e6848b090a12f42f688c9119a4a6c96c811f00b20cac55992ad176207cc0e195a48657089c97040c5869e0d448be820104064964b5185dd0032260ca5d80c506552ff662681690bc6066c074856f01fe17449a88bfd02424b6446685ed097a4a849d383e52ed639242434bfd85b22ff48fa857b25ca29725fec0f902be17441e093550b6e1f345fe9366a6ab03d407c814d0ba20d3c1a8935526cf579c1f781b2a5b74b6c08f53558a1a149c3ad875923ae49642d5848b0d421b3a92cc7d50b7a115c22a925897fb149c5fe535180b62ada6becd7d26a2064468553519afa2aea9a2c0f125b935f6241856f029a174402d85e3189a35f40c88bed02ce34244058c7b0ef64c2c67d8c0101e2232c466866925b251d4989874d05160b6417887b50f6e3ebc5e681e90a964cf619982d4a61756f460c83f123d14bae3178764a5432a342688ab2a2bb51fc8ae848b007203ec8f6827505a105ae45a80cb016205ac2cd9504a4ef1f2c3e693c708961de43dc4d7d8ba205340b485e303360d940b34cbd84ee5a8a241c0ff029a1744241819109e657a46858c35072a4b7c65e8d7d19e9120e0a685d100b6178c0b4819b156e49dc0b48aa324c220041828482a4ef03fc55d8a4d072a4b7c65e526194ba496e6268abaa493144c2888280a357177c3e487d50912121431892e893df33744f7856f05c60de4bce51a1921e463e3fa877726161ecc34083149beb1fd49264c1f8162307a65eccbd2a1135f696084530dda5f1c31893e29a5f580cb164cdd8ade0b8ca264cbd922e02c49be4c5b90864b6406588cd18b5126e467849a996b0d941cc9449029a17448be816698e7102c25a4c6d899202c436f94cd02e1319e63397ad19b9319e26897b498c70e5436e92df0fae245c42bd2b910ae316e9218591266131362b780ff07261dcc9ae92df0b224682610c773234130662bd852c980b19fc2224c01a30e33ea5fed3810915120e2ee845309b254043768be525d219d436287b50c6a120a45fc3952a111bb63e686ed117d2f9600c801d07a6030c25a48fb81fe05c245fc5dd08a61364ba1936c91170bd41708aec8fa74a842f6465b8ada23ea20ac5430829105e96f80ff0ada1dac7bc9732882b15148e743f38ab60b520b6d0e1083a43c2099c0ab0dc6230a02dc1330ada105407483f300b605b407b888b119619a4b9a87d282db15b40b685e90b862cac1778bfc82db5cd45f2405b882a03a4099805b02d90fce20a80e90266016c2b687890bc60fcc20b818b01ee04c4b3c888b1192232c45a86690cb61f2492693d1101e1b643798c6d1a7a313c6a58d4c8cb71e242f188090cb5222e2f491870b8634f232dc7890ec20bbc87d843b8eaa2a9a20bc56d0f12178c445841716562bec2e185e9119222d421d8b410f921e0c1cf87f3249a1b644078aeb1a96524a21dd29b0ed60e04b1287d904822baa20bc56d01fe0becada979d25b20df44668c0487e703a40b6c56d02da33a446588cd0cd24b6420b8b1701ee0fcc21d8cfa882f))))) (q (q (q (ReplayFast.packedGroup 6 0x13b41f6942707ca580c07a97412c5953c60a3817ca72f02c41be816f29e24e5ab12c7732d65586e159827c8f333a0c20e91128ebf18a43cc875eac13292412f8a3eabff005c00d80c6abf31c3c38a9176aba7003cae9535389864d4aae9c0931c9149d62b69274ab9f206c0d8862d088d543630f841d00ce54341ef55b5902608b40d55591ae9e06c2aa7d02103b2075c89f947b1d155416388870f22bd54063a1827e89b3174422984d92e5d53fe01f94fb804a018aa79c61b0c7e107c3898664a9b7187c46e83df114e2172a66c13700f95326049820ea96f1f242ef9700822352dca79811102f90a960ea82a4a9571aa410654a98bc2051c3ea529da9524a74aff54a98ada17b2296c57d0b9a52ac296540f87361e0c3fc857b281d52562c085cb0be912de25984b7081a030aa49c5870f6d52363b295bd0ebd521e112833724a20a0c00d961aa8f700cc40b547580560272a33c043047206f2a30c04903ce020aa2bc65127f551361e287a5063d50f61d882ef15f10ac63b982b0a86b1aa410454318a1a50be288876491ef1e0c3f947db82e205bc29e853f0b36167425088f70fb5500e3e487eaa7e71ea431493f90d194946008800f066e089492853eb804a186c23493e5883a0f7a9f1c33f0e014f4616293d2a797089c90e53a784fa09fc00b860d03a14e663bb87f527b14df617683b8a6ef1a848ef4c1b828a0dcc0b746798702306a337c6790cde4b22990c1450f864c842f64c1ba536032c60d537582e205bc29b97c2893f2154a6688b70a66127a911c75b0af6488a9abd3572b2931ae17696308f2b31ac3ca44af8b7212ba28cc5630a314d9e3bf93caa6ab11e4b4b4e958aca519a655d54f1955069e39081a68d571aacb554285858a0cfc74a8285041d109e2b98426a5bb17749ba527daef61212932c40b0975460e1f283ed284e15e4b0180e901ea460ca46811ea31311543564d198e861d9265ac1452536032c3e195d29843193c92a4903820630820e6c0932e950316062818d031612440e680c5031a062c02d8ab70eee1fd49ec8a7d14561a461298a4c8b1702c452541cd818a06340c581cd09235d7c53e41cd818a062c02d8ab7018a161c2c5818d031605342e889030922042c3bd830b263e4f643db929f0cd619d4a1e82d3039a005400c804900aa1a44225813d02be0d4c3b285110c22157c10585ab18db1b24245458b818a06340c585e31012162c4814c018cea1ee25fed4fb006a0fec31a87b88b1703140c5818d0922162c062818b031a1244185877b0b0e232c3348c6d154e158c2e08bfd13de3002636c0c5031a1762248c30b0216161c0a685d129d203dcba383d107ae27bc09e943f00b22a8c24895911519319e1c0927c89232334457849118035d7451c449199be12442b592649207240c6008aba983705bc0b8859d0a71300660d88c90b15240e0a685d129d203dcba383d113de3004481943f154530066858d33181e328416d835f0ad65132481cc0118362324633858f14ba28e416d890298cf53dc5464c1ba5e22972600cc7b19be1244978979e97fb03a49bb851b0e9a0f5c3dc8bf18e5a1c9c2434af38d9213ac24449ef829a0d9c9ac490b86f20df460d4791aab25bc463e46f58cde15c62038440893b02c424e43f185da0b7c63d416b9192532c45a890a818b016c062816b07e215c495643f198ce2c5a0b5c3f10ae217440a680c50f92177c3ea80ff0ade32d40c88791073e4f4437a80e902be51241a880e104ee1a9c07d803100724b040b582ed02424b6446691870bda12f468c8487088a189c321861682d706440b546f58f924f442b785d117da1bd40b589ef230e17b46b084c91a9927be176856f119a4b6498980f11ac20974603416b81fe3004682816b19e91e462b780ff029a2bcc074879105da27bc09092d9119a461c649479181fe1e42579c0ff029a2fb43c889ef17e11e462b78cfb180231ec07888cd05be515a1f8c5710ba2053406287c90bbe1f5402d85e30a1a16f4226845708aa114c5fe8c670f221e0c1cf924d27a21b641f8918916762cc459195f90ad6233cbb1479180b603142b88bfd18ce05a42f1819b162e2cf42bd87910f9217440a685df0a1a16f42298b3b16622becbb38af306f215ac6368aea8f2305342e881670f220d5c57d91e18ad6468616d944c98cf49ec59e4bfd818a1f242e8814d0bbe14342de845308aa115c2b887d50bc632d40c88c6705da27bc5fe836d23421e0c92693d107e2057c07c944906a247b413b934905aa203c2bd87a52576157c1f7864d0c2d0fc60a685d117da203c60c95bd0eb61d643d283f123c146863e485d1029a177c28685bd08a646840af9449235758048be51a18ba22fb45f8cbf104ba326a633ccb5032215bc07f80c50f9217440a685df0a1a16f422984570ae21f548d080e902be03e407a8021235647b43c1839f27a25aa41a8934918ce0b542f682d925b946ae074856f1a0a33d463d84c905be4b742f651a18f9217440a685df0a1a16f422994271a0a33d466f976302d723240b58c34996b031402d85e302d2066c93d8ab68ae303143e4814d0ba2016c2f18169196a066c27991a1167a2c5c3bb95b10fea1bbc37986eb249a2cc48d58aeb2ece5cb422680b102e24e6406584c511922c8c8c38583166a2bcc2b851a1829a15bc9aa8d092342) (ReplayFast.packedGroup 6 0xbdc40e5825853e2782b0cc7c30db61f5a14fc29f18d6259a14fc29f1316514e1d1801d0032044cc14429f86de0b8c0c2829f13a60d64951429f9392177c3bb857b2c3203f4c12982d01d20f441d881852bce1d341f889d313160a7c2b79452b05b0f44adf582b85da5baac14c181018e53c2c13d24d273a6012a3dc1f128f560962f081132c31608e2d985ad0abd4cbe2b5932eb043315c1b88cca99ef0d941a54c3799ee1b7c61b581fa97a205ac0dc5c90be95fc62aa854f02c6056c93456658d8e5992b9cc77b0f0620328c0c61d083a4602b5ec5810fee1ecaa1bd0f7050e42eaa0bc6371a3150360bb96bca6171c5c13452e583da5922955c6972a154a5e0809436981f59243d94c0d833a190446f4afd95fa06c2605d0152aee44aa154c26d055130262b783b91132227444f929b25b24ae4985812097e71a0439c4387a646244c44483870ee6303a5f5d73906a52d363bd830925c92b863bd868106121eea51cca393036302251cca3915c250345fa8b4d17e6302c12b8bea969b3034bf88b4c8cdf0e6c3c183050ff219bc3f645f18ff617c2607c10104da4aaa603d7b5252d2d3602d8b4c8563040ca0b82b09473062c51c4bf3b03630241768c0f0eee1fd4603836d27362fcc1b88beab03b04042b785ed0fa62324466888725b20ab4146946a981f0bb45f58c0f303630241bf8c07afe2301c5a6581b832628e2972c5810ffe4b92603c56f2f3a03c460385cf303615ecc0a581b81d203c460398198af64822c0bc63d24694d0e1769342b02b52f48f4581382ee0322c08cd3728af1b5ca2b519ba3360d52c07c0952d7960363bc866b0f75602e3bc877528271ce4a098736b01315ec9d558078efa09fa9f2c02927c9601600c801f022e5862c01c57b0f7519be3bb85830cde1eeac00c38f2c615ffe2768488a8471ddcb5494230fd95ff63bb96b9228d4cae02f932aaff7177cabb96af0b664f32bfcc2bb2aed5fde01880fa807300e41fb543f8b9a50fabfac60d0d19469602c91a4af530594bd457f381d251aabf8c18114713a560788e94af7f5efc9ed57ef8c4e1c6c36757ed807e1074031949b0ccd4766121804323b25fae059884110c54e8e30f84190e1a0f7c9d18660896f12dc06457e98afa4aeaa99c1dd2a655f9e00b8282aa6718fc20e80290c46536c46e86b12a655f9610881aaa30300bc8c057e3842246f2bf0c0410c7e07740df57df8b9a52fabeec211006606aabedc63f2a614ff601a93fcafb31844317836b0eca173c0a69268afaf009423193e4afa718443b257cf8c6e08442bd81b30b9e52f2be2d68f0da95f0e2318a80af7718cc8bf92ceaf734e8c33356d78c221b5228fd17f23d21d94a46851f2979469e19c91a6a68b15a408082e3268a461a5c5c1012dad2a6ebdc8d4300b62e2c0c08a9aaf73064c54d57b587023dfab72d61707ed541e2c1877b0612501274ad7b51d2952fe01d94bea71304342af531181ee15f409e49158b325b92486c7772621179e2c387770fea5ae43d9458d8ada13142c69507116a22dc46489150bce163c9c4458d8ada1dac2cc858d12195ed645d88b527b55ec63bb939aaf5b054c2de578f872a05ba8d5d1ab26b15baebc783592dd551f6078947c88bb1a9422e57a18c06190c3b287b2a9df170c26094eeaf3f160c22453e58c3e4f92bc5c1530f920e841a848e990c2487c8ec85fb11d154c60de95310cc55df67529171083a455a835c76b0fb13936835841d1c991e060e595770f015dee02d8eacaeef189c366472fad721cbaac9d2672b261ee2bb9c77b0616161c98f87b70c523462996d32d0bd15dbe1ac8b6eaedb115c063576b8d2e0234052922d03f95d9e288828284b7095c5254125824a2fd450d825b14f15d865018ead14e157aeaf589deaeb70bbc16d8a5aaeab02540634c1197421d545c94b5d98225d545ae8371169d5d561b7837716a15d3e90280a4ae971074a9155b98bbe56e2ba3c10900955d0e23495229963180c65854a3a9464e0221dc43b156d5876b0e8d08ad935b246b85741983a2d4c1c28c129917157c3518c8aae7f042c08383a497d31a8c251845c945f28bc5f45739829a0d148e757378ae651aa517c193145d5cd6926943529aa1faa908c68b0d121dec9085733a25a1e2c89056779c2659dab96c7232d715ca609d812d0abd5c860a6833d239d38b671696aeae2f0c143bd82d0ae13042c1685705872a105ab7dc4cf0bd55bde30186492deb1d943dc56f18eea45f2488c7c3028a0e3448854ef8dce113ca779508a7e314d49f8537d8ade17a446a88a126f95bae1ba83b8adcb14ec250530785ee4c1ab71d37f0c2d5ae647c87c52b614c161ac930492132264484890725364e3e29a938ead6f04041748120a51b0b8c9465321a64232d446447d385da15bc3e983b881bf049c06f80faa84350843f952fd85f64bf2b59c6c50c2d5aae3e4878306a2495c70956a98eee1fc2ad0c7e50dfd2a1632482fe9447143c28885b10b6656824f8c9f11446017c54241cf8a960b040e74e2d858238b2b51c60b0d155a5e08585852e2d59e634b81feacd700340d84e3d8d92121a0e7ce3d039e014c2af5669844e5632b33c015001e01f2b30c70b2ae51c263849572acab219443781bd000a07f2b27c11311ee59162dd817ca8d70b8ca355631816258be081817087db)) (q (ReplayFast.packedGroup 6 0x1c141e6893b0ade03fc49f80ab03a6179448f86e30dc20e0496f85ed10ae316c46488cb119a245c33c8c67116622bcb2180af092e12542c881410ede25d448e89773052248402e842107b604ca2f2c9bf298623240658c1f130902ae07f80ab137e26cc4b785c300be0bdc2f240ab81fe15bc1e6891f0dc61b841c092df0bda215c62d88c91196233448b867918ce22cc4579643015e02ac24b84950b2205043b7894312da25ac48d89213052017446183db0841250e17b812300be25d249fc9a5123e25ca49dc92d0316254448f893e924f53bc4c8898f0ad6530c46488b52be602c44b8449da9de24ec4a1894d0ad65e54493849c929b53bc49689b3123e25d24a1d4ef128524aea7789a900fa270436c893b1256250e4af979512b924aea77892b134e15ac4d489c10c26183c24e87d10e0512764df87770f9225dc3fa849c928353d4bda88c8925753bc4d489c10c26183c495927b0e0524ae36c94ef12560f442e194e90b9e56f40748941132e5efc4a149418b86250446488cd116a4b649ed93c1128a14cc176931292834d2c4a7492b8e0a250445a88c9298650ac2b5892a92831b64a7793db1a9625d249dc991131e24ce2b593db116a25f2497c91f2b4924b63bb87f52805249e48f897692471b9c4aa4921903a187c30d846a923f02c43738395093e1f6a2eac9390322175403e898d0baa01f40c589412bd206244c78cad29ea232448f80ff0302256248fc0cb00fa27040c08959183e25c22eac1810ba92306058978e8bab0644af480c512a6256a2bfc5cd2b79141e3bb87f52739100e499840329ed11462e484848807100c499807d132a064c06289cc880724cc0c589bb138224cc0c989cd129a15bc0c88181298626844b288c901fe032c60f898081db031c980407da88601f402d80ec80fb274c0ca807c865308bc80140fd83de5ad2076c967030601f6076807d2886248c8db80fd0652100c4b08181125d100eaf1818512410ca61e883d31d5a0ca42bf95e3125a13a40c78443234a247a194c92f031226da076c07d2886248c8db80fd138215b449d8f6d28a603b40bf85ed1192248406593bd124d03b6a29856d0bda104c0769081139103b61e6894f13160bec2e08507119a4b6446388c9110e15b42ea876d06de4c6c080938528d6230495194b3055a078c201832908a203b249dc07d2886248c8db89c1280a1614ae4818b28a64a7449d54059eda253ca21856d236e270403e94530bda2324065929d010e5012a29c4c91261501603e89db236e095c4aa91b704ae514c4c24f6da88646dc03e805b0302254e4b1825712a901f64e091b71246510c03e893907a257a4aeb94830302016c49e895f0ada530c46480cb010e254c129895480fb510c4918f6d00fa532caf49405136d532e4918f6d00fa24ba7b6c923031e575c497407d832601f227ac579296901f61e8801307a600642bf8f6d09ea01f2a21c0fd13bd30261ba8c08974b258475689b6924703f44ef86150c124a1c07e91b71246203c5d289db0eba5b144d886592bd645ca5d2c9db01fa277c2e78ba501fa57844a74ba58b9e0bec4e98ba51361248e4919287832624e2491c9b1250e248c4e085c3089e13148db80fd1272510ca6594f783022592a65c145272e2602a21c1812ef6259a636c11329e1248ea21892d288646dc6368923049e2492a54d05d042e449aa21d5e913794a1ea219287136d38f62798e3ca8fb1734af0544381fa24bc4e694059d5a06044b0407d80fa110a8dbc929236e064c4ce51b781fa06044ad805b134142062bc95dea0cb56b48fa85c6a03f0e8cb274f7b8aee577a636c5d107a20f546364f6d87a20f4c2bf84f52c993d4e1d1924b022659127a3c583061e50127a0c563236d24ae4e194ef135503f6ae380fd2be252a4a7b891f125e24ec2b785df0eee24ac16c8305124e060c4909805028a0e142bd947d154d24aeae380fd29ee24eca5495f1123e2704c12892f0ade24ac49884c90bda23240659673124924ae3bb87f90ade4a7c492892b2ce602c4121c401098a532a0c4c3d107aa1744aed40fd81fa062449482430302256a4bec8c92985090eaf880fd0312250ca548f41133906260c4824303062552121c243031252a44be8f41871a05142b7933101962164464891913825864a2185ec84870624af8893e831324e43e8860f0c261c0c190801d041e2704373838b003206240668243203e3dec7a383bd1eda0c9c1178f53058a3d0280fc61306420074107823320ca0f0484042438c260074107860f003207441d78f7b203e090c832582583062482af8c18d2b8d23f647e8aa6ab8f53dc07e8928a9ef03f40c889a2a95303f40ca819312510a7e3bb970c81fb03f414f94a90326247aa54c18f01f94c8e916957c81fb03f44e95287abd224ba07ed32312ce52a4a7b89e12be203f494380cb1192461c1e894e9139153de1b989c126421324a21d44313b552a614f894ea6470a7c9919825129d4c8e2f0829f0642184c30a89e1129e1f3cadd898b2646245c95c94f70b7e52a2a7bc9c129ee26c42f584bd0992510cae38ab2b04b041caf854439382131425e94431361234e2c087ff11a553be27c9442853f270414f83210c26185463598250f860dd44b387cf2952172c2e889d3137a53bc4c1582d898a17b2c14c401098a4cbc09184230c3e) (q (ReplayFast.packedGroup 6 0x27d46df8bd303c608ac6c38dc10e2a26546de93c3244e206c244831309d613b4a398ab1154e1d546e2499588d226524fac1bf15ae27d46db48ab837e2b5c6db88ab13eb18b498d81ef24163714910881b2d6a008c6c38211045636f46cf8dc108d221ec456c8ad1076029a455c1bf1aee36fc0f18d8717a608441158dc10c361c544fa8dbd083a4fac23488ab11e2239ca87866493eb16c428685130b464f0c913803b091203ec27584ed1b3e27d40788aa697a736fc6bb854d0a8646f46de8447083a2fdc7c494d31b8a2f4c6cf4bf79b7a361c2d885a31b82122c1108bf697a735dc56b8db7237a36f420e81e30a1a145c8c08bd317f222942b381e510c233646d7824f11b92b5e6c38ad71b7e35dc0df82d902be367c08d85430aa204f4286854d269e4f0c91391bd089208ac27584ed1b821c544fa534f9aee2b5c6df81bf02be367c08d81df1b7a26542348dc1052e3e246e24ad79aee06fc16c815f1b3e046c2a18551027a077c9a781e91b0e06fc2d885a32442206c1158dbd091637042348ad6a69f0b640df92e5051236d2972c5110a26153c2a88283267a0a026e1c861264123ce990823b03ae23ca6dcc0cf2d1106fe6dc85b50b66144428685131b860d441a9828105420b1415983971b5e36dc1db8d87171603a48db803701f635dcada818b03e6063c5538295280a29dc6de9365083606fa8dbc50d0a2600cc8db4dc39b86361a905c1ef102d370e2888513050636d46dc8dc31aee00ccada81ed050e36da6e1c5110a260a0c6da8db91b8636bc14393c103ca36da6e1c0251b72144428982831b6a14346e182a31b6e0a3414793c11b3e371401b80fb062651ca6e1d34f1b7e0a1c9e081ef1b6d06fe012934f1b7e075c0208063105220ac43088a7037e4c8431d85f71b860f7c972920aa80b1444287850d2786489c8de881b0cfa1b0c116534f83ae0104286934f10c620bc0318413083a489c6de53c1851a0a3c6cf97831b894e16bc18166a6cf062c55353338c7e519a993c6270e521a2a990c23b2f0d04d62868513026a5fda4cbc41d132d4c6e288850d0c521ea43b152f78f4a1d82972c5110a1e189ca08529d8d361bf2943c3a11011497601f8062a447543c331520b88d237028dbc12f01f546962a19680a34717342445193892643a6aa18863108202da856c41b08c6287c3418a80a103084c786502b8422085c8bf8eb0a0075dc4ae282152091400647088e310c220d49a7800101493f5e31b87b89f1318bca184f6d9526282cbbd8aaa9e832a4cbbd8b988ba714342e940c38032007406145658aca4bda79fc67911913b0602d8d009d6b5dec6714eb380b62dea739c58500f64a2a730c5590fd212ca230c4611e3e453423291549c7f106cbe14d478bba153425685bc88c311848b184631e55118623084691e452a6e54d8d4698cf3bec6338efe9c630e94b7083aa9a97114c656c5d10911319e2308ef897cb3ea4729811b20992e2e2da85a302cd2a7e641850493d7468c1d249dd868654e24e4c77b0eee0eb21a1c345068527063bf919293770b149d349b7948e095c55449a982a6502a4d2d20b1499135e27185cb26f5114626b83d107aa1142498c185127d2496494893104ae24924d0c41d07c124261c08908839f15740e7499f96ba5d024cbc02929b52656014950c93230dcc990456d8ada4c9a4c7c0252ac92636112959c931715d4b5b4989812650321f6c7832e6906260c483ec930b170c7a049438a26250a4c0c01d2811246e10b891a91df089c477497f8b86274a4bec7772d7925de34d97ee92eb00cca3041eb83d656623afc73f0ebd24fe1ea893e924f04544934973abb201724b8d5dd00b912be2d884ae92df00cc972496d84525dd204cc0992dfd25ae2e6922292cf570c02e4965a6660172370c2ff0c16477a099c6e1026525862d397a492b30b845c549558ade5e724a9c1032c4925360ab965292871544b06493f97ca017249dc56b2ec524be2b7931292570bbcbd5492780e25732491c3812b011b5ea3681d100a61b5a490c6030c1a1de4338891fb0061d9248ec7cb26cd0ff62e885cf07f9246e119808f2af914ae2e6852a9187230c48d81e103be38fa48dc8c31c6e078c80048c383aa075c0ec8e6c8dc71814be945e589822a7a2ead0ad1fae0a24874449f9ce638c41448e60893b27ac4f944979d6a3b041458eb2892b08ec11c8f8c8843108481582411e7d108611d82391f1105460a887008807098c92e81ba87b7104c20843cd8d321f5a0b7c0b106fa05ba02ec05d250e274a02ec05d00b6259c0c0893881570604553407d8dce0dfc3ec405d9272064c4e9893903021754201805d12ce02ac4bb89c11372132403e89910dbe247ca5d89bf01621ddcb8993ed13120db41ed40ab880601744b3807d1382170c26083cd015617ac46488b52c6e25c2055c40300ba0f3405589670eee270426094bb2e264fb41b68983131602c436f83db893e58c21e6c0ab138213042e1896700fa264c93d899f0bd6232406594bb12fe5c4c0589791193502ae4e084c112ce02ac4ee891f12fd02ae4e084c10b86259c05585eb119222d4b1b89848157185430486130c1e2704260892e80bb24e42ea840300fa2704a7789a91256127402e8959125a248c4b4405d938201f420185d5127253bc4d4892b093a0644493892d29de) (ReplayFast.packedGroup 6 0x1fd43bb85df0cfe1ea447c890d0a2209f400b810527f5601606183a529654e8e31e93a2b00708bc00457f985b62beabfac2db15e9090e058824302dd030e1ea80c294a31834bfa4a3b94a20dc451d57f78d0a30eabfac6110df94ca6171932928d55fbe36386770e715fb607f92b4afa71b2439957c39a8e157a356c4590d595efe3588a38af5b101c38157ab8d62358292ac1c324a95e9677a83c91e255e762db85b9069d5e563da87750ec957ee32187baa96752ccafd578fa86a4f32bc3d0cb1f860a1c14b91ff22595e06185877b29255dd62d385b709095dc61d194b324954abe33b961f255e23da3b3c0b10ecd5ace35f96b29faf18b47eb576d80a20332baac4bb00b952463bb87f2a51b0dec2b783b929224a327bfc3950dba3dfaa48c58f29214b8e0a2838925c659caae2c6812b8955e604c8342a8af0b2416594569ab70b0c16094568dbf55e46ad86df18c155e636e95789a8f01442a685bd1a8e5d52bb3d76d0b795d8e2f0828104fa49243a497acae8300cc4094ad5899653d2569cad505da0b6c5694ad597660b7c56a573588ca319a79bc22f04663cda56dc92b05da0bac56d532d8ade4cb2b8bc92b15f11f5602e85dd0fa95bfe2d48352a817181cbfa4287adfe0a1ca0556ffa12e0a4c7d756e19e520a44777568190fe5a02a4ec0410c7e5272b62c5470a921952b5ec0292fd9388e1ea8e22ad6f085410e90549b23364482e821d1dc95ad6b5a902104623fd2b5ac22f046e41a2b53c84110ed50561e983d50966017277fd415043a087c77f54159dea0884863505b8d4e1c0a820d1e3283212d279ed197035d15962e285649607003cb244b0196062c02771c7350c861ce2711c3d3208201725b5c65b28290abe5b582af16aa0e2c5cd4e1b9c363c4410a905a9c3708741098ee29c2b386c0ec81d71c29386e70481e31d9936ee6dd8f3d03c6386a6ddc1d903ae388a6c8c21504263c4a6c4cd911b7608746c44d91842a084c6c85081ad4e5ad410a9080ad6b5a9c82b821d1dc15a9e10f8221042e3b5a7f4c2391fd1412e3bf802104f21d2a820c4e7096940de019921c96d70abc5b54fa7806656348f487b49f3700cc0f381aa9f333e647cd904b052240da7cccf991f4e0a248204f99852e0a2c7cc56819f4a088475856539dc6088483d564f852e3c0ab26c2171e5121fe10a82171d7d082610482070c0a21fab22d25324a206cab21d815257558c6b21960d059a47c4b1856438ef61ed43dd91f10a965c5ab18c77b261a0b528f9c69b0e3647cab12c7c3028a0e3497193b6a4a718143039252ac33413410a8f02ac1b07a491055f3842a3b0a344c62d0d1157c60a68350abdb4a942e08aa6abd31f1439f87f2abc71944ab64be78c1a2f9aaf0ca27099e287aaeec03723de181c0d855db8eee1fb2aecd27b0635575e2e6857b257514be1fc852ea18b1f241aa41578416506410481570b79267e86283b321a10d3619a834d2d4d13565ae899f09aa0e0c1c78b6889ab13545af55cd8412253410555c9abea05f2483c14506e6241c1dc55c78a9e1a8c96b55c590025004c0587baab870c3c9e387b4ab4b171c99b92d4a76315cc45792d92762108a4d4c3a1135155ce02284ab01a2031a383c7072ae5568e311802d07bd031e04980c68ca701843299528ab3320ac41a809e848b077412294eb804a53aaac0d4310f65559631584350abe1a1caa3c57b07f54f8e9f195a2aa63173497f550d8af6157aa7ec5cd266953de2c18442a9b707a4a9554cd8c6608ac8bf524f842e08cc927891aa99716dc2d394fca97757b484a5473a21251cc84b54b38f8a1f1c957934ca8e70cb482e53ebaf064faaa36c1c305a95186bc086cca8a7194416b54438af6510a061c3d300ba259c06186f30975510ea21875b0f6550362a5940d2619510e31586292575507e0088080a823010c31f82392a61503631487baa8170a247e14b6d976a09b45de4b5796da0dc45ab54098aee0faa560c64d08212afe5608371157d5016a3d87b8a127537c84953f1a7a640529f5c81b0c6e52329e0c037102d4d3e1be837116dd49f693e86d2a667144cbb3531b8f860dd41dc928f27e2227a114c229240d4b9609b8084912f08ec44b51eb848209926e2c2211bc12f4e11d8bd29b831c2c34a84690d6d36fe2d8850d0b464f0c91384310911143e288850f0d4218cc30b4dbd83b24cca2fec043033a218440885fd28cd36de0f297f89b6b0764b8393329b3f08946cf42a5846e0a926d7c0150e01367e19a94d49b3b1444287941e9b0f1a6c9c04d7791d220ca66cc61b0d6d2ffe0bb92fa97f31c7ca8148db8c7a18740f0878b11b52fde0f3956c97af0ef48f54bd58bf6542a5e9c1d50546225e32081ba8dd31a640df870f0c7a21bc44b86e8932b144428686291b3922ae41c81bf846a551a09ac8ab28f622ac01985b10a22143428985a31b7e26546de8d8715ae37140df813503da367c40985171b82122c2348bd503b20a446d78db5056a0a020dfc1bf15ae37146df8db70f1607842a1854f0f72361c4ca8dbd0b62168c3198dc1091608842348bd7034a2ffa0dfc1bf11562b5c6e28db7006606c40f392e5051636d256bc5110a1a49824fac03303da53324cac50d244e22ac21993c3037e16c42d18489045646f2455c1bf0b62144428685a31aee2b5c6db88ab0232)))) (q (q (ReplayFast.packedGroup 6 0xba6174850b0a1233140ca87890e0a0abc88483af285a0c14865818d03223d1c0e9950930ea1a043a6857b224248ac8898a932d7e051430f83cf1202244465a87c3034222ec2b293b72606214442c876f0ee2224448c881d079a0cc22b2cb210aca2cca480cd5f07b234aa284c19505d20abc5cc8cc7028a0634c4285092b2a35b4629885110b21f0c448891930850ba60ca850b05d206444804b6d83b2075cc3891209203030c0c68b6d120213f4a568681061e5714a72857b2e222a9c8898a8707b22a4aa56c0851d0627cc543805f1449240606187770de62404b5487c50f8e0db41df98771e8e1a04ae193cf29ca15ec9754f47810a3a0c0ef8a2496db1ddc94f942d0cfe160c7a383bf22425feca569015212e07645b64b91b08a2e42174c19505d10e6e52180b115210ba60c68593310a331c1cd82e91ad50e6e1cd910903220e2452342e99d5a0ba2bb4cead2ed162365be8b6907562d4c1c5910894cb5b3cbbd8a64b1172c347568b1493db27dc75689ec998f32dc7568cc69d6b5b3c75a5885b10a2c92284d77b1a8632dc2848b24a7e308bc119823527e1622635086ab012e083a55ac4d515696186555977b1525142e285818f2f57062c5564cc5832a164a285c50b19892b2636997bf224d0ba6643838505d261da562cac715920f6456251d397060f645c94cc5998a12440c98b98998b474c248819316725eac6358cc4ad7f5afc66051d38922064c68044ffa3a613fc88d5789a24e5c448894bc186ea280258cca0314fe2bfe1c68a608dbb021474186dd13d12b465688aff14020dd45094aff8dba2b0a568caff17825e241c0805f15a12bfe36e8b19071a2bfa65dd8611681328e6518ceb06e632ea651c381071a328a4bace8312ea4052454c6ab1151621e02289f4af7f35a4bdf8d4091571b4c10886d10c664174a81808d115644aa916d22d037d2b2e5928acb310b3ab459b58838c365f6abd9c3ab2f6548063039200b1031aa43e7579384225e4ab6bc6072dad60562be91bd302a5fa2a12c39511821b9ca12587f96761ac45955451a8a22cf2c3ecd050d6233a2c3dc4291d1961dec3d83bf30ed61ee86583c12181240e1c98902b0f310ec89657b3855e4422678c41f02391b7650d805f14dd1b6e67886dd0db630b2678d7b319e161de1e49108b043112cc10587590022b82632c38b07223192948c77f04ee4a42c39c801079561c6a3d8e82b0db308c1b88c64a8db1e14a36583b8eda0404c364a0d93fe095c5064b9ba86660ec5cd55c98bc25722c37cd3f04ae310ac36c37705594fc689593f11ee119deb0f867702661fcac35c1e90e6528f602e80bd1c4625ca51dca3d1475308e1b78377184561a652382531449609e39280d695e311a48934aef95de0f645784ab5874a4422527ca4f15694f269e48442ac13094cb04538382de02c49c18854b04351641a8530b84424c2a158c39305611cbe3fa872e92c31b244b0581d84b629ea5f4c5b117d1294e1778a52a94b5054a524adb87622b6a383c61b0e0d268630f89a0839f15440e754f383ba53caad1c4692b45361e38e8d86a81b1574a064989819e26224c0c015130112be2d584ae82671bbc37586f300ba185a057c0af02655ff6176981cadef1834b7b56ab873e5aaabe2c7f52ff91cbea0a872e921b1fd4486572186ce5c825f4c5a517d1553e0e9954e94ab046452a54538bbe609a48ac9153041147e31b851ea3b3023c8ec4b0b8c5e5f12568cb0b06e62b428cdd19b0f0a514a9c1c8b7270528f61b78377147941968de9064b0cf054c3e493012bea5c4a90bc4f3242d090e2b58242a77717743c293baa707113c9c15837b06e2322957c3a3255d5d561e983d52ea9619697f859eb0c72cdc5cb8c6b198d30661f284868a5f3064297586198d6334ac2fc11503820b4a8cdc44b2336185ac2ec37f13fd4d3e9a78b58b0b701742739414980315ec3ad8c00ae5f13ccb975837b06e19e2c2cc0ff05da49ca9c1c4bf2705615e1bf8b58b0ab325c9b58cc896cf2d9c1bd837716b5614612b8b54af57095c62a51adaf5628e26abcd5718b14656aff91948ae316048d684e907ca14a43ac87a10ae26142be1c1530bc25f0a072c0e50d45614e37995b0af871decbe144b180a212c406358518a1a25ac2e696e388965b8a9bfc77925ae112c9bf48cf8982233ca4b560f8dce3152ac9c77b0af60c24ac9530f85da4a3e94783b90a7e14d498748cf919e17aa079c0f32c1d613e01d8444b09b075c80a584b896a017237ac4ed0de9612693486ceb08f0bb4566584587b2444ac21c331046a1f5aa62c585298961061bf837516a160fe19a833705a160f63bc87752cc960ee1bf838116a92d3e1bf8b4e976b0b6c1758bb4b073093c52358318cce526c03355098612500248ac37f306101f61bf86e700fa2454a8457c3af864c02c1bc2412f692d3e1d8837b2ab22d3ab84c77b2e1160d68f282d2a51b0b8c94658338ef6042caab5391aa76121c24483e72721293e12b8a4eb0630dd4611582f908202ca5b3cb6706fe2d3ac14c6832e494e5e22784c1272d609637993089563292c5078ab10ff617c40648aa101623dc2a9dc6cb2a75096e12d8ab0b01744241da90ca946f292c1278a368ecf131c3b355b78f060e8cadb538ba7164b123f8c80f0fe14e2e1d0855d27154fee185805d0b0e) (q (ReplayFast.packedGroup 6 0x622a284c4ff05d202b40c2818f0b9605346f28de7075e1f242de83cd01b60b962e582e4899b03244808f7087230eb4884879116be2d4c1c88b7c879b1f241e643f5a79a1a144be845d0036475a1e6c7ef2736128c2a485f4875f0ec41d6910907072d3c4858b6685cb52544e492dc81b70ec418c943d219502b60568181155902b617480ad07ea036a126c5692685092690f88d881b7036c126824905ca27241d7950715c20c24a8493d90af6432c9fb9113168e0bb41c143af879a0ebc865818b05da2b621d7c3af17c5130e23284632f110f365e483af2196062c1788b1285cb09249268b99049a036c1e6856509860b94865818b05da6212172c36d05b20aec80a823b05470ee4bda889884932e6412680db0e0a0eb417289c9125a1bcc15184cd0d024e64890850921964a7c3dd857b24565fd488982e3049114263c4824d06da0b642848c43190e49c469a450985b209341b68509077222640658c55049e2fbcc008c028a130b6412683ad06da37946f382110a124fc482e95790b9e05841dc8fc31132032c2cd8c8f01e22bd22cdd8011aa514260e986d92e3a09941dc88751132239445a93db0ccd13365da90cb03160c52151c3ad125a1bcc4e489671bca379c6188c7519de02c47b8884727a64054117905d067e478c1009097019a0a8c02680512196157c3d581a52f5d0b965cc80db0a120f3426690cb05c60b940c58b36899b036c0c5831887eb0ba4056819101b50926643971b1901036e0a68de51bce09240cd824d1416036c1d6810b30c22724185858727b260d4b8c977281b7282c06d8f7101921bcc49698608493282c124924d072e44241e583050aca0e542614249941606341fa9109079613341878248899b14241c784c398863ab462943f5831a0db41fa98768933089c91843f594ae0b7c4f94249a95a19fc2c182491ee258d40648db9289d036e52380b130c22a74379892c815b2ab41748f130322245450084991d5a02b426680d32236118c23284c32226449c06d86312a0e0fd41fc85cf0af652f2266d24d122a3dc426682390466090480a905d24aa44aa266c18b122a30c46298ae906121dc2056caad0322280424c8ead122a0ba41268f13075a02b4069911b08c6119488991270c62130c06d89c92b5d130e6288c530e321334bfb9120893361bc67143f78956472a06dc3cd04ae359a056c2e90f92064448a8ac91e2608446f28f710116062c24c823927e20904056901520ba44ac9b0833f26921fa4006806b212e3a0c06b81a1004a4b742708e930b9e05841fb88371f86444c06d83cf1031126648a836d18a2310c6188c1715d23ab408182e318a649cc86583b9279a166c0a08899113a1b6445a92d9093236dc80a449985c6022c0e98043107e312c26193db093230ec2998685024653ac890483f92f225ec2479379016e30ec41f973701de2062500cb9516aa095c5bc491597c22f2467e825518610e0e6718cf907b2336a126d109049a0e0c9268b9b2db50e0eb6f9559079a5ec4681424d96aa2de45cd8377249a2d82124d27b049a44241e58305049109366f28de706da0e5cc3b96af202a08e40ea8bac84930e0c126824918150e0e5aa96a518ad0ba6174818505d206041c1450baa2a40521c1c50b05d20e0c48a83830306340c5348c3087070e0c0c181131ee205fca788a77148e08e450089f2922b245450c4a69994a0e2c50cc1772211280680a82bb0ee30bb4865450b85d21dc40c1850a8ee31dc4174818314ee28040bb9109184661b460b4a019402060c53b983930d23dc438286832242291ca8a93f10482405482e912b1b5e4d82500ca93148e2a1c50084fd291e2a72500cf710de644ac123824b20ba405435584bb081a5b1a4f6c23b2029211e63a8c312ade211c5e449e58f3244824dbd11315e23c4a3b8c2e9030a1dc24bac6a9299123fe6878d1b099a34d23b8c2e903021dc21c1c18307050e9e2668a9287070e9c8848915070631946184771830626dc53b450b8746442453b8a6906e2291a1c1cccb19320e0c62b42e98a160ba43b885cb031e064c4518ab511fe25d44f68a01169a02147418ad1221227946358a6300be28624f2c8bb13c928063b88ab511fe25d450089ec94cf03fc75682fb2dda2a6a500c3ab2212328c1c0837d1d5a317a4f6c5cb1146064c0c789ed169a1b724f6c193031e622c07f976914f525d62e58193031e228cc4683ab221227b4271897493db4dec5ab89e314024bf450948ff956a1dc42e588a30326063c38285f101923dc4480897513da2d340428e8311fe29940588a67260e2882532ca4100be28524f6c9ed14ca2ac24bac9e312ea2d340428e83140a017c4fd497581923dc44f18a071412283c5008a0513fe0bec1b890cb22120ee415d8899202a22d412593da9203280c51f80b114e522ee3bd83af21964a7c0ef81d512e91dc63b8818b117624046808ab52d9a44245828cb7160e2ccc5de950715c232bc2bd922b308a3302582cb052a0e2b842bd922b2226350469483d91ab92d1e59297a716412c166358ad9960a2b62599c2f7075e432a480cb8516f22ad45aa8253168e541c1848ae128022e042bd93f7172122ee3b8818b1732331c1e698851d6a618a3b8cf6d2f66066c9cc986914ed15966a18ead1ad914266438ead19290f366718ead19fd0ebe15d8b6d2029) (ReplayFast.packedGroup 6 0x5262266c02d08c6501c05342e9805a5d3c1ef428587ae02d42098f131d0607ec89384cd1b221b44382828505d21112266cf13016a104c74181fb224e00b426685652242078c30f859b106e3a4c04e8f71000a0234031905d1062089c8f188c52a8a44aa2cdc1e311ca20b4aa2806324ba44ac0208f71259640522b2cf13016a104c26681fb224e00b439488aa899b104c0fd9127005a0f5c88d844508c6029c41b88332406487c1ef85f904b6417436882e98d06208a12dc08d2a1607f480a82330c9207a417f8f7083f700b41108469115a568a05ac1fb016a3c4c17484cd0066096c27fc2112439096e019870504b6446c394871f224244ac27f8833241a487c43b85651ee201142cd85f581a202022cdc1d303ce27b413245658c6647f4120905d04ca089c0e981ae89ff18f4019802d1d263dc402280d10102074c0f3901504760274a88826484b700b412d84ff106e20cc901921f0aca448430f841907bd159638d96692256142682e808d037d13361748f13016a02b42f186d120ba364428484cd22351426046802d09fe0fd44199121243e03740df912a89ff096c05342e99e2602d4174911b09fe035438291270c46088401680ad0bc613f42848f711d2620ec4128dc122561c8c378912117ee142a284c033008a53040f8808089ff0ba488d80b5015a178c266c0d50a09130e0f3955481bb190c06e42e99e26449c2348221005a02d405388372406568c20c947b22410b0e11c80b681bb07c446840b583f60b0c88d8e831e2602d489380dd0e0a0a16394871f2242129489540dd9e263a0c16180b5224e446c01280ad0bc613ec24786d120ba3644046809d1066487c41e81bf225612ac7b8803f046602da05ac3cf2236009405685e30442188c23480a7106e20cc41d9203105a487c41e882527ca0f8c6e09121285644ac4648723019613ec24784ab1ee200fc045891b016a02dc82e8239047a405488481eb050a432c84b81df0342263c40880dd26610b0e1618f131d0602b425e80d7032206040c582e903f61c1425e841b08c633545bf8b1b00b633746898c7f0986133489081e32f725f5a266c9a70e361a04b5c8bd11a2e22ec1c0910889871cd45f9952b309a2f42174c1911e2607ec20d846319aa30e412b8d1085873c4c74180ad0bc637946f382c305d2446c28287290e3e1c14890912b03c6547482e84a522265c4431885cf266e52c40b3814d311112960f1951d20ba1a8420e861f2a8a239c41794ff1ee2089c8ef42e99e2638fc0fd42c18582133c54442c39e263a0c89382e9223607ec0568e830586088401283d708d2188c54080a70f3220ec89088250e46370489542e99e26449c23282e915010fd620c83f488b70844ac64459814e483c38443f588c6187ca9143af8c3611a4ba5434584221b4a174c41b03f50b0e2f1850522361194160ca9509a22a0212dc46508c6449c9fe911284930924419412588ca11a488d80db8866444a056c0ad032602b40c780db0b960ba409288a3010a3a0c0a6825b270a48ac2e3911313e2287c1ec8a1c84b737946f381d703be078c80a90cb2242566c324862d05820b0c346858123c9049612d81950249096e0c785cb029a096c82e83f5075e0d140428e831bca379c93497772d3a44843cc81e314390ebe0c785cb079a0ebc26e818501923dc41198a14875f0f34ba48085075e3a0a1fac25b04590f361d89608875f289c12b8a6484b7063c12d8345032a1b721a2c5cb032a13740c284cc84b7063cba4825b010a3a0c515825314c9096e2e5814d1bca379c26e81852af2283488483910702293a06dc0ad05d2036c12d41fba456444a06dc1850b96036c0fd8195099a2fd427185f50a8e4e341a286330da90d16a5490410e6907ee06d85cb1146063c0a68de51bce07ec8ce81672d6251fa0fdc0db030a41746c88a2f27e227f45188b4d1d5a28da06dc0db030a065426684e3292a0f3206dc5cb114606140a68de51bce036cc058345075e2d340fd86c72c9644b4ad2843a83f744240c285cb029a0c846f28de7224e0fd42f784e301923dc411e81fb00ba053410080990b7a1f2c1a481a3034a47b48cd43f5969a486449f97ef1dc61d8448e9820868b17c41c840db876208442e588a3030a074c6f28de7068a1b1c36083f520ba036c1d68b4d079a17bc271871f0e52515c064912b22424054c0b8f70879b48641e640db831e493406187c925ea29d4a4a80da87eb172c4518de51bce55e42718f132432446c2618a98868b37946f3834504590f363b09878868b172c0a683450402080cabc87d509c64864a4a85f52fde1cd477185490ec24f8a0fdd05d042207ec43581e503de07b442f90152242237474143918f925c02172c2ef308d096e056819505d202b40c2818f0b960b9426e80c91ee22404ba48a0d07224934a838a6704b50e460c285cb09ba03247b88901141a063cba4814d1bca379c1d787c90b7a02641a983f514aa096a172c2e9015a0b941c884ff124a06140c785cb029a37946f385650b0252543bd83090f6e1eec3148671079a3dc425296fc879b18a40a68de51bce5bf40a68de708b2116c5f4912b2eee0904893870b18650e469268185031e5d245278a0d05da58ac865830930390b9627f82e9015a06140c785cb029a37946f3850907221f242de83cd05ca1596501981d14aa))) (q (ReplayFast.packedGroup 6 0x8440d781e7202a074c0568f1308fa444c016845f07963dc404585f5aa8611eeb83809e8797036c0c382110d31061e06d80b3006602b4789847d222600b422f83cb22561c7c06e91210c3e11ec82e808d014a0ba441b841310be130c80a8dbd1ee20344255939f0a06061c97d447b81660f2c89580dd2242036c3198033015a3c4c23e9113005a089cab981af1ee2079c7498db520290f2e06d8633016600cc0568f1308fa444c016847f08ee117c6f28de708b241743509669044e44840d7870f03a6079c0f69015079608ec1a1820d0112545a22cc08d245a029206dc0b3015a117c89384a522421c5430d80db22363c4c11084592256130c80a81d90c7e54541378f7120ba01140678d4b018d116630d870708b223c400181fba41a028a06dd127094a448430d8715016602b422f8f130442036c89584c3202a076431f826f20ba55cca8a8f7081b7449c05680b3094a3c4c06d822122421c5422f870711e22094906887903f640540ec823b04c907ee01980ad08be079c23d8f710116028a06dc0b303f6036a252d47b016511ee02285f481bb10fc06e426f8d2e08bca23965484b71c5c11c951304ca09bca8740b3815a117c741847b0166084412d911b1e26364435084a52242078c20f850923be3dc2284c02501165664a7f44a59d0611ec05982111b22129480a8713015a3c4c012845f2642217441a809f011248c2252c6a10c6607a479e425b842202b422f847d22263c4c6c880290d42096c895871f23c63dc401f808b013e20dc4199203107a4f9489087710c86405411c8285816e123c37e425b8d4202b4789847d222612948908729257d02ce23d8e83015a117c059911b1e260094053883710664834472882d243e21dc284825b2242078c20f87190cce09a4a7d828500ce0bec0208f71219640542fdc1e52a55096e056847b1d0602cc789802508be029c41b885f1066487c284874f20ba096c2fd8771202a01040eb822f03791dc638d86430d36536c0f48e8723661bf23a7c47b015a3a0c0598f13004a117c0538833243e142438d88ee8a133c4c89585092256446c11393771ee2035c56f8493146517f60de822f20b902ce056845f08fa444c7898029014e20dc419920d10be480c416921f10ee4f9489085fd202a01040eb9321225602cc82e825b045e17ec0de45fd9e2611f4889845f0c9207a4993841307be17e412d882320b911ee74180ad08be449c78980250442029c41b883310764834472885f240620b490f882510ee17f482e847b2236121c38b950f0e9e448430d81e32a951d3e7898221004a02b422f80a710762094419883711ca217c901882d241a21dc90f85fd20ba11ec88d87172a1e00ec3a790150082075caa6930b00c20b8c90590ca8e9f07a440d45fd84421a5c12d91210e2a336223dc45f04421d3c8958de51bce02cc89087150c36078c9f2950f04ca09a4889866308ea11ec2fe901528ce08dc7b889dd221117f62fe8f71131e08f417d91091b6e432a2fec64f0d4e12aca9c93d3249a1c0a059c83d004a1c8c32183f71ee200fc0458771202a075c11c81b90bfa018413080b302020504171837924e51dc6321862d269207a48d9868a8e9f598499087070c46188480a9121222644b40f4803b2c910f2ec0583cb17e91c4e4bb912a8d334ddc6c844a58e1e1292330c6232e851876218922a81bb1c8c06e45e5809e031a2cdc6f3151d1596014861f24ba526caa2419f8bca2a52092c22f0c7e19944629654816b19240f482fe815b3c4c05a8413015a444c092819f086600d4a76911b22424f2c82e808d0e3219846c8951922561264132887510e2239490f81fd0bf217ec3324499846608bc7b8901503ce54aa0cfc0ad2226049401d93cb1b223c4c05a8125015a444c318803b279641740468e830cc20ff401283d10826067c88d84312242027441b882d0b36018c30e803d225a1ef490a419f824a3a0c056911300764f0c3308f13016a15e431883fd004a0f4420984bd033e159447391210892126438c8409106e199c90a882d0f7a53ecb9988130082432c0f290148cc3074c40945659d063c4c05691130076009409280b50826126441b882d29f6010440981e92029126604e8089011a126482e419f804a067a142c0251d265ba492e4125815a444c05a8f13224e0a1421994ed024a446c89087130e722a5403c881a850b449c056911307a202d42098f131d06009401d863927860ff411082851ee2159488d84312242078c38a861b293a405402792152c5a024c11691bc8acb3a0c78980b5015a444c8938221050a3dc431c803b07fa4f0c01283d1082611940538837105a06c48de81d3045a53ec049803d2c5a4852142c0ad222618e401d8f13004a02d42098e93106e20b4a7f81d30361067e906882f013a001403140ad816a3c4c142803303f6449c27f80b5050a104c78981fb224e1dc421f91210c3e12f401683cf015a178c3c8905d033e023417485c30f323dc4068856522561c3c11a86990c7a06fc374886b11ca480c8f395450cc20f843b781e10e9e51923ccc08d005a3a4c41b883310be487c6de81bf202a130c895479180664f2a3b8cf1322361dc41088d912b1a1b44890873707ea478c0458f708ee3118c01684cd014e17e430f88332242487cb34825b20b907ee20981fa8dbb022c1fa45658e3e) (q (ReplayFast.packedGroup 6 0x27645458a7b152e27dc5078bbd88d62a9a4f1c2ef053a248c69e875521f527660c28923031e178c54c8ead13b2278a5cac7611d5a304487d4937828a4a12057c195015d21169fb92b10f6902be0c980ae8d6737cc6ff84691b2d02be05785c5831e27e2235c5730b8902be5ca8491157629f414e8845292a138c2e588a302be12f40c2892306ae02bc1b38bbc815f2f4455395ad2d5a0f5c0118a39126e24d45088aa305da0a8c1c080ff089e0ee495a98591132226c3b785910282032c45988fb08d61acc0574bd197a228425f7ce8f1c3211a47514b9592462a62422c193172a2ada2e2c5c501e20f64422934285470bb41c082a2972b06540c2818f1246178c1ab8193172a5d82491c18f12452e463bd810b06160b4a491c193032a29f449188d32e92248c0c28b91177b28446358a6a9723234c5f7492393f206145c8835712462ef455b4923853a493462887610876248a5c8c18506ae2e4455b4c518b9231440af87cb2811314614e85db243215dc0ad815f0ba611d4adf4923863250f487d47958f2a248a625cc0316790cc63e18330986f0a446e54c3187026102611cd0b19522dec9b58c7a979f0bd467949e9979e27a2605c3f1162d2be616f8c709117222c57c4bcf85ea29ea5e0d1f7041a122c30293d48db71b6c61b4bb9968a2f3c5dc4bb5aec229ea14ec193078e0a7453e4923924636c463e4b53871a2d4a57fc87704c1280e57f8a029247248caad8b5e93b34be455349d786e22d6a40fc3811781200e305860d0f9d0a760c7818505390dae108836a853b2ed4b81963b10060d5c4eb89d9173e35c407f87f71ae60e0463582ed30b22f441dc92b50b3a05040a18d611132226c44e85350ede1dcc94780cb11064b6409180e901de23ec96a800b807e1d34005881f04e60a72601cb2b1d5a2b3a5decbbd14212ed64018bb503262fbe1b38bef14712fce0788c4e97df09745594bb5830a2ed40c9835702be4b543a68be116124e4c5674bb5830a0d5c5da819317c329acb678a10976b1e245848acf28a24e4a5c0c71d2829200e0c9880296a70e2c5a948039702200c53e4b81976a1ffc5c04bd187020bb407898590b3a4a3a5e4c24f16b12ef64fc96cf14d52ed60c781850ff6064c1ab8b9593f22e4617d8a11157603fcb764b8183262ada5bfc41f083a43625b6c4130d192cce04a80cc92f325e45994b67844e4dda5b0c69b246d2d563018b54833f067c5544b579562338a5aac60b0da92ac655884cb0982335a4d0c02913412d3e2a3855929f12d1e68e8d251a7e12fc6a74b3781c609f2599d1151cf6107488548ff9a1a23fa58dcec71e1638444cb8f06960f00cc0d84b05842a3c2257ac17707592bc62e8918a95d315ec3ac87b295bf0f4c1ea984a95b3004413e4ad19d6e3c1c28b8f1095933adc1448ee8956b12cc730840b28392ac666d84bf19dd1c4e97a8712953b059c0a3819a887f10fc98c4a9b83d218b44f8c9f12b352a560e581c90c0659aa547c17703992a260f4843f006659624f8c6492ace01544f84a73806601240fd969701012996108820a8d7b1c8c53246b98d7217e435e4a698aba5f42446c23b111a4c82533c41d2f724f92532c64307ed012e023804a949f08e492f8dbc946f00ccb244a338082620a518d58f105528be02094fa835706b40d58605232d28662bd8583244d219e2d38866941b169c9d74a018b524f7a4fecc2b036e31ba4f9c5832f3e4a2cbd649f180a648424f6c5d12e9927762c18084939300549268700934f18b41dd497b81924bec99a497992f2443420f8e7892f3106420d8e7c92ef24ac56d82f1162924fe2c38314924b24b4bc7491f8a1a543248ac6a72771242e8d68d3c85d311a417441398c7e198a095c1390256157a478c7a70abd234639188ac917748aca7e9226915b51ec06b48ab8eb2499a423d729063120fe306864b2f410f3651383cd14f120c64c089ef041d208e49087b4903317849c4410d821a05f20bdc09302f60332246c3ed09192046379805d0dde1bac2ef813325ea4b2428898108fdf03249ce95388fd31fa47a2822f1e711fa61198fe88f330c249d541fb8066567a053d1ed05a5028e04581fa8007028c00180a68f231dec18a47718a9e16cc3f5474f8f921f1c964934d03860e92389c65528391c26809900b0a2e3e42383c7b5279a1ddc3e2891e8d33020404285872e8d17f642f84a48beb076471c456582ee066a252c23b2a7d126620983f8890310742b241fb804a17d20c3c03f016d036e2e892fe8167477438440ad815a117c6f28de70166036c0c3911b03f600cc31984a522421c6424c8211035e074c0f381ed202a17f4889848108f236448f18f711b7a08e4430887104ce602c1a192068bfb18fc38c861f0832199447088e310c2229c6de83df1ee200048f185fc8933061c88d84a522421c640fd80db016602b422f8f130d32417424c808d014620cc906921f10ee236413281d303b2078480a90cb009256246db82b528e51a663198033044e478c0d78f7103ce142a23dc21112ed07ee06d80b303f60f2e108903683f744ac056845f07964174789808d03f606fa1e5c0db0f2202ca0fdc1fb10d9061e06d80b3015a117c23e91131e2600b40198633030e08446c8958d035e44840f39015079644ac8f18f71011611ec6de43cb8166036c3198033030e) (ReplayFast.packedGroup 6 0x4b641264d0f85b64c12673c7c306b24a8263bcf7910864a2245fc5910b1e0cba3edc8bf233e1f6a0b5c401098a15ac07f816b29e910b663b8c8683b710b421b855e8273076c09c4cd99eb23da43c58f6e994b3294b688b7899af54148b8871922c9321e8ad87110e2e45a263bc70f0e3245825abcc7716ad30665b9805b19cd2e761098eb10a2e3b6a5cbc455091110568de9752868f0d1c20a4b87a37a590a5b1c05f10992c0e27997d28a5317342944afd8eb22472554c011003e038405343a787a24b0402e40c183220302160c2c1150e0e9c5544ad98ce2598a4f1c67103e523f63bc95fa85d3188c174489383e6206a143d787050e23f2337c57d103652f4b2497e8818306540608b028cb35bbc8f643918af661d2060c0c115590da61cb95f081832b6455b893925de03fc2b783691576030453592a5028a32d41c687c30b86170442188c910ae2a6455385ed112615ec25e9183252a2a3402f84d11456321c55940c187224bbc07f8369157603041cb80c51a262a6455996411a1e23221b4c93907220da457e927b0cde503c5598a6b0cb22a344f18aa69607060c5084afd818257f21c8c19514ba2ab40c18a1125de496c5568a5d01822bf43fc839106d2060c93d88ab04fe4bbc2b782df160642441368b6f184a0e3c62d4b0382020b7c865969f02410e4652e8afd030649ec508839114d5262e4c5935895fb2adc56cc18307312b3602d8b6493171b24500494d8c1a19c43bc96f4915322a4107474784fe54043a387b6925f19c46be48fdad3e3eea444d7950f751f561498fe6869f01c4b3d427b8896384c010834f04f6608232cd7cd14d516a62758c188b2728dc46143bf8b0633621c2cd6f30aa2e62182c5c30b8234f2154c0f1265906d602d8aac818303042c98191061e28aa060c1830b260c14060819107920efc52e8a6b14220b649de838510a6553c44481b50551164e0c18d1d032206541cccaad00b628421c9c5c315310e460a2838511f90d8e56c8afc863708b4581820e861b538484f43038b7216a4242430181c60a02060c1950181072e97a939a818306440608aac8393072c0e4860d1d2d0ac65cc8d411d5a35aa0dbd359006e3922060c1832cde06dc06083052ca2064455b8abb2e0a29320dbc0c106065972060d671036e0304b3780c503220ac2167d63f125d0ac62b782cf189a170c6a440c1836e046406095d8836f06dc0c68afa836f0c0418680c105b20ac41888aeb15ba06dc5a0430d831a2b3a180c0c124f60ac60c6831a836f06dc15842cf95764d7452e40c3803a00540079676818306540c18d2505b20c0418680c12cde016ca508ead28c605341b18d6f1a82325c1c9935901d20b3cc3b40c18602159c187839901821ff406194b32bca173c9cd860722fa0faa060c7c907320c341808567061e0d8c16c8cd707222e5c5b18b9d159a04042b795e5029a173c4c58b870182233496c92bd17d90e4666b85930ace0c042ef87c9029a14341b183990b9e25343ea95e505b2262c1c88b650eda2e7c5c484cf0b86538c93a86590e9a195c5c197850af201c499d8a1099af335c692c30f1a3b064455b4cd78f920e64180856706c6016c75695e5029a35044c5ccd723550b3e080898b25a20b3a68dc7252a6e5484aa94d0d8c5a557a5cac77b172921362b780ff109a490a4b9c56f01fe4b6c92146f592e6034c68645258a4a47fc68b813c8a530f9429486f509da1d649c84d17802e507a689c36330e5343e7bf8a4c9a1b183c30986fb282933f63a680e9280a04f263bcc7714dd336e55184c5151933663bc934087d715243be83ea99af1434a984b95972a0b52665c3ef2ea5331e33f97248cb3134432c9274940755dcacd8730903f207c50146db8e0a1b6a527c1d9149d25de0e98976904719c44114459842a116263fc54f18fd2d1e110902a8be702bc2f9488ba87a222a47fc8ff168d33160128e928903078c240417b809a05ea660c1152f451bd62c186f4996f02bc4074ae98eea2ba20fdc1e703f532be185970891571dd445541cf8aae073a651c1132f8532662a7937e8cd719ac9fd45718bb615c264ac3052c61323e2e19396990f0c3cae24c8183ba527263fc5432b0131f62aa95c698eb3e24bec4c6f8ef25bda636c5e130cd039699980e4919f170c4674c658c2a412a62fc5531a8d315e0ee94ea8dd308d43744c5183b25042490c92127f1300e36f8d571ae50cc61c5833097eb1574b9f87ec97d313146704909870224225a9c37516a5242644c890901964a6c2c8858f2ba12f862678b2a97a32a3402f8a2a977b158cab14b958a1a15ec8f249258fea53544924a978af61eca53dccfb230e5de446449e3828a1344a2249d98ba26192491c3a318d91b4e10a907c8aef3c0c11090f6815f0654057429d830a064c50840af832629f405781932ebd02be0c98a7d053a172c45180af02be16044918577245656fa2bbc29d0b96228c0c28193031e248c4fc8a9914222ef454640af815e064c36940af8b960a7405789230bb6143490c857702b6057c236860d0c221df43e287eb0b7a128c5f4800f2baa5e5a369cab7030a27643b0829d031e02bc4918a7b249a0d9c18c86d313c658744458bf530fa43d24f1c761053a178c1778b9513c529ee0c28a7d031e248c2f1835717c2300a4ecc5cb053a063c49188a3030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c8924ad38356007a55ac6a70c2d0b564af82d48027004c6a14a9380265162548c0132721196600986588a53004c294427b802609ea05fc013017d072e00981ca8e27004c3894a3d80262ad23a7c0130e9d278600994c6814f004c053481980262062086c0130219277e00998208cef004c33b49db80265b8a4eac013255d274e009983c939b004ca9d4571802615c24e5c0131931270e00996b29383004cbb849bf80264b5a4dec01318f926e600994b29367004c4e049b1802659924d7c013284526b600994129357004cbe249a380264f5a2f3c0130bcd2436009890c933b004cb5c499b80265cb24ccc0132d55264e009973a930f004c93b498380264ba24bfc0132f8d25c6009943e92d3004c6904967802632f24b2c0132c3d258e009962c92bf004c8f6495d80264f1a4adc0131c2519f6009867c92af004c9ff490f8026243a47cc01311f1254600992f4929f004c964494b802648524a4c0132371112e009844a8f0f004c3c349478026470230bc0130c2d00860098020928b004c3b085271a5d2506aa98732927b567400f42f3815e202a16ec2dd05e631e249cc7f309465802498cad305ba0bac1788aec8d17104c345492b96a65b645be49298ca20b4a42bc92b15b62f2a3ebd1af0eee203a30ac5870f71184e7cc86150c2508a61b282288deb0f1c06083d511de18cc367869d0d3e1bd23aed0831f52145c83846f5818228e435895970ba2056c2de46b1826a08546cb46878b9a15fca5785308c2b0a5c14894d68c27085424b43c5878a0c52307c2170c120a245a3460984423b4a272c41d18ad1376801848d05121372271c6112d1e57043b2446b88d6138c845829121e9138e2358297051242e2246ceef042a40fa239cfe5051242ea228c23718ad0f5623983d5078e0f0c87b80c106ca057c7f28297051245e48f890ba87ab0f1c1e183bd08e6030451c836502be058c0c684e509c661fc16f845126be5f043c187c52d0e147c7cd848d259e2f941ea887e89cb0f1c1e183bd018228e41b2818d30fe138c27282df192a1142272c0c1147206341e3836502b6058c0af8217044236646cb8ee51d8647dc1ea85bd2d164b3a271c2211e05137643f8fa488d73f8c7d6828b1f6d114664d86b119110f560608a3930fe03c448543d3ac4632e20cfcb9f0d622e22034c19f00d20f4c2648a9287a701a454843d198ea48e21d3c2211d890d6eb098eda83ef07dc1ad905c86cf040c687422d89960404b1e41998f4a20220cbd1f7286a352c10340bd913a4b6444c929b01964cc49c7931280ff180ca5c405d802650ea00fd4d116e100761b38a38803315bc07f837905c6316c091401392720f4c00f805d07aa50a451e801908d6004c0cb80bd1ef6066200ccc1d13460e9c00981972bbe15e47bd85cd28fa11ac4a789b113a632744ed4013845a0174272801d0326063c00980190b96137403f86090c1e1bd40cb86870c2a1d741e891731d4e456420e89b0803b139402e801d003e138c5c0401f803a1394304861308a21b3200ec4e512ca13942f181970026007c00e801913be26f475681852c151bd6272819309ca0174271893089cb30744d1898313a611ac2728939017b02f471144e584ae276a05ec05d0026007c00e8019017a016cb05446b832e277a1d3c983183a01741e892c109b228e41278928845b065caf5420b86da1fb43c184d48333065c5d289cc832f13941058197130608b4235894b032e0bb40cc89cb0ade24e41d389b912fe0d5c2f488d511420ee4127837114720d9c4c9446b84ae260a116c18b1271082e1058939032e0e9c30986090d99082e309801d041608b4235820e89cb30744d1446b983a268c0a6805d0bba0f5449c81970dea1f242e98983031606041d38013003e007400c9591137a017449c9379032e095c4d7894b138611ac4b1420b8c2600741054199832e24e402e858112e206643fb94dc8333065c49c805d0c26182405784e50b0225c456f94150d9a1ddc3fb819928a654e45b8419780ba135c49e819710ae1f5c49c89831c4602a44b38a3d074e30744ce895b13320e544bf84cb28d223ea49ec93912ce27820cbc7d7127224f44a48197133924f642b87d700ba24e44c18967147a139c2ee83d1074e253cadd94e9032e0eb44c389991336132c897838f12b5215e49c94ef13611f5e49c985b0db2259c51e94ef07a2215c4d6895d13661f5c603894529d226aa42bc93912ce215c49e818b12a124f642b893913a624f4c2d86d912ce28f41d38946927b215c02e893913060dfc4e9856b30b61b644b38a3d0bba25fc265894128f224f43b995bb12ad251e1e8894712be53a46038d3c90af215c4e9893912ce28f4009801f003a00643eb960a90af24e44c18e230152259c51e89d512d20e9c1be88fb137e032c4bf84cb2f791f5e2b7838110ae4b7c48b87d70db25054baa84bd01523cfc2f64c2788323a2260ec0c1002618240d9420b84162dc68408b69845a28e2228c45100b9275e86a8fcb0526441a45fc8bf16a2309c1c08c1c917f22fc1be9574917f2dc41bf8b6886df0dcc4eb426d86de09b41dc8899113e223c95c88bf0bd1352e2e9947e97d71f240a685df17d651226a3c31903e5350e2e7890f241134fe46692d9020250e269ac90907020ee2692c2ed12a93476265933e9a27158c2e085e9119a) (ReplayFast.packedGroup 6 0x2c1b6837d2866177cb89924d1bea05342e797210e3a314c8628ead04ee310c0cd8ccb12d1002e35f8c6118ba2f8400580af17c22ce2005c00b06ae0bb41dc8899019623ecc2c813f02d202bc15889711aa602c462a400b86ae0bb41dc8899019623ec44e92d91136220cc2c8141028603fc08180af0af637d44e889cf1ade173cbf680bd0a6a1dbc07480ef0246002c9614c6197c2040c0578c9698bb2f8408180af192e02bc5f08b39015e2f841d88b3f101e49340578d6b2c5635ba623c5cf22c12f8602d835717c20bb469a89e706da0df463087c918ba45fc00e825d18b12f862418b3f8b9e458400e46bf96121afcb9389e786ae15bc07f82ed289506261be944a82072cfc4f38189003a0b6c081837905420d5c66e91a1077214d444c8887055a527c0c58a6a967f0b6c08183792609279e16d810306f24c140c4801d0d7f02bc664418993ce062c1ab916919ba45a416d837906ae1afc95181888d7f0d5c16d91691a6a2d020c4cd59166a311c1d8814d167e0a842e781890fea34e20c4c3b113ce45a416d810306f20a841ab8b3b24e60ee42c8889f0d7e4ae40c48be10bd535668b4835719b934e62bd85df1c264f348c786ef121d311e1d8836a967f311c4f3835722d25c2c16d8cdd1a6a062c59f4c4787620dac16d810306f20d5c939859106ae45a416d83790772227c95c85eb22d20de416d8357077222640659791015246842b5918b2e16465c6ac80c51a7260046234d59898235628cbd8251a61462e1ab91692e1609746b849e7a2d2462c127835719ba279a8c5c35722d20b6c1bc92a3154e460e2e78f6e8faf1f5c9f6517f8fea576a8b4c0af049e31528b0c57b170d456e2c38bfd82be04f20edc63517fa50c40ed494d8c0625326cec18b1b3944b6bf1848aa2570dac26c510d8de62674a2d510b8ade4d5a87ac4e3041942e6687848a81cf039c010508b81f214aa840c74d2c8e30426cec7830bbe042c9cc8587061626ac3fa93cf0dd65e0494f8d9d0a4a60d2832d3010f924e946b690c4a0c7186c31f81dd0cc9412e353820ca08318cc3675037a06e087c1099062a06f440c10b904ea0575ba451750138c6e1e943d081f3006606ca643c6331c412f962a1851117c910b62168715190d3fa64df891e9fc71ccc39a868110113f2e31687329a933c1410a904e996b187c20c863d2bed264630f841d190124267798ec305223cba35fcb1715f6478459142a38d7e02bc1ab818b032235244848d6f167234045cc8d532c1e0a8a484c191031624246858b7b162e33d494080c50ade33ec6548189196a337c464982c9213062c1ab8909159e2e8c5c79281172606245c184c530ae1f4a484c19103160d5c062836b0d9232ec1c0890907720bb45988b09254a26442e084c5166a16a45914d49815e0d5c6a08d491f962e2235fc0af06ae1afc0c08d411a922e240c581911f972cac67482ed1a693ede1eb927f0a311afe27384530ba227b435f86c503225cc40a6897e8953144caff84a910312b4e59d818b156508461088ad29f5b0844b22490b8422242a0cbc211032d38861088e209f4f0844b6b401f8422007a5f5c21117d50f4610883d094730844bd4431b863628e21a3c211068d2a4e5498a3895232a4451c4b03960628e220ac2110829196632c8a388a5314a451c4b8784222e1a579caf3147109ee13d8a389317262c51c41b7836e28e27cdd72f1471030e0618a388183030451c4b5584222d52492c21112493e46b2f8a38996308446584bc184222f020d5c21103553dfe108958a9ef70844bdf4f79842248027b7c211302920c64188a3893bf277c51c49d393a628e24e6c9cd14713db610898489ec708449184f3d84223cf27a3c21124a53d16108925886c308441b04209842208220abc21102ad3cfe108960c9e7308447d3434d84220d32777c2112b993afe10892be9b0f08446c34eb5842249f2370c2110dc13a5e1089224936326c451c4e8784224882730c21126ed38f671e8a388a3f084428f4e4984225eea585c211161525864b08a3882cb08440b24e238422528a1f6c21107d9384e10892b29be70844a554de7842250d226cc4d91471372eae98a389b830844a0c4db9842247a26dac211270136c6108945c9923324451c49ef93de28e25f6cbed147136be10891ce9afb0844a694d738422481a6b6c21123c5359e10894d09abf08449b14d57842258126a7c21123e9352e10892ec964f08445934d43842245fa697c21123bd348610891fa9a1f08448fb4cbd842247c264ec2112489326610891c68d871b0c51c422b845628e20d1c1a3147106ce10881b2844f089c51c4225844a28e2101c203147108161028a38835b08440d641af842206ba103c211040d1b063608a388d931b2451c46d584221b52106c21104191b2e3658a38834b069451c46c78d8e28e20d4c1a914711b3e10886ce992b08448ce4201840228e263ed6f91ad131e67b887e51ec531d622b8020983b063c4074be592ba2e964df87b896fb08dca99430f861e159c1e48b7c973b087c7924b7d842202b41ae8b7d20ca33240c1805b16dd2e061468eb0927b084449e4b7d86ba3342344c6490d112d1e10e82131da52bb610e82131c152b6e56d821d043e3c7479485171d7d2b7e70d8adf15a208547ce851720a12b7e10e8b9c95b72b441108fbf221e)) (q (ReplayFast.packedGroup 6 0x1d84adf85450b9e53a431b93ef2d1e595cb3f94310afe040c16c8db90066003c0069693069a13741e88b0b077a02bc1b5814d252225c45be460f94ca13722bfc60f1b72003c2bf4ddb92ee0daa39fd4e91115183e08186370c1e353c3a197e31b190e9e77982891d85040e6dc800f2fc6353c31b84e314ca353cbf18aa51b1a1d0c3a0836b0e7e0e9c0ad80af02060d543d28319073e20226c6d2612b82595a46ec8dd10c620bc020841d00c51b4ea998ed08207040c6c382210da5361e77282171e552a961e1873e92ef36e400797e31a9e18dc1b290f48e7f36e40078103200615febf18d4f0c6e138c53245779b1a08846ed43a782060e9c2bb97e302ca353c189813b2b7e1d821d3c10302ca074c6dc8033001e5f8c6a7863702c653a40c584e3113e1d843c493c506261e84552900324de34bc7eb83a72d8615fc73790dd21e612047af457fafc615fc1108ef88aff117cbb243a7874e08847078ef914ce3bf21d3ce6f21ba299c876410382ca36e401997e31a9e0f442bf83910a3e3dbc1d38fa70ec220049e2836b0316041c08180c514210e466a797e307a236e4019800d072205922bfc15b02c6147c7d387411f125f8c2bf92ff0e7e18dc6a7889f07a236e4019800f001a02bc4bb8d87078e20241b592c516f925de7b1897706aa0dac1e1961892ef02bc1de836b16fa0e7418c96188aff3e240ad81630a3e1d047d392ff0e7e184430686371a9e5f8c44f83d11b7200cc007800d02ca02bc340857f06d625dc24292d30b563d8c1aa8b550e6e1c0c2838b7d83360334a204b559b7200340b287a32026515c0e84977927613cc2f0819a8aff1a0440083c30f76151449d873724de58621e8c977068a3de42bf92ea872316842e88b0b07a23e9c5aa957125d60e440e843a78a3e1cfc0b28f6f27b21d821adc217074e0d6c76c8edf16fa382a55ac643156925deb478db4894707b4bee426d86b209b222ec4a308b9215e4bb885693ef27a417789f6a18b20ac853c8351989422e2328003106e20ec4728825244541fe06588c910aa22dca61853326d13fcebc18a3702793f862ef86a327993f767ee87110e2e45da7eed1630e1645927ebcfd70e161c547ee90b3051243ba7ebd6831fae0a247ed870f1fc13f5e858870f216d384e84f8fcd0512435a6fdc41d306137be4a8971f137135ae00d8017019a0604aff4d5982262cda49fc7b5127e1eca592cff3047641fa25fcb2f164a12fc59040838826020a538c3150d020c62537caa714de0f645384d3f92a2500a69cc113073a0b5a682c655136133fe00e83a49997429c775951d207532ee20e84191cd52e164e98b84995f161c07d4cab8832187c266438b94760e2a647c71d274a202202ac055294d31860c58a1096b71fd44dc493786ae24da58ecb890b864df2172c35705ca0ee20a0c0af00160cac67f8ead0281298626584c116390e2e5308a7f071628fa5a9c8bf12562d4c1b8800b16b531766558dee98a72e4c0058cfa82df05bc68241c9856a07221e6c3cd1837285412b8a1a982f32ac1d58dee97c3253c2de4b858e7e52ba569cd3f269529de0af8fa8941700b4ba7887a93cf380c3878dfa93a31774b95493b88fe4c7244fc7432919220e2e082ce8f1b0aec18a46359692002c5e6453781a6066a295c0af1a0114a653b84cf14f1090eb94819a82df002c5cf4141815e2e140058ce2820702bc5058a7700170504005837306ae040c95182ef0a6e002c0a08103230e2324065835706e64a8c1778c6b0f1a05145758b3d04ae05bc49d89f8820714ac0058c6b0c6a040c4418aea82070ec4005832106d60bbc635878d020605040a2888313f22cf42bd89d1165614a4845889f1646156c4af82432b662cc24e8c00b18d605144fc878d0282323c12b893b9662273c59d489f8f06177c48f857b0b9e1434294896b21162c8c1218b31277610344a7894925fd220e17785378f1a040c005832103162adc6ce975e8a57002c6358141028a0dcc1ab890724e60ee42e185371132227c06592b90bda12f42958635a6ce2cd2295c3b100160c841b58141183631ac081878d0f06177c0a2888302de14ac5958b3113261364591893b167514ae28685df0316591c07b94e90afa56e44d28a990a5618d4229840b081a253c4a485d291072bac0c58a4c8f1b220c00583210f19220e441800b064205a41d883ab020605041ab9561254a34d448885c318d60a2c1358ad3054627e46578ab69107002c190816907620eac0a08373015e0d5c382880b02be3f343c688831a691e363c68cba8207002c0818c6b14ba062c57d49cf8fea4432441c289122105060a080af11062ce24b4c2b31219226e1d289ae85e71c9c1794883815e5eaa35fc30b0216456a0a0cc6b0015048e0578aac801702bc09197ab0015048e005814102461afc00e824f0316016c525476fa67a0b4a35fc01d0ef6042c185858702be04f40198fd7036514d60198db88247040c0918a5c828329ac091c18b00171afc00581230a6a279c1be8141189d14d659a8141824600741278d1315d5048e08180af0246305c127801c824702bc0918d6904ba0072091c123028205a40578b9b167202bc1ab82ed077202f40788d5c828302bc6b74123ae2649346fa871d02d20ec4057819b003a5f8cba982b080171afc0b483b1015e14345f08c5d18c2) (q (ReplayFast.packedGroup 6 0x1a0c316868503661d8c060818b0a1a307421d8e0485d3023417441b7836e2d1c27484eb0b6215342d18543091613fc6b38033088e1a1428786f51701143e3198c9d026a143c35086731e7932f609a8c9d842a084c6c74b8191de203c35841b78b6a16c42d1848b0456089c3619359006e16d49ac85110a1a144c2a68543036e03ec33e918c968f16c42d184849543139412888a286d30da43508aa101810da66bc8da90182353ca588369197a2d1c64e8b810182087465ecc9d1af236a40608d4f29620da476b905d2072369c1e48289208932766bc8da90182353ca5883691b6236041098eb705125e921b4c0c1197a0da464e4db1842a0302386c02d0e561c9c38e8215043a2c1482a870d20b136a60608d790b9235e40608e4927862b7ca3742078182007c2b38207052a0a5c75b4d7981820d947d38633299a040c6b381b31c9200442b382830c273e6410a86131af23c026d3c2151f39367610a821d20a136065a38ee89af3184c24b82891de135d61098eda9a933b7c1098f0a997732ec6a4470d88c61c32582cb0520a5356e0d980c09a5f579c07d43f38f0a0fcc32a4d17a7163984bc592c52fe218cc4a84d0d849e094453c4cbb843a084c76c49a5934a284265ac41f197643624f0d10713c24302658cdc10e5e44b2625d5e114492f066f985bc94ab15442a6851314a92df62a3854b00ad2d564828020969f18cc01b81ae969b37041a1809695531a84550c6330da9081e76a82131de9025e6e08de7012e081a539ccb12c4d28f6bf281ad00224732397cf63001e4f2a376ce871ace1cc226ed3350dda13722cac63716b50fbe1f7889e8967614c2db87f50de61cbc2598b4f0b29126e22784c106fa02c483f817126ea14f424d49e18f1644024ecc5c32df5272e3e38fe08e1b1c3465a49919bea367247dc3a320c914be2bd852e89c71814271434980362aa21a3c349068d0fae3bb83ea91631c44a8e48a380522642187c30f018122260f48d0c909f128c79c48499f5a08923edc7430c2d17be74b8bc08baf55244ec426f842e09ba092c1d90249165e0e18a728b2b28f44f045418aaa272a26bc0b10dce1f6a200c6f108150bde1ba87c305da03c41ac928e853b0a7444485cb1146064c0c284ef0bc6171454c8a11151a3ab407f8573156e135c5a68aa314ba100417b85970b2a240a17bc5d70ee6150440a429d8326063c4fc829d109e2a84444818f0b96228c0c98085145622240c985cb11460e045aa88fb05ee03fc2ed8a8d0ae6017c9958d811cea210c42497b525e222c42498e99262a17bc0ec8e411ab629725aac2f701fe214c96c932b1519213e0c984ef09ae0a7455b884f2ef6287a585c18514212a860c98aa294cf0e04c2e488983261ffc0c288890bc6283e5088ead156d162e550858b141d25de2d396fe91a70eb497048898ffe13bc0c2818f171235142f1962b189513be0ca96d30b8a13bc469819315762adc0c2962b142117160c985c48b9335f45b844ef815e17243fd84ef24325b2c4bb888894ab015c0104977a44e121c24285b91afa059a4b6d2271c79227e364848691131b2491384868e7f1b24362c81b090d183e022805c8aff46c468b94a48a3f284c52a8ab889bb114c362897e8817102c33693ac891b3bdc73390cf1c7e43321e8c21f1e410e463198fca86ab06cc27f8fca869b024c6d88d568677010442d93208207353c31b8db9006615fca1883550e7e49843a0833b020638bc6ba83d116a9040e6a7857f0e7e505c930861102060b646dc800f069a36d4307434d86761cfc9308611282e0d343c4857f02060b640b281d32fc6353c38286810722117c7d384dd1f9e3f6c69796bd1e650e461a681650d021c1419d87890afe074cbf18d4f07223f3c5338fda87230d340b286810e0a0cec39f92610e820d5431b94310f12074cbf18d4f0722299c6d38ebb042a0f447d0439186761cfc930874106aa18dca188d4f161636a41e8433b8e7e498430894170afe040c6dc800f05120cec6da8a6509190cee0b297e30afe0d3439f941724c2040c144851f02361e240e987050d020cec7d390b11bf6429219dc1651b7200cc08182d9069a1a0438297e30afe1cfca0b92610512147c3a0861106aa1e240e9800f0c6e117c703821516fa376c19d926f1a5e25dc70583910e564694444451f8a3e1cfebe7834c8a3f0d5431b94310afe36e4019941724c239746bc8e0d0e82085472183d192da0e442de4355869a1e24081816503a636e40198023001e5f8c6a786370b4a227c28f873f07a23e9c340845f08ee0d541448e0b000e396c72b8e0d2746085472f926f1c85382e144811b0e0a117c703821516fa398470590a321563d3c20d85089c17299cc18841f2141381e7768a671dd52df681e8a6720750d560b28db900660d346a797e30e7e0f4434085a50a3e3e9c23b845f0e0a1e240e9800f06aa1cdc9378b0b16aa299c7d082151d752d5671382151c0d2c2e7d182151d790d561a697e31b7200cc0b2873f0b4a147c7d3847725a6353c1e884530c1a18dc44f85b90b6e16aca18800f10020dac7b18b5506a91cfe2d286371a9e5f8c44f857f02060b6439f4977a162397485290b709023d424b8cc9b05be2cea39fcdc109b90d3608197e31a9e59fc3b0834d0e7e25dc39f83c7074e08541decfa90512410a1a6d7e31a9e) (ReplayFast.packedGroup 6 0x18046c38f2b0342087c7968f131ada367c0818eaf1e365f8c7978cfd170208f478f81b30c0e18b4a438f271de60a2c78184a303ca1b4c70c46018442087410a912720fa040c8bc8601006e494453f46018442087489397e322aa040c8bc821520fa06ccbf286070c5a521c8b690bb051643dc25181e51d462a8481741a19b0e3cac3858695043e3c4c08197e31e5e3c7c31083cf19fa074c5c081b30c0e18b4a438f271de618f40d0828b0e7a3c0c40e860103da1d5445289a11c312e0601b8b8099fb5f94bc98b81a4a224224feceaf2a2a3c9a1ead2c727c2201a19ec9fd17850cd63d2880e826b04d419a83d517025f8c081833d03b9336e2a48b86970304d419a8b81078e361a5c0c33507aa5f8c09a833c90ff21fc77882891e0121fe14b82911dcd0cf61b2816321710cd6081813506d605340af816310fe0cdc19e83351702336c2ef8dae99b702bc4058908866b08841b5813502be040cbf1887f066e0cd423584a3035611ac0e981ef03ca35c40158cfd1d4245ac816915319b6450a6b8cfdb1f9e3f1c7178f95083a114267ec02b052242948588ff7213a397466dc23711b921fe1b586f5afc6040c0ee86f510fe085cb708f1d1e520ccc01782971e2e400c11884a31c2e1eec76781d711ba3c9451ec1ef1d0d1eee15a81e514791bd608181dd2fc63b84b298eb105220a5c76990030666128c37a8e87147a0ad41ad46f583de07941ad41dd842a08840ee4135815e1bd41b5814d02be058c47790410c66321c08187bb19b649a45c082150269336e2ef880b2b2d1eee1b5814d015e0ccc3eb880b0d62565c7b641dda0f607740af8fa483bb5f8c8378625052e0a44824903f094639443dd8e87147a41dc15082b523023fc4452863f03ba2184aa647bb805a074c0f781e520ee3fc420e863f11ba1eec1288664999b03c44fc482792fa002c4134cb783ca5e0a497c587062624ba3e7c69d0f9d327e3ac875b1fd2103c30b4c9d86da23dc26a4c4783ce55fa26bd1af0fda1a6c4a84395872a135a60ec38d1575287650e84cb144930666ce8d7497fb00ccc274bb58fea5aa258cd4b12be1207e40f95831631147e0c284ef0bc627e45da829d0a3d2f2e60c8ce2976f52c49174bb396f63b046844b8b96de016c6684acd959a327a5a3c35f0f25086670782191c890b7616e82eb05de0b6c5db42dd85ba2f2c1708bb295e715745fe42a98b820aa2548c57b2c8e1e463d987910f6929fe85d82911fc928e68218fa90522420a4bec38d14fd209e1c68a128fef173c51c47c3815e0e3455747bb883a239c4178a2e88db181c236478ba8f625bc3dd4519832a064c28c84908ec7165458b467d99be0d64659459586b22c222c0c8b709411536b1c8ab28a33172c3fb949509de17c405785df133625f428c87c92f6205346fa892d0dd6522c8eb835315ae55e228cc0af0b9616043fb9495133625f40c281950b2a0e945708519041215322d9c35914d5153611393eb0c220c6a28cc7f7292a1ddc05795b516e200dc413438d871a0d9453e838d2eba007220bc17f14210e365358417001628443e1841706ea0e345538123305614460bf89f8871b0e3409183570b9e0dac115851102fe27e43e9937d097a170c54c9427266a336a288c0e901ee14444fc441794fa0e36091818314d628441c68519156e105c9774519824629ac0c18a112bda311c060451186ae4c3a274c77b0616042c2c385c10ac6461c46586690a3233f428d41c78a1a144cb4a41b7836e14349e181c72fc616c42d1822b2ffe2bcc0608490838f071c28681b70c7250ba0e3c1b7038e00ec28693c30b6a144c8ed9358838f14340db93c30b6215342a785a30a8614443dc81c70ec603042d98449168e2bcc274880f1bf237fc702878b0e2a35c22d9c1c70b4614340db93c30b6210cc24441c7836e5f8c2a685430a2206dc28693c308fa11240e3803b0a26168c2d9807b266603ec5f645b3903606da288c1b7086214349e185110b465f8c40d86731521071e28681b7278616d42d98763171611f411386c9026a0d4c33e81c71bb237546e48dd7064e1c6466641c78a9a150c0db850d27862e2c23e8763038e19f4224854f0f72206c060807b111519f628681b727861444361867d1035071e28681b727861d8c5c586c9044e14444e6847d018200ec2da85130a9a153c2a8854305a6071c324802108922414067849097172e2c3b18b47818214340db93c30b62153c2d185431b7e122457987b909d22d1a5c5c50d036e4f0c3b180c10b62153c2d185431b7e5ffc2448af30f7213a440780ad076e29f25a3c80f1bb91d8ebf181b68da31b446c7821f1b251b4610e8dc48a1f08cc48d803f305e21b20dbc50f036e00cc3688db909fe128c2bbc577193a08846c282971b291b4628784130a22144c2d186d115ae08ac112813517da0a0c3b18b8105d22d1a4a1c09b00411b462878b8a836f150c2a684470a1e06dc2da854f0aa2168c0b38c1d1d0e3cfc0f786830d0a46ec1ea86d10aee222c3b789428da30f543688cb70d6132762bb8dab052e37f260ec5a30b6a143c0b385430a9a111c31684130a2214342898bed045608941418765026a1d8c5a3862317020234ba14b819b0a36541488d8a968f36ac6fe82911ba11d8e6f88da50522373a287c5110a1a144c2a68543006e03ec8db84472b9e)))) (q (q (ReplayFast.packedGroup 6 0x4fe43b08995003a53a40bf812d247a0c1c1d240a184860f1c05087af024610ec553928114fa27e400584168487057c07280af078e02843d78809258e177c407850d0b9e591c90483eb063e0c642a389d5048502860af80a085e7188c23486b70283483c00140a1878e02bc1aa880f01ca307496382f30c5a02cc4a780a10c2d02ce07282ab092e08947cc822b08d61c8438286490cda205c40d80230d5a11a400484590651028615580e5014208947cc82f3078e02bc1aa880f0e421cb4115846b092e02cc19682e9028251ec3829611231207a4915848d0d5a159479b800885d30394155822b08261a0c9e0846b044a206c7cc849705d21ab21aac15f05e60aac07298190da50bce1e380af05e60d54404880b0f3a4d1a1aac2f3078e51ec0578355101e1cb43418857103616140af93c886ab0f1c3fa849085e7057c60e82f3055603941e3822b13ee02bc3fa9819244e0d5421a850486ab02bc1f088a485e7307407282ab2c8e489c11580af02be058c0a087f5153e320c16088a4828305fc1559647078e0502163d75b14f90aae0728a3d02063d1424b8613044211ac39388ee81cb0f1c05782ab01ca0b1c1798333101e1cb439093ed2c0e00441aa44678c5a06ca179c36b058d0b96b2981dd2c990b1e172818b05e6268417296470556007405780e5101e1c84163815f02fe51ec8dd8141815e203c3969227113e0502179c2e5015e039440787210556119c18b896502fe0bca256cb25046a08bc81842f3803a0bca233c2e5015e039440787210e5a007415582b311ce05fc2d385b72e62062c0a0c14114210cae840800b2c390b9605780e5101e1c8400e82ab05ca0c7c18c82b312ca239a172c2e50556007405780e5101e1c84163826b06ae060419594f1203e0db444589f914fa0ee444c888f155a0d5c9be85910b1e0cbc535432b8e4205dc23388e685cb0aac072801d015e203c390826b08ce239c1b682e5159e002c58a805b16250b96172852b06562dea172c0af00160b9444c888f1732002c1ab937d0b22163c1978b6e88cf1f743e287e10f8e09fc444968688bb2b2c594805b158d10d62e88a9e87c3121c16042f3874a239a072c2ab05e60074072822b0fea2684057835702be058cc0c843507c209fc3a488e706da33fc0c0842f06c61a1464182c113f229f43e9812287c30aac179801d0f5e1e741f087c50fc21f1c8d4968712ba005cab343e18556177c3fa82f3003a4ccc07282c728f610d40ad81630f5a1e742af80af11ce16f49d2836d03360f8404a84ad2ed90f8600e80d7097a0f8422e800b0a56442c654445d815e0d5c5bd87d330a235a2163c0e3166e0b1c8d488f6886b057c3d787ad28f61afc59b813c81cb057c17982ab0fbe1f94115801d0fea1ebc3ce87ad1342606421780e487c32c5c0058ace85d70bc41758b1681cb177c1f0947b0c5a190c999816302b603942de8617086a12bc2338817134e003c22e88fe88cf51ec0578467033624e406b443582b6190c99985d6885f22f440d43e1a666051c6ac855f29e2058c44a95f5085e10d424342f385561fd409a42ab815e0aac00e8809101619d434081ac855702bc15587af10110aae4d080af0556038495b8aa128f600dcaee86bf2b2603ea155cb8116a60eac42482f3015e2a84c0c8bf310161c14390867f0d02205c913800d2ace0aac612829707c23bdc0469046984b3f247c98eb91f8e3f147cf823b00110aae15591332286419c0048f1897e7536478b82171db12e060c08c1c954302bc40449f793d20bb44fb49a18e8649024c3c9510fe5015602a855e92af041cbcc43df811a0f7a47fc48729ee154c2029488858f0b1c59b48e78fe623dcc03487f804a0182169d73905a51b4e24b822b08d608947cc808d0d2e1b4c43f86ad117b1a1491346d3805a1b4a43fc22b08d608947cc8697092e023440d881700461ab4369c62308d2484a356d0df1f660a448434689815e1a144ae91890d5a13ea24fc1e90d1102ce046908f211242343108465016606fa050c22b044a51ec24b846b1f32023434b967910da21bc90688250da6127c7158fb9004a1aec0508fb308be119430e8fb4893f08ac23582251f32125c046947b093e0a2c71485d5804a027224fc49f004a028422f846508d2175430e8fd28da7125c1128f99005646fa352c46b0442125e43f849687ab2254a7843bb8e4218b41dd87a105b21a947a283d50da51a9631687210c861e8405780c110164b1c30b89570d4a057c11580af3032489c39e84fb11fe229616c85d5052e0a2c7d5473d8ba2122a369c62d1e8a06cc309800f20950f5639087ad0f4218b41b28987003a0f5455a861288cf04f4b878b3687c33ec486990d5219a3bdc1efc46914150626baf818907be062c57543df83125d7c62c825d03022d641ef83e118d630921f0c0e917da173c5f943df83125d7c0c9818116b231541768955059e0dcc2e19757018a31220c4c2572ebe06240c58b3a8313062412b975f049e064c6b482ed07660f7c14c895503022e7a0c4c2572ebe064c6b4856f05da06045cf80ff03110f7ebaf81931ad20d641d983b72eae0f7c07488f51ac203dc0c08b3b12aa2e7a1efc18117da062c5cf85cf1676344c6b040658c361c5431f80410052107483188e111c6239c43088a7105e55341ef83e100ca040423388bc8343) (q (ReplayFast.packedGroup 6 0x4c6cb7585c317260a8c3a6829a85d7002c17680af17320d5c8e282ea85d30cac088815f015e0d5c3c4880f0652002c5cc8acf06aa2e242e1937d05d2002c1dd4355801602bc5cc93951726509c5c1835507772f2400e4355815e002c5cc835722562e3c26282eb85d21f4a083c1070e2a1c2c89e4107820e44ea14dc57b22b9083e184921a82df083c3809484805f044431a816f005e02842c9816f0357206cbc196491b1a0034b42416f82220cac40d815f2cea0a6c31a816f0016094c5ac416f96f6314c1758b16805f0284195944d078a05bc0d58d672f2600ba175c0f10016220c295416f822205bc31a825504be30d20b7c2eb022205ba175c32b063e044405087050fea0bac00e83ab16a618d41aa822b131a206c0ec913b1e2a44c4c01906086ab08ac764901d131a206c7f580e5202d0bae195831f289a04443c681c906aa0bac0af801d16a637346f682911b450d560af801d16a6368461b8dea85d71ec471642e980164d3a16bcabf15850a6e1758bcd00160bb455e424398ce118cb9a90dc842f60fc2a885572e410546bf180e11a9e00dc697411186aa04441958151042e0c620a8c11106aa0cac0a8831f042f1fd45c04151842e0dac0888355065602bc18488091246090c4ba81508487058c0c0892307461e0c0e98113028e0b640f681e5034a0b5c12187df2352253c2058d6a848708ac1d181130f060b5c999826b01520a8438285e101420d5c9d28c5f0b7a1b6437987252b920eec2af844d08be00f42b082430536001c01382e91fda3b2c80c808d0462545a174d79b085e08bc82f429b88be1c1414d870513f203c40778aa70b520ba471a979b1c110ba6174842f1d8a3b34118841f148110be11b979a85d33c54764841f02450a6e001883710664834416921f10ee099471a94fb083e0a6c830913b2556406a14dc23704623fba121c29b1102221445a884b13f2048429e84a11545085e0a3811106aa0284057801d2602057c10b830910121f24b8988fb191e35b4b3f802e842f4c0400e81110656028418f944d0f3e085c19b86e11a71085e0af801d1ace00beb40802f042d05f64be89f90f860e34536826d14bd04460888b8082a749a46b3863305d104461aa832b0fea054c28681111116215c3c183a30226495ca3681470b9e060449183bb2e261fcc1b581a5129d0446088835502a6058c0af83eb02fa0dac11581810fea0284121836d07461ccc19584bd015e0d5c4fc8a7d0fa60ee452b89591555090e088835502a6058c0af83eb02fa0dac11581810fea1c143f987c52cae4b3c22f912b232a46a424b814108d504461aa815302c6057c1f5817d06d608ac0c0815b0a1a1c1405087df0fca090c0b98113022229f451d83e19eb64344a8a8ffc84871c943f287df0bc20284a7883bb04860114027889282fb14342f0801d258a5c8438e900282a710bc1f083a10f92054c1aa85e1003a058c21a817d2842154438e848d0b7910d60b183e1003a10bc0a9835502e610d496285490a9e15648da8d17091b370480144358e3a35b4801442f815e0cac1aa87f507c20e843e481530ec2222c42b818126021e0cb898113191e00740b1815f24ae15dc1dd43e183020dac1aa832b085e0e8c08993b526660f82217c15f0fea0cac445876113f210ecae58aa687c353c4adb804f0f06058c0a3822b0fea028405783bb0fe616dc8d4801b002235ac476858909521cca1ddc5e10fbe1bccbb395c8870f29f417689f886b729741368a6a86ab0604248432d8fc65c8a195c17f0bb2002c63043299d663402183c74d2c8e0caa0a8c11307464e94a9c815102f909b62b7826c8283050435c42e9a8da185a172ca3100cd077614b82e4805f5f8c25182b30f7600bc110835a805f5f8c0ee8e1517e63b847928f1d1c2e3b3c118802f11b9085eb40821703ba5b8210bd681042e594c1488608859b329c1c38d0685570cdc4244243890e57d439941238082216cbf041078e1e4502079cbb900162d2c5a140e58d2e0bca059c587020e3fca050c12301e60aac050822b003a0f1c072815f030202cc3d0981908d6125c21782251f3202341218817001a008c04e8833243e55f495581bf2ace0ba449882cd07561f94256828b1ff1090e091815f01ca02cc3d082ab044a3e64c0c842f092e08ac235862d078e02bc0e9868503d2068c338868110164b1c4a782e90776090c344871711490ba634b808d0d5a00b404e88331076487c41292ab0d764012059c15b02c6057c09182ab014218b4115801d078e03940578809101e177c382872d0e4251ec11280d70166074c34181e9034619b44b28a230b7a025412192410ebe57a40538bd6848708ac2358497258e3e6430b86972a3a462417983f90d5a332c1448fd081670f1c057880f024603cc31688571036090ca05868d2cae02ca121c3c7015e203c09182e924c61d82091c0f3078e1ebc0f7831e81e7062c050c15b01421e843b08243024602bc1e38809101e177c2e7862d27de265407285bd01e653a42e7947b0cde00ec98886832dca042463a4243878e02bc0cd80e5078e02843d080af1012048c920880f0e4257a41b6874d06ae195c9da888b14fa0ee444e88c70f1e2ada091c0a1015e0f1c3d08809101e1c8431693ef02460c649d2819a8247028415580af078e1e844049241101e1c84af485df0ebe) (ReplayFast.packedGroup 6 0x39622e822f042a07b400481e703a651ec01780e5255621ac437921f10be2094438826305b606ec2fb821b2a1d117610a822b011a07b400481e728f600cc050802f205240bc38a861b0d2e039410d86b711d6487cabe891b037e5ad47a19033045603040578177019e066cc0792fb02c601ec24496e484371a5c10d845f08ca48aca8d841322be049481240e5a8f6086c01781d303ce03948a890230c364aac117886b243e2394438813905de098a072c21b01c90afe01988572c9204bc22e802d057d11760179159052e3f52004c0a1005e413410a822b21ee00cca3d90f10e2a11740d8881b0c064384004822f2ada401a22ed0f70c361c5434b81d303ce401c31f812504de104c22f922b2c2910e6017964f1d8510ae09b81ed063d0f8e0f68b06878700bc0d0438d94720854484438b815e27e41c68aa7155e4e5455c435b85da0d6a112d5f922e21c2c8b640a1814208921abc02d07c6481404e4337805e581cb0d87ec859b2674398426d8f521d843af831f27e60c5ca74810b08563a320bec00f0871028608180a102f908a62e0856315a505f60be836a814308a40af83c3014105f60af82250e5e05f4017860082fb0cdc017890882bb00d40178790829f00742e780c1005e05740a7831901ee15f40bf964707d611b49f7970c829f173c017815d0eee510c2bd87b3003a2ba413f85df01821434112817d074a051c4e5861702be05d40bb95c1029e327c1df8b5507f105f60f781ed03ca074c00e822504560304017817d0302062c26a8319228a44fc8108e8b0f121c54b5a8a3282fb07bc0ae802f034a26e40f2801d044a08ac0608a7d1476451489f87152d6a29220aec0c102ba0c640bf845c82bb057400e8b81075505762e7857b005e2ba40ae877b0f324fac3d9415d805e08ac0be9145227e1c5400e8035015e0d5c0ae8d6912e22cec64d82cd251a09b4667417d803a1e540c0838a82bb0074017815d0bc2305a0aec02f15d205742e793eb02b608ac017873102ba173c2bd8ae1297a1ce448788fd05b2057c00e85cf006a08ac017853d02f90576115802f0e62173c2bd87b3152260640ae81a5137914f62bd8cc709e65e5a295c64d121d149601b920a8a0715249f444ad8fca202c0c283ac89532b6c553415586be33ea04bc01b1b82025c64c81550b7910e63718a6486c71a8436743119ada609a09ed0fb05323eea01ac311005e12a4bb9810b06164c7c3bd8363027a161c35f818b29d210e401a85252cb21dba254c363027a0c448eb80112c910c461b18637027a06b400e831087e3169c3a093ea86230d8c09e818b07e21ea43cd830b0622161c31b81ad04565e0c40d802f09c605fc6c694310c1a1d0409684a90e621ce4b8689d10e0512a62a68a7c89433b4424e89fc87e3062c0c683f106c604f4059882687e3161c01783f106c64f3c31489ab0eee4a7c4088b910b0e4f3c01783630c5226bc25080c1003a05fc1d244a186c604f40b243f187e204d406043f18942161c0178af30d7e451c2548363027a02cc74393c1003a0ea41f844a989420d8c017858715e6451c31486bf027a26bc0598e8719fd12861b1813d146d0d8e1b180c1027a00bc1888e870f69127679587151e4d123683e871520f111ae8aa871522a110d60178a7e86c700bcbc0813d06c6007421a8a3d02fe24fc3bb845d8316209a1b1c43502620d8a21ac587005e524c3da947b15e50d8e0179781027a0d8c2c3845d0f6618b40bf889b086911760179781027a0d8c3bb817f086b1e541d4840b805e452c84f82911f9904f62c3802f0626057c20587b5261a07c409e440b82be00bc49783130b0e10d49e28af3281a06349ec8135003a102c4a78bf488170c4c0af8435005e161c57993d9026a007435f93c5031a255c2054435805e213c2c3817f005e030400e947b0f164c7c3bb83a908170c4c205815f07e300bc2c3874702fe0fc2205c3130b0e00bca4987b503e22bca1f8c103018213541eac02f1c250f1e67a8ce91a0224cc66f43c587aa157a1ddc3bb000e44bc20e913687770eec742841f22610eee20d8c26872f2c5c5bd8c7b1a02313468543559a1e2f02195c2211e210ca6353869285d7087470b42e98182355c1cb8b2685571cb428142a3a23a1c3c8914217ad6e3522103c7270e3a5b744e141dd81820da40ee97e31afa359c27f81d32fbe085c7bc872f018200bc70d82070e1a367210bc0c109fe00446be802f05060a041cb8b190e5e03020eecd4f0e864984bf1868682a717340ab4111893a1172050c1030d4a0aac081900303ba5a02017c3c702220a8c5bd821705460cac0b1815f02b600bc05082e902a614ac06282eb060a2c5c67d80f107e20b3a175c2e9167e085a174c2a30a56085c151832b0222058c0af80af033600bc17498190f4a1e5c1b5822b06ae2c5c6548c3501fe15bc0a296730712214406592df18b6442c44888c9126e4b8c94a84bd2c8231ec135805919d2617c06b89ed16661222174cb1714f632a210bc2a305d234220a9c01d06121dec10b81030f72247430985430a8a152c19981530de90a8e00582e9065604440af80af06ae2e645678ba105da0a8c00e81350fea2e8c5ac837f02064a8cc0c8b928547002c088832b159e0bb41748ba1015e2e640cd802f01420d5c1b58b6f045609b45b283090ef60bac5cf87f51746))) (q (ReplayFast.packedGroup 6 0x413415f822b21ee1a5c781808d03fa20cc41d921f104a4aac48d81bf200e3d8487c94db21e21c5430d86b4814b00741b580a481e703cc10a843881e70074050802f209a0a5c1458fa906c2410a052c0a5014200bc079904d052e29da079c0a5001200bc0798e75052e057c71940f38456029400e802f02be10e404680f3029e0a5c1458faf1fca07f4419921f2afa08c44dd8fcc829f03cc046802f0456007487b8fbb03fa0a444199091243e55f411889bb21ad03ce017822b01a20a5c87b80af200d03467f280af1f2d029615f822b0e9a0284017815f014a034415a82bb147210d4484819d081602340fe8231264503460af82bf04561d3400480a1005e03447298e331c323904751822f00565dac22f8bef259e4f0a068c15f057e03440e9881b03ae053a068c0a502c6057c15f874d003a028401780d1241607bc00894bf0076053c0798a390eba0acc8d3833717762f1c5ef837520d103ce02080a50542056c0b1815f057e08ac3a6801d005e08bc0dc885d10ca20d445381fd1b2e24247618f2b1e3e0adc15991a7066e0a0c3108697079e21ec78d80f30e76303422f95c91e59053e11580a1005e3fd48178f971da20f7c81140d184561d34050802f01a2461422f814f1fea40bc76890290c421a5c13fc1fd0e2a5d420a7c2a10e9a053c02082a104560284017848d14720acc217906881a30a8411580a1005e0b8402080d10566053c24696b52f35053e115802f029e217441a88d703fa3cac24e8621233107f604685d4829f010411781b881a30b84115874d014200bc51c84351212009418381fc814b057c15f822b0e9a028401780d103a6068c0d281ef03ca053c17080a5147210d4484808d255621b490685d5033b00240178e330522398a052c15f05c208ac00e8009014200bc13f873b014a394c7198e191d4608bc01583072ed64f0c5f740a582be0b8411580a1005e029483e8fa9091a41e431080271902228c20983fb20e102960af82e100820674115802f014a3cac793849d0c421a5c31f822f2fb6595446f8755138d02960af82e1008208ac0178025011a07f422f8307014a45b441b863f045e55020fed3c303f90c1e22f822f2ed50b861158009014200bc7fa8e41205e3e5c76890290c421a5c38a8027011a02740fe883b2786209491d42bf803a0daa10dc14f08be0a8410d800283fb08ac3a68009005e0afc31281fd1c323b44793849d114507f61158009005e0234016809d106e20b40fe8ea322da40bc20e8a2e857f3a3c8118f1f22aa02be01292ab011a20e200ec01d015e53341e140af815e0074050802f2be63ea2057c01d020602ba0aec009005e39d41448e62826b00bc8708289215103b601790f1051242d2057c0af0bc20c1c074801d029a028401786b102ba03943198339001a003c0b1818124d21b5497f80ed060e053400e80e902ba0ce401780a10d6202bc2f0863301ca00440b192690daa24ec97f8181026a0ccc26b8d6705021834b3682e1057e1a041c540af860e00bc00e80a10c6603a40ae833901ca565c35882bf029a0d9400480af02c604d40cd92690daa4bfcad39440860f0f0c00e42e181d200742e782e12fc614c2170c10300390afe00e8035057e460c3b042bf86ca00d40bf8307003a02840179083042a3cba10dd7072fc1023e047850e82bb0284017838c82730da4bef85668013057409c8009014200bc7728f03006651ec0728f2704563cac24e81bb1da2079cb248f2f0f6a10e409788568377186c34b81e1045e18fcabd965482bb030401980e48273057c004802f03da06ec019947b09460f8c4b78607121204e40ae801d2fce54920ddc4a3018104e609b831e81a30c5401a8316801300bc019947b01ca08ac06881b12c92206c30c81390012086c0dd80d508c1086e046916d22aa0fd406a916283fb11a40dd400981a200ccb2480e5018251ec0af81fd057e10ac10d80090e2a00bc8b982971fbd0afe01a89dd02b9086e09c81fd0d2e023401980d10362186440d80e5018210ac15f800883fb00cc07280c102be034440d9649045651ec017916d22f245547f28cab052e458c00492e5085610f40ae41bb8d2e08ac01780031076209435b846b005e1a5c38a86bb22e504e601980e5045651ec050802f20f241f409c87150281034601980e504560304a3d80a1005e074c0f681e70012034483c907d1fea1c5430d95151e920114067815f1f520a5c144908320861d0c0fe81bb20ea1ce484582ef14f107f63a1815f1b1906eea8d84332752489c01a852c82730284017803301ca08ac83e845f08ca11a483a951b20e1039627f83c281a307b400481d328f600bc10a80c10456117411780e5044a04e40dd87150e32458c130887111d23e2c0688a7c837708bc10a822b011a00bc8b68697246504e6117821504560234017800b076a0b6c09c916d255621ac436885f241a06e4000809c82731c5431f8719228a47648b18f8b01a22ffa072c45d045e0854115808d03da00240e9947b005e02bc072916d2a2a18fc7c582e103fa06fc2fc91770272117c10d846101a212ac27e84130cca2384462886110f206ea170c86b243e217c43881bb83760b6c13141398c7e11b4131840310ea0b84472813888db0bbc16d90010271086e11580c128f600bc057845f2456546c03c807b0e72458c59d82ed0a51) (q (ReplayFast.packedGroup 6 0x54ac3994139a77e048e06a81230052012407195670e65048e014804901c6554a014c00901da40440148e7f0272443ca76911d03b218fc07187051a42544c09141398012404409c8009223a00a473f81230012076430f863f005239fc3828dbd10ca2314332841901aa445a09cc009202200a4a3d8e7e81e708eca8b8265000a17f443a402983ae002407180ed005203cc209813902bb48ac887413980121c14451841b223a049488b4029801200a409c40f38012038c38280f3223a228c09cc81b221d03ce004833b0271038e004870501c6057473f815f223a03cc0f2814f2021057e004815d1cfe038c5b88f0d03a603b434181e9245640448878125222e035c20d8d6d145e448c6e18828824b0024396912681e700240ae8e7f01c62dc4076865703e603cc7b580d709f2449c9158311024903ce6b680f282bb002478680ed00f207c4915911d221e002406780d51ed61b7488b40e380121c140718e7f03ce07c4808911d2a2a048e0678f6a81c700240d281a31e1a074c0768705024609a443a88e5105a056c863815d223a038c893415d826a019c17a866682b700240e981ef03ca44748088135145d048e0048f0d004a06940d180c103a603b4382815b218e07bc0f2911d202204d4a8a88a30246315c7b5910f05420ddc11d922b2206448cc1487e515e9056e00481a503a61c1417682ef224e038c88e81353061053e004911d11465f8c8874139a2461c8489341358012104c20e83f9221d049688781038902448a079c0d330d503b600484151c7a3e4401d8639036217449ac921701da01e4035896312d903b6004845f082a3c340c08003106e20b44f68e3d007618e40d881d316e213cc88b91271cfe51040719527223a404420f8a2e81cb00240eb81e320222a1488e40e38012074c382872103de07a489190c7202223cc11d804105b65e6a068c0090656449205ac71f24ca13f2057cab119aa2fa467140a5943a287a050c8010fea308c3ff87f5070a20043fa879501422e8c6698367194102860508b6f19ce2d92050c8010ffe1fd405780a5014102be2b185c1254a4d7463440a580120ea43ca80a51a6a0bb416d8afb18d203dc48882891f7902961d4879506b231a416d8c4d12a61d8c146964701ee06647d840a199264dac661408f942229ac9b58a5c80cb12fc5308b2a805f1314569402b999a2a9a00eccf919da130469e400b9cde39a42348e0e80130024060800b05b22a94015400b80120304081800b00120304050802f078635f400e82152105007600480f30181002e005800901820074015c3c301ca04e46b3401d801600bc797815f0871002e0048103018100260af8009014200bc15f822b011e02d40058ea320fa40bc0fe822f03ae010441b883310be487c5ea81bc801702d404780a500160afc00e80a1005e034440d802b00ca36cc7fa902304da02341d7902880cb0afc04780b5014a002c068881b0056007416c80a1005e075c05780651b8e09b2068c2d903a607bc068802b014200bc0328ff52052408c04683ae80cb028401780af20e2019483c402b84560024050802f1ca638cc7208bef045e00acbb540d183de068c00e86370012028401780d11ca638cc7208e9f0d2e08bc015861b0e2a5dac092845f093103460f780a1005e034481480af20f1034600e80a1005e186c38a80d11fea07f441d88252331034601281ef03463204209922b04364f7205ac08f057e08ac00582d9014a0024050802f1c323b947958ed10d2e075c05a81ef093a3c9c30d863f00ca04941378d7f1e3d02d615f802f001238640478ed103ae08ac7958d99014a002c00e82d9103609b478f80651e4d023e052800b057e00740f281aa806b107483c401d84560024050802f21063a9c7979179011a07f4419921f12364aac0df8f8f206a17ec8bd400b803a0dac115814f014a028401780ed006a0e9c0ad815d0016023c1449043011a07f4419921f255606fc7fd94db2179023e0ae822b014200bc7d480b501a1002e0ef822b02b60284017808f05123ea40058f34811f028401790431eae002e34b808f001654b201ac0a5029e03b409a875f0c5a08ac00e8009014200bc99992471a3254048ff95c10f4e173cc0f80170022038c49081e92a0e4e8401a8dc71b32360c7008db3004a0c1a01ac0350abe10444f68386826b08ac00480a1005e3f9c8418ea71e5e45e408d808d03fa077c41b8833105a487c4c792ab037e3e3c81a94db22f503b6115801d0012028401780ed1fce420c7538f2f22e645e4144808d03fa1c5485f88330376487c81a957d137608c48a540ed803a00bc07694172cfe6024a8040ed8456028401783a701da056c0f0871502ba04d41ea83b504d221cc41a81fd077904d60ae80ed0456056c38a81e1014200bc0b182891f5236b492781351e69058e0ae80ed0456056c38a81e1014200bc8218dd3249e04d47ab415d801200bc0ae8e32826b03b40f0822b02b6186c09a415b805e11ca09ac0ed014200bc0ad8289026a3ea20adc0ed014200bc82181358d2e04d413f40ed805e03b47ef4135811a009404e883b104a20dc4168697045600bc22f846908ca04d40ad82250d6904d61158009005e03440f9881b0269056e01781ab27a6068c16482cb02b6046c09a806708264dba0adcfd51fb24dbcc3d93c2829f0024050802f1cea) (ReplayFast.packedGroup 6 0x20401480b714360b640728e7f1bc2378c08c812d026204ec0bf8fbf13f6009c02d8d3501da28a451690110eee0c2c99240b78012041405b81830762039473f80810052223480881cd16e1041600491270792431c0c680c101ca39fc36c8029054618b40af89f8816f00240ca91270782440c11f83c9218e063406083b101ca39fc04086d900523dac4fc811b1f7e00dc6a791251e1a02dc1338467054502de004808b01ca39fc01f9127010200a443a887111ca20b441e88db29fe02dc88e8413091e0aaa072c00916e20024040819d1e1a04148088641035606ec7b594670116217441a80e4837700a4c434105801200cc04086d9005237846f181e7009207ecb2c8a890b0a104c219911d0546443c30f9545118a21e48f58f6b00ba0414af141ab8012067478681ab10ba20d40dd8f6b011603920ddc009033a06ac43088710476431c01980810db200a4022898922060ed413182a303e2561a0d5c0090c82431c04082a52a86440c4c48f6a833b0024019845b223a18f4bee81ed03ce431c808819d1ed614d489288db11c221841528bd32206425419f8d56833b00246de8865118a236c6dc912481cb002404e8003005a117ca8d910e810300240e980e51cfe020486381e103aa4474ab49010810300240728e7f07c600240408f6b01ca39fc0ce86d9005218b488e82a32a2a404402489f4833b074cbee40e58012074c0ef81e303ae431c88e90110c5a19240f580fd035a002488181d3039e020436c8029018200240e48bb7296253c464e881e810300240e9808101ca39fa040c0090052074c0199689008a02042c28de11bc62dc402e81052bc640440ec947b2239066609b90c682c7217c44b4153882656aa09cc57f1441038e021824b21d1027e41a809c80c3010c1259192805300240149011013e074c09c40298012027c0e980e31ed601848918241005237846f181531cfe058c54d81e5223a431c240910f007618e40c88c3307fa0ed47868b712206022c0128b4d013a09c48f541638012027c03081e90545054e0f3809f8012038c7b5806122460904014809f223a0a8c5d781d903c607848088e7f218e2fdc30183e2813f002401481532022027c73f813903aa431c31680331ab6064c89387af101d027e00480e31ed6010c0309123048200a402c81d72a522ebc42e88630e2220d44178841013d054e00480291bc2378c54d41398012038c7b5804300c2448caa1885d10c620d4417884102721c4488b80d5013f002473f911701c63dac0309123048200a4786808b004a53fc2f980b70826123c04f84fa827300240718f6b00c2448caa188631082010c32082412a263c3404580b70926445c09c815301aa39fa0a9c00901c63dac03091230c82053ca8941398012038c7b5806122460904021954310c62104786808b016e124c88b848f105e00a422d8e7f29fe028c2f98de88207431c3d7849e80c300240148de11bc601848088a9b0012018480880e31ed600a488e8191098639fc01f81e31e1a035c5b88c212692138426d912724561f948879103083a08f4a7d8c29187a097486240618012040c32180e31ed608e402180291e1a2dc404586a700c220a441e828480c300240a98103027218b478680d51cfe00940eb80e31ed6010c014925d00c2104c4d381ef218e057e08d8d431f7d054e00481391e1a035473f802503ae038c7b581030472010c01490c524ba018420989a703de431c1768261214e21ca09cc10301c622b2092c6290fb5040e004810316e1048e0a782648207002488e81031cfe1a9c0718f6b1b7a218443881d9047237846f180d5222e3c3438c82650dba443c69080792456489c4338152820700240718f6b1b7a218c417885d106a076411c8f0d004a022ca7f84e50826443c915809f88be027a071c0d301c503b60eb80410476194a071c009224e002488b8f0d01da443c23180cf1cfe106c243819303222dc4049802901c6310c6228c3918561324388844504ba097c62091230c5a2ea405d95390c860ca40d1827a81c7002488b8f0d01da443c23180cf1cfe106c243819116e2024c08187110e32094412a8257224644745e195390246190c194862d0346038a081c009222e443c2318e7f083600a46f08de31a223394222824f04a62a6c001902b202103b600480cf1cfe3c340128b71222e00a46f08de30206104c09291230e2203b48088a9b223a078c0af823f220605dca9397c9080a4cec2a5813882bf00240c88029175e30cc0f2818b218e0bb459d41258012040c20986390076064c5b88093019e00a46b686a72a72030409180bb080a049413d86430dee5e7c40641258fca1a4c4f99228824700245b88f0d019e39fc01491cb2b424d2432191032022114488e410380122dc478680cf1cfe445c01488bb0206448c8e595a12692190c8819011223a08dc20f8c56820700245b8922b08be22ec78680cf1cfe445c08190110302549a081c711004a075cbf180f281db075c19d40e3817609ea014c0ed020600a40719567128103b600480ed221e048c73f8125224e447439291230902034c7b54103801203b488781231cfe00a40278f6b02be0494893911d0e4a040a0afc1230052013c06b4139a4564f0c2818e8c81db0024091802901c603b409c911d150a035a076c0ed09f248aa09cc0090cae00a407181391ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x24000912300521c8488e81e303b203b404040618012010c8938001224600a40cd80610e4203b488e4061801200a40cd91271016002402181d3004e449c0009123005237846f187e50fbe1f8c0339117058201a42c2840500c1019e00480012246449c3f187df0fca010c0e98027005237846f185050a0216142538061ab7204ac3c08e7f03ae4042021c009224e0004891802900de445c39283cd001200a40009123224e009c037911700c23dac392804303361414209811900f639fc033882b106a3314786406f801200a4021819b004e449c25e806f0582312c0348e730d0a203a037c0090052010c0cd8027224e00048918721223a01bc05281a32dca585c8878aa714de10646558a0515022a1ca388c070b362a0a037c0090002448c8938721223a1c14014819b0232104c03780e3144a3d0403d98311cfd038e0048413023200a4a97807b1cfe60c402d8a090982281a037c19b298a28aa021c17f00850186392949880870024014814702d2009c893800122463c340308b7103f61a9c808806f0e4a1c8488b911d1956010c8878f6b278618e402284af2a72173c4bf80c680df00240148061224e07ec808803316e23c340b4800122460f340d281f1223a010c7b58177008a024ca9c80c704f61bdc40540438116010c11c97eb1b7901860048e7f005227e4013912700c23efc54e811b0b9e431c55393c3221e145c97b912480c300247868e7f004a00a40a38027224e00048918de11bc605840308837198a02747b5808d02ee05ccafa905722061f7c2588a7d076a202c40490c70e4a1c843cf87b108920f12030c0090002448c6f08de3028e05843518027001220b401b80e91cfe3c3401489f9224e00048918b7100c24474390881703d2404451784130a0a0b0488b4061801220b442f8e7f224e0004891802900c2286c5128a1f0b8615bc2f488cd25b251ac50b97e12022193ca95892326021bec3558d1a80c3002432b8e7f0002448c0d2813502b653fc0f98f6b0c9e4f4ca9c92910c2d009e0048001224600a46f08de308be009c20980610ba23c34001883710be480c41680e300de066c54e81470d46039473f850927ca28bc7b5910f20220f9c1f2864f2a564f4c0f28617252251fc4548b7081cb002401481fb202218fc072803d008a06f411c8f6a81cb002401489f5218e519c15280e51ed501be00484130232019c73f812f006601bc4a540e380c200a4071819b01db00240f181e1033239fa071c009005205fc05bc1e303b2020673f81fb2021018600480012246449c88e872100c21ebc096880b0012431c00091230fca0ed488140618e42203a013c009224e00048918029004e074c2e880611036320a030c7250e7d009e00491270002448c0148de1004e447432187210ba2203c641881b0f4219ec913803b0a5e056440587df0bad009e00480271ed600240009123112a117c89380291bc2378c2e88f0d16e2000c3539539106e27bc4bd9203006e05cc0bf939f1cfe4f9488792270c7214847f4832d1011009e004865708be449c00091231e1a2dc400186a7106e217c901882d1b7a4044327883117ee39fc9f294ff221e107c91386392b56445c29087251036203c0f28ba4800b063c59d400180120014000802900c2009c1208235047e34347b5905705d2440a013c009004e445c388800501021b6401480e280c300240028001004e445c04086d900521ccc39a845b03d239fc6908f0d17e242b48874005801200040139117010240443888005016e39fc446806122060ed486381ef029d01860048061004e445c8088711010202dc73f888d0762001411d80010db200a46f08de301da04160048b7081db024c6ab8dc11492325425b87330d021cd42e5928680c300248088027222e02047b5806101163c3205bc009202208ec01391170e22000436c802908b61ccc524400580120004690910f004e445c38880810db200a451387330722116c0d78e7f0046106c19d4001801202dc0148de11bc603b473f8033000240440f381fb2cb20bfc2c285972d5d00060048f0d004e445c04087110476099443a887310be20d42528001000a0272076c0091e1a009c88b8081004a03b48088711067603cc209841b08be0572076c009016e009c88b80810db200a43888b71039a038c11f80e582ee440a071ca1530d6292205bc0091e1a009c88b80810db200a47b5808b0926038c80880b71cfe1c4412082652d4e061a05bc03303ce04e2013c009004e431c04080b70052048c50d83b52206039480881051ed6090450a40e58012009c8638081016e00a40918a1b224e04c4513872d223a039473f8f0d004a08ec02088a301da443c1718d212f3504c604080b70052306c091c0b7024604b60148a7c8247002401390c7016e039473f84bd01021b641da85f32206048c151825d03d24044990804110ba218c41a882f1e1a00240148cc510fe3dac08c856482470024893802902461cb40f4901104762922091c009004e431c1da910301ca39fc0408029223a07cc0828f6b0902443c01d8639048200246f08de31e1a2dc401283fd169a09941388e92820b00245478b70804f00240728e7f01021b6401381ef03ca0a8c808823b264221844388122804f12f42f98081005202dc50d82d9097a289401389f90ade17b446a88a1077208fc50a40278012) (q (ReplayFast.packedGroup 6 0x726004911e837b002478741bb801244120d7c009219106ae0048fc0834f002487f419d80123f0a0ccc0091bc9059e0048166832300241a8418d801239da0c3c0092229060e0048e7c82e70024708415f801239ea0aec0091c71056e0048eaa82a300241a9414f80120d2a09dc009209d04e6004905c826b0024723413180123d62097c0091cc904b600490c08257002488d412580124482088c009202903b60048e828183002484b40ad80123dc204bc0092211009e10e82210001004600480c1002202b40a680ed03420f240c683c1032204940b0812b245e16b408180372fc6060c5f5979d004e025c07d4027801205842458d4f1dfe06845c384f52bce151cb4988050222009c39284fd069a12ea088c11105ea0b7c52d412b806e038407d8347170d0496004814d2fc6059c5db85cf282e12a2076c00901820da46be9358815b00240608d9116e207741e08cf68023002406081252fc624f41878183015a0f0400883691afa077409685d115e232ec39582af01da184a008c12b002104b600480c106d235f44c08e9682570d7466440d180123642008c00900022dc400880d11e8e06ca092d0c3024a02b40c88a6b0322016c09587f9156d04ae004819107820f24060812b1ae629341c48cba82570024060835d00020344104826b206e589498b40ad801202b4060835d2f9504960c1966e8247002482088ef0d3a1a7c6c48cbd0b79009e013811b8012046c1108f088237088c1e84027804e043610e8f208207002436840fd8012088478540d1802236e40048eff01a20a2c1108ee8802300240078011006e2dc477f820d0c220a0c1108ac881db0304820869d190e0f043fc87f319b6388a072c4572da9038e2298c72818f052c48240b7881e157c0298654814b00241b6834b09a901be00497d526b1019e033806f0832084c83c406f842641c2033c21320e901860ca80610a32061427785e3141e2a62030ca7d053a2aea022c94f101100a600485df0dd61bcc05280610ffa1fd439087e3020a00a406485e5008a35b4a6484b103e606944d4813304ee4924423402980121c1405280610ffa1c8439287e5020a1fd400080291ece445487f8f09047a088451f95152bde079480640298012000403780291d8e3aac78580b71b7a07b44328e11118a53ca014c00903a600a4000822108ca068c03380c725e631e2063c00904b608f4804406f801200a400081e5016e0884232806f034644047b4823d00cd02de0048eab1dea02dc782406f8012000430d81e50dde2fdc0e980290e0a088423281a32116019c0378c791eb233641da8a532cfe49b44f4406f8012022c11e8e772182009420f82f505c9019e0048a43140217446488067040201ba05bc23d076a28fa030c009014a1bcc3828001034206944dc806120ba02dcc098f70816f074c927406180121bac0d289510266030437987050fde3dc405b8061219607bc0f2850b224101860048f71058e3d4c03082ef120102de00487050f121a049cc912115d200ac30d8c511f86405499c947f26c237d438040a5814a03043fe81a0814b002405287f5016e00243fa8de50eee1bbc2ef80e3224218b433f8b5b018e00cc34c40c7801203947418db703be432a052c6f3014a031ca95804501cb002407281e30be9039600480e503ae4054390900e81cb002474187211cf9031e0528029018e1c8439287e501ca03b41298a7c81db291c525865f00b629044ff8bfd29e205fc0a3810d0a96156cb33844881cb00247b49101047a292c51f8a4705f2016c4cf89ff02fe248c18e40c78012029437986ef00523dc406380e3224218b4391911b149628fc5238a4504b20be426090cb148603f44c540e38012078c0ec8e8317ee4052052c009014a02de05b8f71142a031e00482390466405482e8a031392554a05bc00900521bcc054952b0192011480a8e8302ee002437986d9137244243168639046e44848898bab175a233c4cb40a58de600a439087e5014a54ac00480c916e2031c50d8a29142a00340bf9649063e2784adb8377142d01160048045018e2dc2052c009143628a45128a1500b627ec0bf89232e2e0c7450b83772181021600480ac810300243fa80ac80f7257c168406f87420432034c009040604944d440298be214643fd81850052018600480c90b163dc2014c185142200240c285f10ff613bc2f18ead01920e6c7b840018012009c00080690012009c03083b1031e000401491270ffe147a000c00900f601bc01380012246449c3f28195100d01ee00480270052440c0308a4d06fa2c2a030c02900c2009a037c009004e00a40ca851914fa01bc03d910314ce5bcc509407b80de009c0ca85190756002400091231bc2378c01385cb029a1a8c28c85e318fa1bec321911d0e3217ca037c185004d01a63fd912680c3065453e40278012018489380270792063406097e300d2353c0a894ba80d300240308027031a00a47df95c1005501860308027030600a4033ca4b148e016c4ff40618012009c89383c1220603040009123047a08c47b58d6d20ad010e20b89f8804f009c01480432eba28fa021c029004e093c53e402780c205fc004804303a6449c03380270002448c034911d034e01bc73f81d703be040c808406f80124494014843f010a53b488b8413221e18942668f0c80d3002401480b680cf) (ReplayFast.packedGroup 6 0x117c2c185df0e0a0c84060838d0286065c0fb403980ca00bc2c185870af6146401c86d9010f35046948b391aba3a546a94039805e02042c185870af61fd428c892d2e8a35046948b391aba0f6407881fb00720672032c0110b0e151c28c8064805f00442c385470a3200bc032c9cf30a61bcc2db8bb50aca12ea017c7f500ca576c1b693cd0db200bc92585070102160c2c3857b010e02ac1af838c81571fd42bd85870b060204017850700ca492c9e686d92bb60db404380ab0b824a8c9be82db15c6093c1c64087860a055c057937d06ca34f2032c02f0a0e02042c185870af615843fa8519010e0c140ab85e90302232c27e866902562a9c03280f12eca146a043c7f50a0e15ec1c685df0a86161c2d385bb051500be04085830b0e15ec2b085430fea14642ef802f0b4e16ec3e487c5010e0306008819b051625b2043c30502ae17a446488cb019619a416680c1171232e40438b2a851703441ba835481830c1414193c301d247bc0fd851d01825b9c8e9828b120d0b3618285e91192032c59a8b93010e330a0abc359059a330a017c0810af600bc0ab8d3d189e2e4c24d8d4c86cb2c7c4998b2c82af1fd49e686eb0b06161c2bd85430a32177c0ab402f8fea4f3437585830b0e15ec2a185190bbe00bc0abc011033617444b6815701a100be3fa95db06da4f3436c80810b06161c2bd85610b8200bc92682cd26fa4a8c16c884503f62c04562814516462cac575938316610b36008867d06b20d9465c402f815e0b340178d15187e347c24d8b82805f17041b28b2b005e34ea166cc8d191224cc64240af8b824df495182d905b6211457781fa810300442c185870af61fd43bb8519015e141c3e4940330a61b64040819b12da0f1a0aac01119be004458b8d01059a33ea040c011015e1f24c298df50b06161c2bd85610a3202040aa8b1719be3404166ccf518f6170401740af802202bc3c98080815f02bc1cd82cd0ba20c3a166c011015e0e6c25985830a322d5c1c840af802214642bd8583139e25b416686c70d820e8438f80af07210e8600887f51372161c2a395b1133a1c1c389878d03021d3a166c5830af625b43fa82cd0022273c28c85830db20f1a1cdc0111336160c2c387f50eee14641cd86c70d9229d44dc894f0b6e159405a439b8b061fd428c94e514321cf43558104872300442c1857b27861fd4095914d0cfa0e2c1ec8ce8871b051c2c385430bbe17443648375115204121c5c01119f50e160c0801130090a7e008829e86671d6c3ac82011526258c0e289e285bb0044498429380220b7208dc0110629043608d810d0001050e62a8c5909de3122064c35906be0a64149828d01d229ac0308aad13de2fb40a58a99154e03c44c289f9151a05fc0649351142103be52e8953157503262c3835f0cfe032408283332786505c31989d30c2a1ecc1f1872b1809032633f835f27864a0c06489a501de3d347a58f551d52089c3d28469217503be19f941707663df2075c0e90526052c1af8299032606040c5838513de03ac59a8acf16722cac02d8985167a2c8c9568fb70cfe160c9418b3109362baa075c0e917da16fc4f7818103260a0c07880eb01de35745c98d3d00b6358c0a18d6104ae313a0a1cd5d0716490c42688c9019622d40a1438b86da0e048bf8d648287016438280ff138a271c9988171028602a401f882101ae21dc27384f91a9a348c9ed805f23d50e1e0c08b930326357402d8d6313de34f45f685bf189e126c6a68387139e3594c1b9242870f095c6b0438586b2330c078859482970d641af85cf17da059c0a38b6f070a064c0c58cc90b2a016c0a58cd1103656f21c2c35f0b9e2fb42d9414b86be173c5f6835902ce051c5b78149029604fc0c98cc90ade016c66895bd0af6068c01083850d0a509c9bc834f197232fc06994c3124e23246348b5d28350e161ac835f24563e44bab417d9a9e5f8c1c2817d0b9a32c20becd4f2fc60e140be8db8870b04147bc868725d50df62ef87710fd649a44a84375802a003ca3f825a86d716e40b3436980220e921b3d0d921ca11a46334365930a0a649b941958c0a5a8a008c19500210026004897886c30024578435d801226da1a9c0091979085e004821686a30024582434d8012424a1a5c00918310d1e0048d888677002458d43398012172219bc00911a50cce00489768657002456f431b8012279218bc00915b50c4600495f0861f00246484211801208420fbc00903ed007e004801e860f00245f542ff80122a7217cc00913ad0a1e004828685eb002418d42e980121962172c0092d3509ee004827a85c300244c540c38012030a16fc00915a10b4600494b6859700249f842c980121c22163c00913bd0b06004979c857f00245b442bb80123bfa15bc009133d0ace0048eee855f0024ada42ab801251ca152c00913510a8e00487e8852f00244b0428980122662142c0091b950a0e00494b084ff00249ac426f80125a82136c0091369099e0048dde84c70024a6f425f8012512212ec0091a95096e004894a84b300244a3424b80123b1a11fc0091e1508de004900e846b002488042318012441a115c0091e09088e004900884370024783420d80123d92104c00921f907ee004911283d7002473c41df801241420eec00920150766004911083ab002488c41cf80123a020e6c0092251))) (q (ReplayFast.packedGroup 6 0xb360088ae4859700445bc42bf80222d7a15ec01116ed0a7e0088b7a853b0044561429780220c72145c011075904260088d0280a7004465440478022011c02981091a8d0a1e89a841b22710a160088151032209dc1d6426395da10741a541fb8ec231920fbc011063106de0098760833b00441cb419b8b06551a0ccc011101104f628681b7244d0486176801302422a9c6ae8d65189e0dfc0c0813d17250486009819b033a06641bf8121155a06045cc824d01fe210c0658af72f6904861bf82f701e215a434081d305da1e2438293450b82344c47a91870eae1d4446488cb119a4a6c33492d90a3604841e7853f0a721f643e086d90dca07dc49a8a6b14ba284440e8309073a0ada0fbc3d71606520c002937303022e220cdc19b17ba094c627419b833606620cecd6f1576344c0c08ba28337066c1298be28337344c1298a2b03022d220ccca4d18aa344c0c08b58832f47fc143407780ee00120bdc445000905d61ca859d01620e5446094250b32215429d858082cb114c0abd3e7000904c60bb813082ab0c6c39580088287098c84d40eb9d12060c1928e4e81cf0becc1d40298e3a00a203ec6330d9900160b2807d01ce001469980131a6101f66968a8d00fa06045c1407d80fa32140a1815704ae29040aa815705c60de44aa80eb19b905560b28d2880fb01f40028d3282730dcc885407d82ca050c09c8b83151a055c03e8c6b196501f60ab8d290bbe1f2403e814d073e064468a8d1305da170c69182cf0b9e174c0748dc117d9050e0a18b22800b0554002816583262a32002c01102ae00141768119070205a4694819b027b34d40758954800b055c0028257027a062c520413d82ae2b9c002c157027a00140ba8b2302ae0b6c1db82d900221f440b28169196624441359833190904f60088157027a001469481750cfa34d209ec1570b8a34a469a835902f604f40c58a6282f72b9c0ab4175827a055a0b2cd3101ce063c0c98165140a055cb1589f882cb06140c080e71515001614e800482af004466f415582722e0a09ec13d0287062c546413d9a522c8c09c813d0b9e0bb45c183811a6a25541af80e917d904f65c18d131a45039e073813983022a32073cb8300b634a203ec14d018a17440c58b2100fa03140738d6881db0e0463b407d89e6137468f8c3b01fe05342e8816701d2307c058885310aa216496c88b712324a24693801300fa34aa073c0c504ae30ea064c14d02cd0306008880f010902d6008924b274a203c6478028816700442d3844b1802202ca2140698e4e1ca403440af883a08fa043c1eb08d205ca040d029083a408a034c1fb01da106c0954055827a0a543ea403985f20a5414c8fb0805f2524073401f95520342009c7f5005e1ddc00f86810f661e642ef80390dde1bcc03485070f924e6c0a6801302a201540bd8093019a014456b855e80ab01a40a687c90bbe00bc00f86810fea1e643bb87b300721bbc00981510dd61c140408199024a02b402a81112a2a29940d0800f09fd01563e485df1a6e0152040c5df0eee00bc00f93990d021fd43cc80390dde1bcc03485070a321ecc00987c901561bac040835f01d61e2c0a681510db21d3406b9441097a13e404c85d30c6e021c4c1936502c234f41c38364810314643fa802f003e4e6434087990eee00e437980690a0e177c3d986ef002605343e48151015602bc06b944109f202642e98080815f00bc00f86810fea1e643bb87b300721bbc37993990a32035403c89ad0eb20202055c0110335004e0a6945f0026505a034c0110fea00bc00f86810f324e6428c8069034a02ac0578a7d13f20d6cba240ab80721bbc017801f0d021fd43cc877700d2069463f89b90dae1bac3828125022202aca649515015902ae3fa802f003e1a0403481a513721e6409c82cb015502be01787f5003e1a043cc8384815700441d28181149901a63fa80688073004401787f50eee007c34087b30f324e6428c85df125a2ed4ad887710e621cdc1d287c50f8e53e430b803900d324940684039802206042db82970aca05d41df80b4803f004401787f50eee01a400f831500721ecc05583f12b6102ae008802f0fea1ddc034801f062a00e43d9924d0dd602aca7c801100d2007c18a87f5249a00bc3bb80390f661bac0558519015e1c7c37985df137250c44e082bd0abe02cc00887b303361e2c06b40b3850a5db2057c3ed01a102ae0b282f480731fd43d4867512d226ba00fc069005e1fd43bb80390bce1ecc48686f30cea1c6c00f89ae807301a43d48991005e1fd43bb85df181e206cbc181650c6e0fc43c5800d001e50c49e6985302fe4d84066818b2e520a7c56089ef088a1c7c01489a51b76004401c4069802200bc3fa8777279e1edc4cd899d0e3612cc03480b327825924ad3818b005229f41db89a501923cc2034c011005e4f3c4ce899b096623e4308871b0eee1fd43db980d0a320844b2482bf05ea0034007806903360334468401f8cd60cfc00f82be810300440aa8bbd1ee901960a68258807329f428c835917b22f8c5d88bdb177e126c2838b48805f004401780810b06161c2bd8519007201941af974512da141c0cd4065805e14642bd8d5d0b0e2ce407880810ac21fd43bb8065199237d49cd8c9706da4ca2032c0390a32020401785d10a861fd42bd8d5d0b0e2ce4078819d02b2) (q (ReplayFast.packedGroup 6 0x3342d5804d04920b84290832d033104c60af81cf026a22c40b94119969a0aca089c1930051042e4d1802881df0da41e380a681cf52441ad40bf87e24522059c5df06b5025e38b8096815725440cc40978e160752034c06902a9023e0e781d9083a0722038c15d03ba107411b4009888a0024002406189f20012021d2a92c8100ae03880048053025c55d83b1011e29740148ce714d500a60148aa700560ab4556402b808615a404b8abb011e29743b983b106f600ac16c928d0202461a014c0971576023c52e877307620dec021802b05b200a45088185155a15bc946835f020217a42c785c325322a6424f8912805300ac0478043023200a455b811b029a025c55d8a5d0ee60ec41bd82d9189a03bc40a97ed155a4b6414680612df25cdc949811d000a14cc02c86850ae258cc54c93531545023e0148ab700560c240b44029876200a455680612ebd00a60218789023200ac0fb809715760ec401582d9005209acbc64029812e2aec1d8826b008600a414c828f012e2aec1d8962914225584535930101520e743a9878908760464015831f0bc6066416c856d213e3f3413a82b501f207b481080bf1e363a2c5268aa3004a095c2c68c80808727e407389f900560c4c0b4402b8086025c55d802b156e1dac1d88a4d06fe023c5598061155a066432d80ab05f6588486b975d02ee3d8411982412a2a413483590f9200e245ca9b92b909b20e4ca6740ab8a22010a047c2570761010e1d88a4d0086178c030825718f9010e508802b036a2ada015c46d012e2aec1d88061155a010c52e802b13f2023c2c38aa7230e23240558a112aba19e453584e907ae042c5158681134a0314941976481571444015c0ab154e025c55d8061155a0ec4015982b14d500ae0598061155a02ac5539187119619a42e0856f0232010c52e877b07620e74176802b25020aa428d874d268e00145e8841d0d020ada059c061155a02ac5539187119a4b641d8824d142102ae08c806101560ec4176857b0b9e14340218a5d0ef6018455680970bc2051c089891f02fe0f54526852b02620e74651946d016504c61d8809715760dfc53585b326360ee409681af0b2222640988247111e0cc20bfc14707620bb40218a5d00c22ab404b8abb02fe29ac2d9931b1812170c074827f153105fe08985e1073a2e52021c04302d328ac085c6910761010e04b8abb00c22ab408589f902d2023c553856326ba010a047c9f9012e05fc0478a1082d3025c55d85910b1e240c20b410b8762025c55d8ce714d6053416d86810ee60dec0308aad0ade4a34bfe810106be12f48c385e9154e16fc2e1857b153227bc4b5889f0a82149c3dc40978762025c4fc80e700265d7a073c169156d025e04b8a5d076229341568aad0ade063c46488cd110e231c96c946b04ae2acc085856f2d220a44073418f855a2ab42b781190bd216fc17f82ad155a15bc1d885e90b862a640c78aa308a616fc8c38aa7012e29741718a4d06ee03a407a8955265228442d997630549063e1568aad0ade17a42e18a99230e2a9c9b8809714ba13242628ab3000a3054085c013156d025e04b8a11055a2ab40859350812f042c55b817f13f2061404b80288217004c23640b5880a001204bc16901560e8c1d8878908760974535810b0f1205a405583b1074610ec12e85b3016a1f143df8a6b0f06178455689f905f646449be8097025a1f4c44c889d0b22170c1ca831f097a223c96c832f153219dc4c98291046a33c40024169831e05fc1cc402987620bbc3c481190aea05a41568aad01564e545538b6b15760e8c12e85b326fa025c11880b50fa6170c1ca80292bd24fbca5784bd29962a620b4c169055a0db408c83b10f122ab40559395154e097455d826b86fe293212ec5cf0a1a17840a6825d07864934b89825f18da0e54377827707de276a0b4c3b114d6042e1b88a4c81935f8c364408f957627e41d88169019229ac047835906161dec085891104d60f32064c5cf13f203dc06442ad80c211b2080c1011192233444392d9055a0a3494b449fa5b25fcc4f7449d840608044b34367996a438a124cfe907f507f612481fc8487090c1b3401d8e6635b4082401180220072249c0112aa110ae008842a808b004402240a58022029216bc01105ad124600884ac85a70044169433d80220cf2246c011168d11ce0088c9c88db0044248446780222f2a19ac011066911760088bb288a30044538443f8022215a19bc011066d10f60088c5c887300447f14435802214da219c0110fad10be008892a841700441054415802222fa17fc01105fd10460088ca48817004444544038022302a1fcc01115f10fd60088bce87e3004436d43ed802254d21efc01130f90f56008959287a300443f843cf802213521e6c0112aad0f260088e30878f00444f543c580225ce21e1c0112e290f060088c7a877f004467543bd802233821dac01116e50ec60088a7c875f004467943ad802233b21d5c01118590ea60088b0e874f00445e243a580222dd21d0c01118e10e6e0088cee872f004458843958022203a1c8c01119e90e360088ce8870f00445a2438580222f1a1c0c01117990de60088b0c86cb004458b431f80220c7a1adc01110150d56008880c863b0044685431980220eaa18ac01118690be60088c2a85ef00445d342f5802230ba167c0111825) (ReplayFast.packedGroup 6 0xb2a197c0b509710cb60c08b6e82231434088432b84ba02d400242a9816a12d2014c2a900510a9e153802880eb01d4014406180c200a203cc079005101b6036802880ef01dc014431389e600a2185c4f100510c1e26d802885ff139c01440d381a600a206ac0d5005101ce039802880d701ac01440bb817600a205cc0b90051033e06780288303060401442fb867e127208cc36702f504562ef8118808f045402342858f960a1210cc219001d0bbea1b800081cb1744072429b8ef60a6a105c20b02dd0bae2d18bfa85c7124c21e42db8826162216ac41307f50b4e209868e800b112400242cb8882001215dc44300090ae626f8004856b10c400242b387ca0012156c3e900090aa62768004854f1384002407580ea0012152c42900090a663418004852319fc002407980f20012147c67300090a361f38004850f10dc002406d80da001213cc579000909be204800484d7101c002425d8b0600120b9d5490b3d0476176811c826b003c1138173030602140078135011a1ba43e8835a849b0b940a8839f22f908de11b8e98821f043cbdb424b8d0a00120bac6e702e9062e0c58028823b04744664249ad061c2c38a90ee81af035c01442478b5e059a122c2b914b109061a8821d04263b7211fce4d0832107c725423ba0e641b420d8e4e8437086c0074237a2be10748a64233a2da3a8c20e915484630f441aa422386be003a110c027173a08fa10fc00f042a106c10dc21f05d508560138f1d043e086a107c23b1e7507f61e282d483d71dfc019801b04f20f8c05341df85da5fe208ed2d927624ecc08e41dd88e605ba0e7c7290e4e413478190e121f243ac016846308b1072655481a0837b03840dd87b9254e5bc20ddc57b195d06d61378fcc83671cbc11341af8b0a00120d6c2871d15067e16584c109960e94984800482a305340a841959d36106c8a741938ba25f8c9c3418f877605ea0b7c16f085e10520c2d7e32ee905be618836f082903ce0e281c1079e0da49d380f3020a4d240b781070ed235a4b2d8b3b2ffa326a079c9cd253a0e54af493e08147177c0794087814605fc04387150e1645bc14790b282ff0624b2d40a3884231640bf870f204e3a747c280a31e4905fe00090b7051e45d20bed0d5025a0a3c8424179929e0d6a0bbce251f0210747c34081810239020aec31f02b905b67c68f2d2066519c0b4d7070005057621f813882ab1e14494413982da39d2098c3612c06174424285b10b56121c1ca863308aa0d6c4a8977f022315ec8fc8962814b1e844ae95e70f9a1d2a003c00720ea3c8c8128003045e483443b80a481fb0a3c85740ad8ec241d484180ad20f102be3b08f231e4e3cbc056c7192d9102960fe835904c100960128003106e20b40528ff508b240ca052c1d7145d025e0958111015a049438c951481230b4c1b48091014a08d2048c2a3014a316438c81a680d3111c002400f80d200040aa97e3001e001409881a10122088439680af0435024608980690342003cbf180010052057404b809107bd025e2e78b870af60e52048c00f022600a403497e303420574002800102aa04e404880970f420e5204bc00101fa107404b41398052062c089806903420004007813100525f8c0ae84bd0f9a06840818f7b06b661fc0c08161033e0c1c09c83d282bb040c082817d0ba201bc1ca818b27ea575c1ad85ef0f9a0c1a098c00f000a5f8c034800102aa043420d80978442086a007d7e3001e002431680970d0606b204bc0690052003c06b81052fc600240008d6d012e062c0ae400fafc601a40008155005213e4270800f031604c40aecb3b147a0aec176965a8263000407e810501a608840ae821b02b6092c24093490379024618b890a801f084401484e109f201a40828001012207bc04386a714ca01fc007409180d2000401484f909ee021408284e10122021c9a481f281231a141ca4069826205e4ad48179000a01a4048821702d210740bb4179826200a427684f90689024609880910e5200a42768344812304c4394806906a60d1c014834508f63afc539847f09e2136c23e869d032a49a4042817d06b607a43ce87ad2bae524404882a302b20cac6274091812205e48fc80cc82635f8c0988d7d06c1057e5a78360826304c4034815f068905de0b98215026905a610d821503bd057e39380d082635f8c004406980d223ba007c00f036503ce3e4814d127501a60af8029026205a427c80f3000a48ac034416981ae35b439b413182be00a4395813082bf1a840148e6101ae1ca475f40f388fa1ca439580f2827713ac00240f389d60c6c00240db8fbe0d6a043c70b0e2a0722020c0db0e560004392813b00521c1427984f924560014038808f008205cc0f58087005a03ca020c04104760a9c252415d8436228c11f413b81b61cac00080fd027600140aa841d005213cc110922b043505561108172827713e401440db80125f8c06d413181ae398400e40db8012044c01480db02aa48ac9e185790892154c1a791c9082600ec31c80d703020ff44a4825b0f7a03d44b1805d012a04142e9871d1362253c3a4844b008a04c41078319079e088c11a813b045609140dd41559036002206dc81b2fc62c0c36481050d4e035c0498867007604f40aa8f9105c2036c0c58d6b01f50556bf18181007618e409e86c928aa1734a7e88951f36)))) (q (q (ReplayFast.packedGroup 6 0x472c20583d4833704148e583308277062c15987cd0c7200ec1fe881b09de1b2426c813b0532041439c8331195a06bc43386a70b5602ac3a58e59036e066c3d2953703b607ca0eac35908b906fe0d780d70efa47e20d7c1270912115430b418d8382070c4ad8a9304b20b14163418780c200120bcc3c9029d02ae4df80aa8127041404980d682833a940128f2c825f01940bd8b7f21b503e61cf8052813b061c0bd406580ca391404e80f9044e39ba07cc00b02fe1c2c38a8e71031a39b2005ce0f013a01947228705044e39bc0a080651c8a02741138e6f1c1e117c232800b1cd618e401d849900c10276707821d025d01960fa821901f207d404e8d7b020a1a6c319818102f2193c30b81af00a601942258311123a4f4414580d701462fe20d7c12f06420c941938e67137639520bcc1f5020a383c04e818d1cda230c71b8e750e3a05fc38c8e6b0746034c7348e1d1aee561207cc1f5013a0634097863701f207cc32781050d361f6c0bc8e5481f303e4737862f013a1a6c0c68e6d2f06383c715808d28ea20cc906921f10ee06bc4618e3711d208bc0c0818b0226387413284350e3239aa0d7c12f2a56193c70e87db035e07e207cc1f50d5e041204ec0f91cd639c40fa8e0f116202340e981bf10da483404e8023055d03e673881f51c1e04140468633037e21b4906809d0006008c016845f1cd2187424c8e6d00c203e20d7c3271ca9063670781af1cde04140ea818d1cd50756316812f043a190c39183f71c3a022c73a83291cce0ecc11e820703aa18749068e6910ee198413081d30d15081e22f802900061a2c90681d315fd06be0d7871b0d36190c10383070df9081e313871b2a050756097821d2b0a3a4c734802326b506be38d8627025e383c10e81af0006117ca8141af9c1e035c73a869b0d2620cc90f8e67025e0874a6d82271c8a38d419288d8831b1c5c0bf87211ce9061e11f823a8093061c06b80492aa655a419883cd044d061ea958b67150a0cc20bcc06506a5056e0c6841d04110006000815b041a1a5417941638c4e08c4338817901cd053e15580f781ee053a095c1870e1e075208bc71d0e4e274c68240e781ce0e52088c29105720caa07ec39506b609748da40f781ee0c3207cc70f02fd03de1928323208503b64ae828f05b651da071c26b054a59b204dc30102fe026c324864f19ad026e03385213036049c30586030d9e05fc15980f701ea03a4286845f0136191c322864305a64db40e980e309a2131c0768181171a0e6c597940318d6014a071d02522ca37dc2af80e30097012c8fc80d681c73c8c0c08003022e20dc15081628137019c290812702fe0acc23c811101ee03e428681af1292258c66b981b02fe193404d81f701fa13442638d530172038a07ed167025637dc12280fc8137049c30586030d9e05fc04d916702560a54875409b840e10fc0f980cf044e026a103c71921e106bec0d817f01d2005420781af0c965524025855f12be102c0fb90f11cea107c87541af8c16180c32a936d0e261e14076840b03ee43aa033c11101f2173409384852bae171cb0192bb08a6258c13c81af050e019c0d9806b055d019e2a49603024e183400482eb040e1b246af806685d705fc1ca8237058313442638d52850f071440941afac06258c01e85cd02224aec13c85490b8e121422985b92eea575c07b80e9024e182c301845f0c92190c0d786430c92183410386c90cda1bb20d7c17f0d9e0e54169837d03a603b48128f2322ca05a425240ed89a2131c0c08b8d073635546a880ed165d044629396030b9a12142d581270c1a52bc4b1850d0ef2148c025811101ad049e3068603024e1d942e68a01090e149c0b34127890e049c321860d0d8a182c4ae828f026605fc30197e305d607bc0d183d505aa591c5008cad081609fc2d584570a42257ca3b4127afc61b140d182eb0c0617445008489266a09fc2d5845705820cc4325864d024e14840d782d501f60a1c6b580d6824f157c40c895f024e011ca40430182260e52160c60b0c061de40cd8ba503da041406b8d6b23f2017200dc487002a006c22b91a3146904ce277860d0c063b8c1eb83310266192c3268199090e1b14bf18a1900760bac1f282d50b9a122418785ab08ae157c40c895f05160c0416043e584ba001416581ed056625321ebc66d0d890f56b4c871721cd03ce0f480f2835f06bc2be82d487a70da41e78701020d0f46135828f00d10f363198f7e878b09ac00243bb8b2a0d921d8c25d07290e8e38f863308fa540a13ed333002e0144026827d048a5aea1cec2250e6205fa1ccc00502f609e49e143938c861a2a1bfc26f009600121bdc22703e20cc2050c30901410dde39c817e86df0a640bf4353864e014a17fc2ff02fd0cc6216832d8e6605fa0a7c14f00a50b8618982e0848f168412341e180b2261426581e1084d052e2bd8352827f0c2456c405380a6044c664818106620cb45b78d131986052c09f4121824205fa1b5c29102fd0d9e09d8733019205ea1aac5a506d50cc619881811715061643381850d910d4e40d95bf2f0652d2198c11319910cb60c58b0884af05fc1488330829706040a582572e4e2d420a5c16f02fd04fe2e7832d1a4a03a40b3813f029661620b7c01302dd042e183810b01ad0d46030817a869f01840bf4347802605fa198c2b9016a) (q (ReplayFast.packedGroup 6 0x62ca3d83e301ca5c4c0a880e123ae06f2072c0370302204c03581e712c61f3407740db86425dbc14f40c1800e089c2434005800a03040bf8fdd0c4e03641138005018205fc7ee862701b200940b285d108be001c18184852eea0df42d88a9b28f6300c0a040d986c60342060c29901821cd4064815f0d91030605b8bf0800b044c00280db0662005406c80c101b6174412d818b25cd038e1008052800b0054036826f06ce0ec400240db80ea0ab40bd40d98a8a177c2a9835b01920b2a060c5d112920cc493480c10b6e5dd40c28eb5000d03064a4833110d205ec03c88128173103405d84b481670c4c05980b7afc6001a059c5d1113e1214243871d1b820342056c0290ba202b41b084852eea05642d884530bae01fc321817b006201e40d840af80a62ec41c48b48815b02b401485d10912219c50085b1024e175a056c28d1c42001a050c17900a502562e886c3172d01ee4ad8942802b1cdc00a406180f2035a023c6310c560cc2022cba50eb2185a015c28904020bec1cf807a803709c4134401599ae05fa009c7150249001e31c803b000e126440d80150226004c9d08299056a0e540bf9503003600966fb87111c05004e0898015000e547c01d863907fa4f0c012849904f2062c40d813d002659f4a81946126aa1a74023806104de00ac660828102a206040298369008901864a48942808f540c0bf8047129249ac2f085570aa610d407e8cd6808f09e4137802b01a60012022c0e7029d004e00a8007278618e401d849904f20ff440d813d008a004c8c2825b170a01841bf40458aa601e40c3401382b2001c3de80150d82044ca8f803b0c720ff49e18025093209e440d804700c200141e280450ab226c40c08013174a2a5c14280a0808b00ec31c813d000a0f1406b826f016a008404a85bd129e01140714047893201e200dc639007612649e183fd103604f49d082992d1a49ac0ac92ce802b044c40d8105003600ec31c83fd000e4f0c0128499002a017405d826f008e4e841478299056a0e548e58fdd02fd011e0698398802b18e401d80070932006c40d80d700c205fc15382a50c3a04140c083fd2786009409e8047013600540108cc107a5005609e86390076206c1fe80072786126413c801b0302041406b861d054a0a9c03080470136177c0c58015040a474412d895130461ef4a40829b009d026e2ef8099029a0d0c168404782fe0d6c04d4025802e03d412d401b800e18e401d849903b5001e40d800700d6009413f81470b7227bc00d8007002e18e401d83fd0316206c02380af195a00a4089810b05aa02b4c0c804e815b09fc2dc8cad097a051c14189ef002a02b405983950f420d6c19a80f303e502ce082828313de005405987010fd502ce4f7801723fe09fc0a3828304160c640da40ad87d60d6c05640af88fa035a056c17f0ebe026e37f8224808f001c012827f028e091c4f7801b0c7204f408980d31402089c36180471432013e05780c0808f013c02991f9078e02ac13e814e804b001c0c593390566149c00d80170c7200ec1fe881b027a0564089806b0216009406b8051009a026c02386c3137e3fa405980d8808f18e401d83fd027a32b409381af033616ac3ba9564804b206c03580170076042c0c5933905661484293817f08be18e409e847d08ea034c01285570bbe154c1ad80570dfe07a4112402580d6041401285bd0d5202b4306863b081e07142af8cc10172011c05b80db152d02e6082817f03a6482c4ae8ab5072a102c0b6870b21ed02b60bf894f23860d6c06c94e7044900962ae85550ab229a42de8cc103d2079432886a9174a1e1a00dc00703160b8499c82b30c7200ec16a86c91036041426c84ef000e005c1fe818b027a148400d860f030210d40998cad0b5611540df87030871006e40d800700d60c4c06b40078c7200ec1fe825b000e0b544b1845700361b241898cac803700ec31c83fd04b6001c16a852112c6054c4a4818b103604f4012801b044e031c06781810226006c11380c70d8605fc07a80e90172026c4df80d906b602cc072894f015a1f7c3e487e1235219c402987b905b203dc0958719069903de029835907760f047ba92cd053d036654b920b24cd026e0bf8395013605cca738cd6804b00ec31c83fd04b6001c16a896302a6062c40d813d08fa035401285570aba0394082820102260604a4080ad01b202bc04240d98612499a057c1d500a502b61ca835b027e253a012c47d061600ec31c83fd04b6001c16a8963020a0804102817f01ea14844a4881b027a0604085802505c6039405686ff3102200c112874507b65592056c17f12a2253c6459477044900960828201040a05fc1ca80ab06b602cc2af8c8b01ca0f6c32387e1027e0f3c0834007805200ec31c83fd04b60acc06f813b08be206c0db82270d86076c00385450bb6177c2a985dd06b600146cc8d8303d21be40124007807618e41fe825b0566037c0c58949027606dc0ed80d7030211e407d80d90f9a206c09e88691ad6044c361822708be074c24780b526da03f404280f70fce2f9c37d87cf23e60a2c5b0926107ca0c841508007015a02bc0468003106e20cc41d887d243e22e40ff84d30bfe03141398c11217d076e03c881a836f00ec31c83fd04b60acc06f813b03160dd440d8127035e4cd4433817f0336092c905810503f6) (ReplayFast.packedGroup 6 0x14a070c70513e1036e38283de81b31c1493540cd923a014a064c9b102fd031e1448052818b2fb402940c18786014a05fc7052cf902ce4ad8052815f097c02940ada58a014a055d24d00a5029e2258052814b1c149a440a38f92014a050c6c102fd0276396817e812b1cac0bf40918e4a05fa046c71f02fd021e38e817e810b1c6c0bf407f8de605fa03dc68102fd01be378817e80cf19b40bf405f8e0a1bf202bc6c702fd0156394817e809f1c9c0bf403d829a014a01ac27700a500a61a08052804b09d402940238e0a0d6a00ad071006a394a007c21b042a068420e872d04410016a188be48007000c002831301aa003c0118029002a009423e88ef04c5009600a821b083a5f8c10a4015842e23bc1104003809e0014003818b0ba2034c06a8023062605fc183800300de1cf408293f5006e115400a86ab004a041c12f8a5100fe1bf432687cd22fa06c46608962804b00140018105000e1cf4014831300460354069806f002a1aac22a803702fe0c1c1cf802500fe1bf49a48491036218ec0bb808103a611ac25094672e0e5612012c015000a000c08280070e7a0c2c189802301aa062c03786ab073e0e741ca8025066a1e8cbc181f3066631bc99c81d0804b001418583130006008c1ce8395002a0414003873d01aa034c0c5806f0d560e7c19f85ab0b6200dc0bf845f2bae4ce406f802504921ec408d94a703a6021a012c003002a0414003873d03161aac1cf81df0805000e002818b000627bc00a81c701450056002800701aa008c189817f06160c1c01e80288007013c0c0800506160c1c18980030dfe062400a4003809e0014003818b030203540118029061612f40018085001b056c11a4003800a0c4c477804f000e062c0c080d301aa008c1838029061612f422f800d010a0c6c15180712b420cec0478003026a20dc0eb973c801b06041b48633000a11dc0c585d1062605fc00681a32eb20092006c00d0bbe06c412d89490386071c5f0400d801a07040d8404f800a001c0c080d500460c1c1898029061612f402a8057000a0c2c0148313060e008c06a800700aa013c1b6873d020a1aac9a4843280af0db40bf88ef05ca014c02b841129ea232445a831507221d9c14f405786e60dc45ac403d8dfe00f2027c36d0316060400280d500460c4c0bf8029009e015c03382e50cba014c075805f05ae0e241b982cc809f0db4002800703020354011830706260c2c0d281f3009e089c0378a0d0e7a1154355898704be072c52886fd22fa04fc1ca404f86da0b941e78309009d019e1b6818100ae0b94057405786da0014003830706260c2c113806f0e7a00dc355843300fe06c202ac6ff02fe00f61ad86df2ef9008e0c085d1000a019c003831302fe0c2c183818b01a6008c082848b00de28342d885ab08aa1aac54d803d122a015c02a8c55018a2d6202ac4210e16015202bc62d072a02ac0524055892a40ca025c2fb014d00f60338023000e4f040374023800a034c06a818b00ce06042e8830706260c2c47786c3018e008c0b3803d278217440b38525006e031c36184770c5a07a452a80a3050a0cdc4e689b30692257c323805700f500f60258525006e23bc3168007278207a401e803701c247fc3e6802116fa52d201ec05301de053c05581628047001418988ef01a603540c580670c5a06042e8800706160c1c01484bd08be056401e82d307261a2c30685bb029a077431681b127d64754011808501421ebc7cc849708b202340e681d9141606aa01ec5af0b6a2a6c0a4814d0b7623bc0c081a303de252401e8b7d2b7e01541ca87a10ce24a740e981dd01ce0da415080850546313c16482df02d206e2042c05301b60eec1ac910b1ee90156042819700a9019e22d800f000a0c4c2e880670246053424640678ba232c40824051845608d40d38cab0411013610180528097190c94e4047801e084c04e403182263dd2012c31504aa0e0200ac17f06b60c6405f4005830217440898005016605fc012804d06c21214bba81590b6216ac22980ad0bae192c3218031002a033c6b580cd00960b0411b81bb072900560c0804d06c2174424284530062001405985b102b25dd42eb864f0c8602b40128113008e00540bf845f01ae089c03395a105820142033c047002a1b2c1b083e3044e174424285b12eea175c32786430c96114c52886ff0b5605fc3f6819103fa0e5402991ef079e04a464587a3028605f40488719213100c6ad3803101ad01468af90251e4641d47c1865d1aee000a026c0050166011c0034025800a02cc0128047990e005605b8486800b1744060804702b200140d080d10246064c6af4005818200540028025800e580a00ac6c90e69001604a80c1008e05fc7ee86cb000e089c01b80c9055e001c060817f1fba1b2c0128095008e00540c5806b01ae4ce4028804d00ce3fa4a7380048193030402380370316258c15787cd01be174424284530b625dd408980c102fe00940238015031603244a280d90c1a1d2ca7385490ab201e415d40d981da185a064c9bf0ce2257412593e107b623c2023c5d102ce0d8450080470192036400340c181820394bf1836081cb0304072833901821a840c98a6481cb5f8c24340c18226062c0c085d101820414364800706c21214b01977508a6039409880d681cb044c08286c901ce00dc1ad83950d96))) (q (ReplayFast.packedGroup 6 0x462e185eb1192032c45a8011002a0e9c1c3980105ed00760018513020e205c0d881610662180c04d8702802b17ac46480cb24f20a741d498010599004615f82cf074202c41079496801f01e403b8009000e035400080bd0bc6042c0018181063e119c21f8242801b000c02c8001017a178c02183ed0302003423383b505f20ef41a38175077d00362e184c107520e944b9884d01d20b9c08383a08013000405e85e30012003406a80cf0066043408281031b82116c19882210d4e054c03c8f7f0c0618dc154905b022a000c69087f70022058418b400d8012000405e800d01ae043400e8181001e0dbc743400f8006178c265821f08ce348401d93a0801b000c004834f001e00ec0a84009800202f400480d5019e043400183cd08b6547c019863300f2085c24c84cb08320be41a5826c8013000ca8f801f2fc60254027804680030004111800907960002004c001001203540678033021a116c110815300c20842004c2230003010c0c58181017a0284000800d002a01140038051020a024c00481110c5a26cc02a843f00b5015631681a303d2012a004c0510086062c000800d002a011400380bd0bc60c7c0f7800906ee0ecc0c780f9033101460218181031600040068015008a001c05e85e300aa0c7c0f78009026a0ecc028818f099603e40cc823680ab06cc0218181031600040068015008a001c01e8111009e00e4055843f024e019c0644045800e033c00a800d0002010c01e8181017a178c0228055036610ac019947b1026079c0638199024e025c06483b70246056c875405580c201d44094045802a10ac0068181017a016c00a818b030202f4176808e802b00540a58015017a178c0c5812115ba094c5754015800600043bd8043068e02f42f1800d0142062c0c0807b0612015402b806500b201e42b58015060a04842f48acf168260dc5754015861201ec2e7857b008a048c0af815b023a0052032c0070221015608281a50346001c071804b03ce0442006c0010086028406a800d00ca04fc0d2861701ee0152032c00d029601560068347017a06040c582ff0bc6048400acacf16622d040ba8aea801b010c05e81810316000406a80d3069e178c00380a1007a03040cc800d00ae023402a977d02ee057400a86170033089c093401583a618ec0e18081036648d400a400d817a178c02181810316000417f80d501a60d3c0608199000e0284082800d019a00640e981a50346051c30b863b00ce05dca898080803310fc18f961500a100360018099007a4fe43b08637014e1c0c2e9812f073a07bc13340018006006417f8043017a178c0c080a1001a062c0fb840b00ca041404c834f0ad612f4a7a80d301aa001c01e81410bbe028c2e9808506da027431681a502722a541d9809100010276051898701220392042c8d511420ee4566808f020208a43b68d6280cb015c04a808d01fa050202dc24300a3000c02840198006001c0c5800d081607dc0c080bd0032090c028cd4500b62e2200cc0070316003420581f7030202f402b81b30072044402c8033036201e4566808f0032053a01cc085025500360c0834705160e0c0c5800700720354069800d01f6027403d82dd21ad00361a7800d023607940e9806500a238eca8a8e1e80cb44fc80d8f770122544c320913c80a310747b99515202d003600683b700ca0adc20e90cc8073001c0c0834705160e0c0c58039019e51ec0288603034a311c08d82dd07c10146019947b07c606c40f380508073058c0c781ad01f601ec3d093c105ba00e4096414183320e0c14590d6825f416c5b6839c80a301441db83e08223002409a83b700ca04bc20d8118817b044c0c08b9900060604158818b167200c40a081811736315405e824f024102f62e78141006235bc1768145008600f40b380e9017a094c1dc8be306be028408880070ae6579c94987590eb6325c0918616822301e408841458282354c6b7817518a9028602680a10209003e06a800f069d05061a3800303020ac208fc0e9023e016406b410b84ba095a047c483159d010e089818b0302010c085808f1ee9042e0a08c6b028206040c581130216010a0a0c18103162b3c0c0818b0226010c5cc808f06b20592021c00316b205140a08aeb1892010c62a414182820dcc22e410b8006044c0c58b2b16720d942e1849b2ef64a94598810b167905961b8800303022c720b1c36b0269010e021933082170bfc0858b40811f000c1c6807186ca0a7c0219672808340bc81184691da100061ce808f00e20104000951503ae060a0adc0030996056a0afc0030ad62b542f6815b898a34ea0a9c003083208540a8c639093104de09b8296829f000c5c4822d159d043600182412a3e04320a6c5db0bbe008a007c00f02fd014e38289148097012c02941498e0a0e4a015c02b00a5026e04d8052828f0634029400b801605fa0a1c7051b350446088817e822f045c0bf414182fe0c840b7413d849a014a09dc70529cd04d61a8817e82670bec0294131833e05fa00ec01d02fd0106020817e8257073c0bf41298666014a093c28500a501f6382807c824b1c140c44123880205fa087c17f1bde014a085c4b302fd041e087805281fb34fc02940fb88a205fa07bcafd00a503ce4e9817e81df1c141a240ed9526014a075c2e900a5039e13d805281cb072c02940c38186) (q (ReplayFast.packedGroup 6 0xc7400485191eea06040c580170016000400e800302260422001c009000214647ba40018002017c000803b0006013c00280a3009a04f2001c017007a000c0b3818b0b9e00441c540038002017c00b8009000a1ddc000869b015a1a7c0098055119222d40014005803a0c72001c017053e0c5402183908003005c00180470bc6001400780a30002015446588b30036170c01e8009004e00ac238846f089a113c2e982f507b208441d5824b00f20062001c0170316060402a88c9116a00240828007001a035414f831500860e441538015070200441c595c12bce000c094400d8bc600140078105002e001c0c5818100aa233496c88af119222d40658009053e0d9418a80ff0ade010c1c8800d01ae047c02c83552b820aa425a838b07fe3472006c31503020a7c02680a3001202a405d8171001a0db41e09491015e00d401286f70c2e06a402e4005800a005a004c113001100760c58365006200740c0829e803b012c18a401780ae005a00cc2a70655004e153815680071ea43d28003009e18bc01c800700a218bc010803b25d650c427185cf02b20112001c7a50342001c3d287a900061eacadf94170032004c01496c11fbd006605b87a50f5225bc001839d0f5656fc2718233107e01a405a801880072b5c4b787a50f521e6c3d580332f0632dc6a7800300ce05ec00e801f0329000e0898105006e0e7400184a709562744034817701be08cc28a84a100b6022c1ab40038d4e000c1e88018800b0014082800708c200b402d8f1f22aa18b401191570d7a03740298f8117de123c153808b198a00fc032883303d220f41618040805b0014003835d08c204140168f2b0052008c7938f2d0c5a190c55a8053054e0f64032806103de585445583b7071500b600280070d6611840168469005e034c06a8f8b17de331401f883710be20b4024916d0466078c03140499c0218b40358049205d01ae0eb84a5145e01948bb402f88d20014003846106ba041406a8bef005e07bc87b83b700d500be002800708c203545f78469020a45b41ce8233054e00bc81780d318ae08e47c5406b8c5a07bc0f490f705de40bc14a88f322f245dc3a18ab480cf08dc0bd4001829a0002029c053000101960a480008027004c00040038002000c0a140618276000202fc001000601f202dc46b0001015e092800080ab2764000405193ce0002027c00301de0002025cc63000101260708000808f000400180da808b000400180d8808758dc000403b800602fc00040398002000ca9e403380061ef2017c0a5000100ae128800080531c5400040238e160002010c0031d22000200fc7170001007638c80008037133c000401980be000200ac2550001003e0118000801701c418a4005800607240684001800202f42f1800500160d1c0c0818b033900361c7962e801702f42f180010013060422e4005800600140048001017a178c02181810316001c00680150032119c21f800b001e0d3c09a8243044e00e2007c43f000e178c2658011001e173c06293c102ba0464060819880330024003818b0302000405e81630296005c0088385072e0bc4007401780060e3200ac0030012001c0c58181000202f416c831f02c6052c007838d00234dcc0788364801f000c1828385057a2d8c1cb400d8302000405e800d0612178c22e400d8012068c0d28043001a1e0c015400d8012068c0d28043007a0604002800f020a004400680ec802300240d181a50086041409980e301d6000405e80cd0efe1d34c2f8021005e03a407a801c801f068c0d28227024e0324006c14700ce07ca002c01703da000c004800d00ae005c03c80430142004400a8181019e035400080bd0bc600140cc846703e2079c265915f1f06293c8124005800600240068057002e01cc03c8499017a15ac03581d3008602840088015007a062c0c086af00b200043c480f3000a01ec00d80190192051c31d81231046003c04381170b86132c56a96c50ab60ffc2a988cb119a1ee44a68155116622bc6c685cf0052109421189630b7a187c1ee8089089a198c238809f11c5007647a838a8037015c00d80a70186039a00dc07b0386208c04383f2802f5d04006401581f2043a008c18b017a178c0c08001033a062c1a381f7000602f40c080010bc600241a38467001a062c00880790996015c039849903a6102c06780d50012000486c8efb1eba006cac24011819e035402c8009000202f4ab58293026e004400a923f010e43c48038a4f1ec1005626084cb0b86178c098832f109a0ea2008c0091ffe43ac7ae9515009e438a006c18b000600440068009000e00cc06780d5000202f42f18181002a020c00b80b9294a0d5403f97831a5e06642308466802b00440048043020a038c01980d5014201ac0d281e706f6008403f806f0c2e039c0f5828a802300340048043020a038c003803301aa000405e81810316003c00881ed034a079c1bd82430db224cc1d483f907ea1dec0254011800202f40078011119a2b52008c0bd0002003c2e1856b019e035402c88af25b200441d483a7074a0bf407f884d075e047cae081e107590046499932f0db2195c196400f80060de41da82f9077a02c40b5400d8012010c08280e30066033c06a80590142000405e807700da01e40598021001e00340c08049003a000c008833d076a0be41de80b11e75) (ReplayFast.packedGroup 0 0x57003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39493 : (runProg 6 (evenMask 217) (s39493,get4 s39493 0) p39493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h78 h80 h82 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3308,Z7526,(R u1 Z3 1)⟩,⟨Z1076,(R Z4773 u8 8),Z1076,Z1076⟩,⟨(R u43 Z1789 43),(R (R Z5486 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z190,Z3563,(R Z7631 u64 64),Z190⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z4868 u8 8),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1986,Z5675,Z1986,Z1986⟩,⟨Z2672,Z6853,Z2672,Z2672⟩⟩,⟨⟨(R u43 Z522 43),Z3861,Z7771,(R u43 Z522 43)⟩,⟨Z1444,Z5003,Z1444,Z1444⟩,⟨Z2099,(R (R Z5781 u62 62) u126 126),Z2099,Z2099⟩,⟨(R Z2838 u87 87),(R Z6999 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4412 u87 87),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1582,Z5280,Z1582,Z1582⟩,⟨(R u107 Z2274 107),(R Z6026 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),(R Z7157 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3325,(R Z7545 u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1111 24),(R Z4792 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R Z5535 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2527 49),Z6742,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,Z7712,(R Z270 u8 8)⟩,⟨Z1360,(R Z4886 u8 8),Z1360,Z1360⟩,⟨Z2022,(R (R Z5707 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z6879,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z3984 u8 8),(R Z7790 u64 64),(R Z588 u16 16)⟩,⟨Z1466,Z5024,Z1466,Z1466⟩,⟨Z2196,Z5803,Z2196,Z2196⟩,⟨Z2871,(R Z7023 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4580,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,(R (R Z5310 u62 62) u126 126),Z1614,Z1614⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3089,Z7220,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,Z7586,(R u1 Z91 1)⟩,⟨(R u24 Z1158 24),(R (R Z4817 u8 8) u87 87),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1884,(R Z5559 u87 87),Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,Z3716,Z7733,Z344⟩,⟨Z1394,Z4926,Z1394,Z1394⟩,⟨Z2051,Z5738,Z2051,Z2051⟩,⟨Z2764,(R Z6915 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u45 Z631 45),Z4080,Z7812,(R u45 Z631 45)⟩,⟨Z1505,(R (R Z5056 u62 62) u126 126),Z1505,Z1505⟩,⟨(R u43 Z2225 43),(R (R Z5830 u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),Z7092,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z970,(R (R Z4668 u62 62) u126 126),Z970,Z970⟩,⟨(R u80 Z1661 80),Z5372,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),Z7262,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3503,Z7607,(R Z162 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4849 u8 8),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1955,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1955,Z1955⟩,⟨Z2649,Z6837,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7753 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1417 26),(R (R Z4964 u62 62) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2082,Z5761,Z2082,Z2082⟩,⟨Z2801,(R Z6967 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4236,Z7837,(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5253,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2242,(R (R Z5858 u62 62) u126 126),Z2242,Z2242⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7136 u64 64),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z4732 u62 62) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6586,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3241,Z7287,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3313 u126 126),Z7531,(R u1 Z11 1)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z4777 u8 8),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5501 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z6717 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3575,Z7691,Z194⟩,⟨(R u26 Z1310 26),(R Z4872 u8 8),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z1993 u70 70),(R (R Z5685 u62 62) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2676,Z6858,Z2676,Z2676⟩⟩,⟨⟨(R u107 Z547 107),Z3868,(R Z7775 u64 64),(R u107 Z547 107)⟩,⟨Z1448,(R (R Z5010 u62 62) u126 126),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5786 u62 62) u126 126),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2843,(R Z7003 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z811 80),Z4484,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1586,(R (R Z5290 u62 62) u126 126),Z1586,Z1586⟩,⟨Z2294,(R Z6052 u70 70),Z2294,Z2294⟩,⟨Z3052,Z7167,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7560 u64 64),(R u1 Z39 1)⟩,⟨Z1130,(R Z4796 u8 8),Z1130,Z1130⟩,⟨Z1864,(R Z5542 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6753,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3635,(R Z7717 u64 64),Z300⟩,⟨Z1381,(R Z4894 u8 8),Z1381,Z1381⟩,⟨Z2029,(R (R Z5715 u62 62) u126 126),Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z6890 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,(R Z4012 u8 8),Z7794,Z593⟩,⟨Z1472,Z5033,Z1472,Z1472⟩,⟨Z2202,(R (R Z5809 u62 62) u126 126),Z2202,Z2202⟩,⟨Z2878,(R Z7032 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u82 Z928 82),Z4596,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1621,(R Z5332 u87 87),Z1621,Z1621⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3093,(R Z7226 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,Z7593,(R u65 Z117 65)⟩,⟨Z1165,(R (R Z4822 u8 8) u87 87),Z1165,Z1165⟩,⟨Z1888,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z6810,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3758,Z7738,(R Z350 u87 87)⟩,⟨Z1403,Z4931,Z1403,Z1403⟩,⟨Z2057,(R (R Z5745 u62 62) u126 126),Z2057,Z2057⟩,⟨Z2776,(R Z6951 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4104,(R Z7816 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,(R (R Z5206 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2229 107),(R (R Z5837 u62 62) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),(R Z7106 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4688 u62 62) u126 126),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u80 Z1670 80),Z5377,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 Z2357 109),Z6494,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3147 109),Z7269,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3519,(R Z7611 u64 64),(R Z167 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4854 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z1962,(R (R Z5661 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2654,Z6841,Z2654,Z2654⟩⟩,⟨⟨Z459,Z3800,Z7757,Z459⟩,⟨Z1423,(R Z4974 u87 87),Z1423,Z1423⟩,⟨Z2086,(R (R Z5766 u62 62) u126 126),Z2086,Z2086⟩,⟨Z2809,(R Z6983 u70 70),Z2809,Z2809⟩⟩,⟨⟨Z724,Z4252,Z7843,Z724⟩,⟨(R u78 Z1559 78),Z5258,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2246 43),(R (R Z5864 u62 62) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,Z7140,Z2999,Z2999⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4741 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1770,(R Z5426 u87 87),Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6620,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3255,Z7492,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7535,(R u65 Z21 65)⟩,⟨Z1095,(R (R (R Z4782 u8 8) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1833,(R Z5521 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z6722 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,(R Z7696 u64 64),(R u65 Z231 65)⟩,⟨(R u26 Z1317 26),(R Z4876 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2003,Z5694,Z2003,Z2003⟩,⟨Z2680,Z6869,Z2680,Z2680⟩⟩,⟨⟨(R u107 Z556 107),Z3882,Z7779,(R u107 Z556 107)⟩,⟨Z1458,Z5015,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2850 24),(R Z7007 u70 70),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4524,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1590,Z5298,Z1590,Z1590⟩,⟨(R u45 Z2301 45),(R Z6068 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3075 u64 64),Z7206,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z7564,(R u65 Z63 65)⟩,⟨(R u24 Z1150 24),(R Z4805 u8 8),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1875,(R Z5546 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6762,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,Z3656,Z7723,Z320⟩,⟨Z1385,(R Z4898 u8 8),Z1385,Z1385⟩,⟨Z2041,Z5721,Z2041,Z2041⟩,⟨Z2750,(R Z6904 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z603 80),(R Z4036 u8 8),Z7798,(R u80 Z603 80)⟩,⟨Z1490,(R (R Z5040 u62 62) u126 126),Z1490,Z1490⟩,⟨Z2206,(R (R Z5814 u62 62) u126 126),Z2206,Z2206⟩,⟨(R Z2888 u88 88),Z7043,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R Z4616 u62 62) u126 126),(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1625,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2322 109),Z6372,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3097,Z7249,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7598,(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),(R Z4838 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u45 Z1905 45),(R Z5577 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),Z6814,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3762,Z7743,Z386⟩,⟨Z1409,Z4936,Z1409,Z1409⟩,⟨Z2066,(R (R Z5750 u62 62) u126 126),Z2066,Z2066⟩,⟨Z2783,(R (R Z6958 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u109 Z659 109),Z4120,(R Z7826 u64 64),(R u109 Z659 109)⟩,⟨Z1516,(R Z5224 u87 87),Z1516,Z1516⟩,⟨(R u107 Z2234 107),Z5844,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2956 26),Z7124,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4703 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5382,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6518,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z177,Z3545,(R Z7617 u64 64),Z177⟩,⟨(R u26 Z1261 26),(R Z4860 u8 8),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z1967,Z5665,Z1967,Z1967⟩,⟨Z2663,Z6845,Z2663,Z2663⟩⟩,⟨⟨(R u26 Z475 26),Z3816,(R Z7762 u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1427 26),Z4994,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2090,Z5770,Z2090,Z2090⟩,⟨Z2819,(R Z6990 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z749 u16 16),(R Z4380 u87 87),(R Z7847 u64 64),(R Z749 u16 16)⟩,⟨Z1574,Z5267,Z1574,Z1574⟩,⟨(R u43 Z2250 43),(R (R Z5869 u62 62) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),(R Z7144 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u82 Z1031 82),(R Z4745 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1775,(R (R Z5452 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u80 Z2480 80),Z6646,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3262,Z7497,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z7540,(R u65 Z27 65)⟩,⟨Z1103,(R Z4788 u8 8),Z1103,Z1103⟩,⟨Z1849,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1849,Z1849⟩,⟨Z2522,(R (R Z6730 u64 64) u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7706,(R u65 Z239 65)⟩,⟨(R u26 Z1326 26),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2017,Z5701,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6873 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,Z3886,Z7784,Z565⟩,⟨(R Z1462 u90 90),Z5020,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨(R u24 Z2859 24),(R Z7014 u70 70),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z821 80),Z4560,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1602,(R (R Z5305 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u45 Z2309 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,Z7216,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,Z7579,(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1879,(R Z5551 u87 87),Z1879,Z1879⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6797,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z330,Z3696,Z7728,Z330⟩,⟨Z1390,(R Z4902 u8 8),Z1390,Z1390⟩,⟨Z2047,(R (R Z5730 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2758 u62 62),(R Z6909 u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u80 Z609 80),(R (R (R Z4044 u8 8) u62 62) u126 126),(R Z7807 u64 64),(R u80 Z609 80)⟩,⟨Z1499,(R (R Z5049 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2221 43),Z5820,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2892 u88 88),Z7086,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z957,Z4636,Z957,Z957⟩,⟨(R (R Z1648 u16 16) u64 64),Z5363,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,Z7255,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7602,Z141⟩,⟨(R u24 Z1212 24),(R Z4845 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z1930 109),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,Z6833,Z2645,Z2645⟩⟩,⟨⟨Z406,Z3767,Z7748,Z406⟩,⟨Z1413,Z4947,Z1413,Z1413⟩,⟨Z2078,Z5755,Z2078,Z2078⟩,⟨Z2787,(R Z6963 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4212,(R Z7832 u64 64),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u26 Z1520 26),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2238 107),(R (R Z5850 u62 62) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,Z7128,Z2975,Z2975⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4715 u62 62) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1742,(R (R Z5395 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6550,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7282 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z186,Z3551,(R Z7626 u64 64),Z186⟩,⟨Z1296,(R Z4864 u8 8),Z1296,Z1296⟩,⟨Z1975,Z5669,Z1975,Z1975⟩,⟨Z2668,Z6849,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z503 78),Z3854,(R Z7767 u64 64),(R u78 Z503 78)⟩,⟨Z1431,Z4999,Z1431,Z1431⟩,⟨Z2094,Z5774,Z2094,Z2094⟩,⟨Z2834,(R Z6994 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z764,(R Z4401 u87 87),(R Z7851 u64 64),Z764⟩,⟨Z1578,Z5272,Z1578,Z1578⟩,⟨(R u107 Z2270 107),Z5988,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3033 107),Z7148,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1063,(R (R (R Z4749 u8 8) u62 62) u126 126),Z1063,Z1063⟩,⟨Z1780,Z5475,Z1780,Z1780⟩,⟨(R u49 Z2491 49),(R Z6686 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3297,Z7519,Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3310,Z7528,(R u1 Z4 1)⟩,⟨Z1077,(R Z4774 u8 8),Z1077,Z1077⟩,⟨(R u43 Z1802 43),Z5489,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2506 113),(R Z6708 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z191,Z3564,(R Z7632 u64 64),Z191⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z4869 u8 8),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z1990,Z5676,Z1990,Z1990⟩,⟨Z2673,(R Z6855 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u43 Z531 43),Z3863,Z7772,(R u43 Z531 43)⟩,⟨Z1445,Z5004,Z1445,Z1445⟩,⟨Z2100,Z5782,Z2100,Z2100⟩,⟨(R Z2839 u87 87),(R (R Z7000 u64 64) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1583,(R (R Z5283 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u107 Z2276 107),(R Z6028 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),(R Z7162 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R Z7551 u64 64),Z35⟩,⟨Z1115,(R Z4793 u8 8),Z1115,Z1115⟩,⟨Z1859,(R Z5537 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z6743,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3620,Z7713,(R (R Z271 u8 8) u14 14)⟩,⟨Z1362,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1362,Z1362⟩,⟨Z2025,Z5709,Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R Z6880 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z3992 u8 8),Z7791,(R Z590 u16 16)⟩,⟨Z1467,(R (R Z5027 u62 62) u126 126),Z1467,Z1467⟩,⟨Z2197,(R (R Z5805 u62 62) u126 126),Z2197,Z2197⟩,⟨Z2872,(R (R Z7026 u64 64) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u82 Z921 82),(R (R Z4584 u62 62) u126 126),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1617,(R (R Z5312 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2314 109),Z6204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3090,Z7222,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,(R Z7587 u64 64),(R u1 Z100 1)⟩,⟨Z1160,(R (R Z4818 u8 8) u87 87),Z1160,Z1160⟩,⟨Z1885,(R Z5561 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z6807,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3719,Z7735,(R Z347 u87 87)⟩,⟨Z1395,Z4927,Z1395,Z1395⟩,⟨Z2052,(R (R Z5741 u62 62) u126 126),Z2052,Z2052⟩,⟨Z2770,(R (R Z6916 u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u45 Z633 45),Z4084,Z7813,(R u45 Z633 45)⟩,⟨Z1506,Z5197,Z1506,Z1506⟩,⟨(R u107 Z2226 107),Z5831,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R Z7094 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z971,Z4680,Z971,Z971⟩,⟨(R u80 Z1663 80),Z5374,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),(R Z7264 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3505,Z7608,(R Z164 u8 8)⟩,⟨(R u24 Z1223 24),(R Z4850 u8 8),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1956,Z5653,Z1956,Z1956⟩,⟨Z2650,(R Z6838 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3794,Z7754,(R u65 Z446 65)⟩,⟨Z1419,(R Z4967 u87 87),Z1419,Z1419⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨Z2804,(R Z6969 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4240,(R Z7839 u64 64),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1547,Z5255,Z1547,Z1547⟩,⟨(R u43 Z2243 43),(R (R Z5860 u62 62) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2996 u90 90),Z7137,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4734 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1756,(R (R Z5410 u62 62) u126 126),Z1756,Z1756⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,⟨Z3242,Z7288,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u126 126),Z7532,(R u1 Z18 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z4779 u8 8),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z5504 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),(R Z6718 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3578,Z7693,(R u1 Z195 1)⟩,⟨(R u26 Z1311 26),(R Z4873 u8 8),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z1994 u70 70),Z5689,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z548 107),Z3875,Z7776,(R u107 Z548 107)⟩,⟨Z1449,Z5011,Z1449,Z1449⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5788 u62 62) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u24 Z2844 24),(R Z7004 u70 70),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4508 u62 62) u126 126),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1587,Z5291,Z1587,Z1587⟩,⟨(R u45 Z2298 45),(R Z6058 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3067,(R Z7169 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7561,(R u1 Z40 1)⟩,⟨(R u82 Z1139 82),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1866,(R Z5543 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6754,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3639,Z7718,Z315⟩,⟨Z1382,(R Z4895 u8 8),Z1382,Z1382⟩,⟨Z2032,Z5716,Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z6892 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4016 u8 8),(R Z7795 u64 64),(R u80 Z596 80)⟩,⟨Z1473,(R (R Z5034 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2203,Z5810,Z2203,Z2203⟩,⟨Z2880,(R (R Z7033 u64 64) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z4600,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨(R Z1622 u87 87),(R Z5333 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2319 109),Z6218,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3094,Z7242,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7595,(R u65 Z118 65)⟩,⟨Z1167,(R (R Z4823 u8 8) u87 87),Z1167,Z1167⟩,⟨Z1889,(R Z5567 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2612 113),Z6811,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3759,(R Z7740 u64 64),(R Z351 u87 87)⟩,⟨Z1404,Z4932,Z1404,Z1404⟩,⟨Z2060,Z5746,Z2060,Z2060⟩,⟨Z2779,(R Z6953 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4108,(R Z7817 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,Z5207,Z1513,Z1513⟩,⟨(R u107 Z2230 107),Z5839,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7118,Z2942,Z2942⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z4696,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1673 u88 88),Z5379,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6502,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3150 109),Z7270,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z173,Z3521,Z7612,Z173⟩,⟨Z1254,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1254,Z1254⟩,⟨Z1964,Z5662,Z1964,Z1964⟩,⟨Z2659,Z6842,Z2659,Z2659⟩⟩,⟨⟨(R u26 Z462 26),Z3810,(R Z7758 u64 64),(R u26 Z462 26)⟩,⟨(R u26 Z1424 26),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2087,Z5767,Z2087,Z2087⟩,⟨Z2815,(R Z6985 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z746 u16 16),Z4280,Z7844,(R Z746 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5263,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2247 43),(R (R Z5866 u62 62) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),Z7141,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1024,(R Z4742 u8 8),Z1024,Z1024⟩,⟨Z1771,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6622,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,Z7493,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7537,(R u65 Z23 65)⟩,⟨(R u24 Z1097 24),(R Z4783 u8 8),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1837,(R Z5522 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z6725 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7700,(R u65 Z232 65)⟩,⟨(R u26 Z1319 26),(R Z4878 u8 8),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2006,(R (R Z5696 u62 62) u126 126),Z2006,Z2006⟩,⟨Z2681,Z6870,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3883,(R Z7781 u64 64),(R u107 Z557 107)⟩,⟨Z1459,Z5016,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R (R Z7008 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4540,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1591,(R (R Z5301 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R Z6086 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),Z7207,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3372,(R Z7565 u64 64),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1151 24),(R Z4806 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1876,(R Z5547 u87 87),Z1876,Z1876⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6763 u64 64),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3672,Z7724,(R Z321 u8 8)⟩,⟨Z1387,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1387,Z1387⟩,⟨Z2043,(R (R Z5723 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2753,(R Z6906 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u80 Z604 80),(R Z4040 u8 8),Z7801,(R u80 Z604 80)⟩,⟨Z1493,Z5042,Z1493,Z1493⟩,⟨(R u43 Z2212 43),(R (R Z5816 u62 62) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),Z7049,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),Z4620,(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨(R u24 Z1627 24),Z5353,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3099,Z7250,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7599,(R u65 Z128 65)⟩,⟨(R u24 Z1206 24),(R Z4839 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z1918 109),(R Z5578 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3763,Z7744,(R u80 Z388 80)⟩,⟨Z1410,Z4940,Z1410,Z1410⟩,⟨(R Z2071 u8 8),(R (R Z5752 u62 62) u126 126),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2784 u126 126),(R Z6960 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4192,Z7828,(R u109 Z660 109)⟩,⟨Z1517,(R Z5225 u87 87),Z1517,Z1517⟩,⟨(R u107 Z2235 107),(R (R Z5845 u62 62) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u26 Z2961 26),Z7125,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z989,(R (R Z4704 u62 62) u126 126),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5384,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6532 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),Z7276,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3546,Z7618,Z179⟩,⟨Z1280,(R Z4861 u8 8),Z1280,Z1280⟩,⟨Z1969,Z5666,Z1969,Z1969⟩,⟨Z2664,Z6846,Z2664,Z2664⟩⟩,⟨⟨Z489,Z3817,Z7763,Z489⟩,⟨(R u26 Z1428 26),Z4996,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2091,Z5771,Z2091,Z2091⟩,⟨Z2821,(R (R Z6991 u64 64) u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u80 Z755 80),(R Z4384 u87 87),(R Z7848 u64 64),(R u80 Z755 80)⟩,⟨Z1575,Z5269,Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R (R Z5871 u62 62) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z7145,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4746 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1776,(R (R Z5462 u62 62) u126 126),Z1776,Z1776⟩,⟨(R u80 Z2481 80),(R Z6650 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3263,Z7499,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3322,Z7541,(R u65 Z28 65)⟩,⟨Z1105,(R Z4789 u8 8),Z1105,Z1105⟩,⟨Z1850,(R Z5531 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z6734,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3615,Z7707,(R Z244 u70 70)⟩,⟨(R u26 (R Z1328 u18 18) 26),(R Z4882 u8 8),(R u26 (R Z1328 u18 18) 26),(R u26 (R Z1328 u18 18) 26)⟩,⟨Z2018,(R (R Z5703 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6874,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,Z3910,(R Z7786 u64 64),Z579⟩,⟨(R Z1463 u90 90),Z5021,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨Z2867,(R (R Z7015 u64 64) u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z828 80),Z4568,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1605,Z5306,Z1605,Z1605⟩,⟨(R u45 Z2310 45),Z6140,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z7217,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3380,Z7581,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1155 24),(R (R Z4814 u8 8) u87 87),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1880,(R Z5554 u87 87),Z1880,Z1880⟩,⟨Z2575,Z6798,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3707,(R Z7729 u64 64),Z333⟩,⟨Z1391,(R (R (R Z4903 u8 8) u62 62) u126 126),Z1391,Z1391⟩,⟨Z2048,Z5731,Z2048,Z2048⟩,⟨(R Z2759 u62 62),(R Z6910 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4048 u8 8),Z7808,(R u80 Z610 80)⟩,⟨Z1500,(R (R Z5052 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u43 Z2222 43),(R (R Z5821 u62 62) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,Z7089,Z2893,Z2893⟩⟩,⟨⟨Z958,Z4640,Z958,Z958⟩,⟨Z1652,Z5367,Z1652,Z1652⟩,⟨(R u109 Z2327 109),Z6416,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3103,(R Z7256 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z150,Z3498,Z7603,Z150⟩,⟨(R u24 Z1214 24),(R Z4846 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z1931 109),(R Z5583 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,Z6834,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7749,(R u1 Z414 1)⟩,⟨(R u26 Z1414 26),Z4949,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2079,Z5756,Z2079,Z2079⟩,⟨Z2795,(R Z6964 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4216,Z7833,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1521,(R Z5234 u87 87),Z1521,Z1521⟩,⟨(R u107 Z2239 107),(R (R Z5852 u62 62) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,Z7129,Z2986,Z2986⟩⟩,⟨⟨Z998,(R (R Z4716 u62 62) u126 126),Z998,Z998⟩,⟨Z1743,(R (R Z5401 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6554,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3237,Z7283,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z187,Z3555,Z7628,Z187⟩,⟨Z1299,(R Z4865 u8 8),Z1299,Z1299⟩,⟨Z1980,(R (R Z5670 u62 62) u126 126),Z1980,Z1980⟩,⟨Z2669,Z6850,Z2669,Z2669⟩⟩,⟨⟨(R Z509 u90 90),Z3858,(R Z7768 u64 64),(R Z509 u90 90)⟩,⟨Z1432,(R (R Z5000 u62 62) u126 126),Z1432,Z1432⟩,⟨Z2096,(R (R Z5777 u62 62) u126 126),Z2096,Z2096⟩,⟨(R Z2835 u87 87),(R Z6995 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z767,(R Z4403 u87 87),(R Z7852 u64 64),Z767⟩,⟨Z1579,(R (R Z5275 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u107 Z2271 107),Z5990,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3035 107),Z7149,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1064,(R Z4768 u8 8),Z1064,Z1064⟩,⟨Z1781,(R (R Z5479 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z6688 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3298,(R Z7521 u64 64),Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3311 u126 126),Z7529,(R u1 Z8 1)⟩,⟨Z1078,(R Z4775 u8 8),Z1078,Z1078⟩,⟨(R u107 Z1815 107),(R (R Z5492 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z6710 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z192,Z3569,Z7689,Z192⟩,⟨(R Z1306 u81 81),(R Z4870 u8 8),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z1991 u70 70),(R (R Z5678 u62 62) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2674,Z6856,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z542 107),Z3864,Z7773,(R u107 Z542 107)⟩,⟨Z1446,Z5006,Z1446,Z1446⟩,⟨Z2101,(R (R Z5784 u62 62) u126 126),Z2101,Z2101⟩,⟨Z2840,(R Z7001 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4420 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1584,Z5287,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R Z6034 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),Z7163,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R Z7556 u64 64),(R u1 Z36 1)⟩,⟨(R u82 Z1126 82),(R Z4794 u8 8),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1862,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6747 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3632,Z7714,(R Z272 u14 14)⟩,⟨Z1365,(R Z4891 u8 8),Z1365,Z1365⟩,⟨Z2026,Z5712,Z2026,Z2026⟩,⟨(R u113 Z2719 113),(R Z6882 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z3996 u8 8) u87 87),Z7792,(R Z591 u16 16)⟩,⟨Z1468,Z5031,Z1468,Z1468⟩,⟨Z2200,Z5807,Z2200,Z2200⟩,⟨Z2874,(R Z7027 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u82 Z922 82),Z4588,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1619 u87 87),(R (R Z5325 u62 62) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2315 109),Z6206,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3091,Z7223,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,Z7588,(R u65 Z115 65)⟩,⟨Z1161,(R (R Z4819 u8 8) u87 87),Z1161,Z1161⟩,⟨Z1886,(R Z5562 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z6808,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,Z3733,Z7736,Z348⟩,⟨Z1397,Z4928,Z1397,Z1397⟩,⟨Z2054,Z5743,Z2054,Z2054⟩,⟨Z2772,(R Z6946 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u45 Z634 45),Z4088,(R Z7814 u64 64),(R u45 Z634 45)⟩,⟨Z1507,Z5198,Z1507,Z1507⟩,⟨(R u107 Z2227 107),(R (R Z5835 u62 62) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2930 113),Z7098,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z972,(R (R Z4685 u62 62) u126 126),Z972,Z972⟩,⟨Z1664,Z5375,Z1664,Z1664⟩,⟨(R u45 Z2334 45),Z6442,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),Z7265,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z165,Z3506,Z7609,Z165⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4851 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z1959,Z5658,Z1959,Z1959⟩,⟨Z2651,Z6839,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3795,Z7755,(R u65 Z449 65)⟩,⟨Z1420,(R Z4969 u87 87),Z1420,Z1420⟩,⟨Z2084,Z5764,Z2084,Z2084⟩,⟨Z2805,(R (R Z6970 u64 64) u70 70),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z716 78),Z4244,(R Z7841 u64 64),(R u78 Z716 78)⟩,⟨(R u78 Z1548 78),(R (R Z5256 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2244 43),(R (R Z5862 u62 62) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7138,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u82 Z1017 82),(R Z4735 u8 8),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1768,(R (R Z5417 u62 62) u126 126),Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R Z6598 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3246,(R Z7289 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3315,Z7533,(R u65 Z19 65)⟩,⟨(R Z1093 u81 81),(R Z4780 u8 8),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z1828 107),(R (R Z5506 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),(R Z6720 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3581,Z7694,(R u1 Z200 1)⟩,⟨(R u26 Z1313 26),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z1995 u70 70),(R (R Z5691 u62 62) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2678,Z6863,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z551 107),Z3880,Z7777,(R u107 Z551 107)⟩,⟨Z1456,Z5013,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R Z7005 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4516,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1588,Z5293,Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R Z6062 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3073 u64 64),(R Z7171 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7562,(R u1 Z42 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4798 u8 8),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1867,(R Z5544 u87 87),Z1867,Z1867⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6758,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z317,Z3641,Z7721,Z317⟩,⟨Z1383,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2035,Z5718,Z2035,Z2035⟩,⟨Z2731,(R Z6893 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z597 80),(R Z4020 u8 8),(R Z7796 u64 64),(R u80 Z597 80)⟩,⟨Z1477,Z5036,Z1477,Z1477⟩,⟨Z2204,(R (R Z5812 u62 62) u126 126),Z2204,Z2204⟩,⟨Z2883,(R (R Z7035 u64 64) u70 70),Z2883,Z2883⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),Z4604,(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨(R Z1623 u87 87),(R Z5335 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2320 109),(R Z6232 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3095,Z7244,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R Z7596 u64 64),(R u65 Z125 65)⟩,⟨Z1168,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z1168,Z1168⟩,⟨Z1890,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3760,Z7741,(R Z352 u87 87)⟩,⟨Z1407,Z4934,Z1407,Z1407⟩,⟨Z2061,(R (R Z5748 u62 62) u126 126),Z2061,Z2061⟩,⟨(R Z2781 u126 126),(R Z6954 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4112,(R Z7822 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,(R (R Z5220 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u107 Z2232 107),(R (R Z5841 u62 62) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,Z7121,Z2946,Z2946⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z4700,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1678,(R (R Z5380 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u109 Z2360 109),Z6504,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3151 109),(R Z7271 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z174,Z3524,Z7613,Z174⟩,⟨(R u26 Z1255 26),(R Z4858 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1965,Z5663,Z1965,Z1965⟩,⟨Z2661,Z6843,Z2661,Z2661⟩⟩,⟨⟨Z463,Z3811,Z7759,Z463⟩,⟨(R u26 Z1425 26),Z4992,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2088,Z5768,Z2088,Z2088⟩,⟨Z2816,(R Z6987 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R Z747 u16 16),Z4284,(R Z7845 u64 64),(R Z747 u16 16)⟩,⟨Z1572,Z5265,Z1572,Z1572⟩,⟨(R u43 Z2248 43),Z5867,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),Z7142,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4743 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1772,Z5445,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6624,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3260,Z7495,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R Z7538 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),(R (R Z4785 u8 8) u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1843,(R Z5526 u87 87),Z1843,Z1843⟩,⟨(R u113 Z2518 113),(R Z6726 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3599,Z7701,(R u65 Z233 65)⟩,⟨(R u26 Z1320 26),(R Z4879 u8 8),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2012,Z5699,Z2012,Z2012⟩,⟨(R u49 Z2682 49),Z6871,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3884,Z7782,(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),Z5018,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2155,(R (R Z5794 u62 62) u126 126),Z2155,Z2155⟩,⟨(R u24 Z2853 24),(R Z7011 u70 70),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4544,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1592,Z5303,Z1592,Z1592⟩,⟨(R u45 Z2307 45),(R Z6094 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3078 u64 64),Z7211,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7566 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z1152 24),(R Z4809 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1877,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3680,(R Z7726 u64 64),(R Z322 u8 8)⟩,⟨Z1388,(R Z4900 u8 8),Z1388,Z1388⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,⟨(R Z2756 u62 62),(R Z6907 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z605,(R (R (R Z4041 u8 8) u62 62) u126 126),(R Z7802 u64 64),Z605⟩,⟨Z1494,(R (R Z5045 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u43 Z2213 43),Z5818,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),(R Z7052 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z936,Z4624,Z936,Z936⟩,⟨(R u24 Z1630 24),Z5358,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3100,Z7251,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,Z7600,(R u65 Z130 65)⟩,⟨(R u24 Z1208 24),(R Z4842 u8 8),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z1924 109),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z6829,Z2626,Z2626⟩⟩,⟨⟨(R u80 Z397 80),Z3764,Z7746,(R u80 Z397 80)⟩,⟨Z1411,Z4942,Z1411,Z1411⟩,⟨Z2076,Z5753,Z2076,Z2076⟩,⟨(R Z2785 u126 126),(R Z6961 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4200 u87 87),(R Z7829 u64 64),(R u109 Z663 109)⟩,⟨Z1518,(R Z5230 u87 87),Z1518,Z1518⟩,⟨(R u107 Z2236 107),Z5846,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2962 26),Z7126,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u24 Z994 24),Z4708,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5391,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6534,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7277 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z180,Z3547,(R Z7622 u64 64),Z180⟩,⟨Z1292,(R Z4862 u8 8),Z1292,Z1292⟩,⟨Z1970,Z5667,Z1970,Z1970⟩,⟨Z2665,(R Z6847 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z492 78),Z3825,Z7764,(R u78 Z492 78)⟩,⟨(R u26 Z1429 26),Z4997,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2092,(R (R Z5772 u62 62) u126 126),Z2092,Z2092⟩,⟨Z2827,(R Z6992 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u80 Z756 80),(R Z4388 u87 87),Z7849,(R u80 Z756 80)⟩,⟨Z1576,Z5270,Z1576,Z1576⟩,⟨(R u43 Z2252 43),Z5964,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3028 107),Z7146,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1042,(R Z4747 u8 8),Z1042,Z1042⟩,⟨Z1778,(R (R Z5471 u62 62) u126 126),Z1778,Z1778⟩,⟨Z2482,(R Z6669 u64 64),Z2482,Z2482⟩,⟨Z3295,(R Z7500 u64 64),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3323,Z7542,(R u65 Z30 65)⟩,⟨(R u24 Z1109 24),(R Z4790 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1853,(R Z5532 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3616,Z7708,(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 (R Z1329 u18 18) 26),(R Z4884 u8 8),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨Z2020,Z5704,Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6875,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3918 u87 87),Z7787,(R Z586 u16 16)⟩,⟨Z1464,Z5022,Z1464,Z1464⟩,⟨Z2178,Z5798,Z2178,Z2178⟩,⟨Z2868,(R Z7018 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z5307,Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z6160,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3083,Z7218,Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7583,Z88⟩,⟨(R u24 Z1156 24),(R (R Z4815 u8 8) u87 87),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1881,(R Z5555 u87 87),Z1881,Z1881⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3708,(R Z7731 u64 64),Z335⟩,⟨Z1392,Z4921,Z1392,Z1392⟩,⟨Z2049,Z5734,Z2049,Z2049⟩,⟨(R Z2760 u62 62),(R Z6912 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z615,Z4056,Z7809,Z615⟩,⟨Z1501,(R (R Z5054 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2223 43),(R (R Z5826 u62 62) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z7090,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z959,(R (R Z4644 u62 62) u126 126),Z959,Z959⟩,⟨(R u80 Z1654 80),Z5368,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 Z2328 109),Z6422,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3104,Z7257,Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z156,Z3500,(R Z7604 u64 64),Z156⟩,⟨(R u24 Z1216 24),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1939,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1939,Z1939⟩,⟨Z2647,Z6835,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z423 1),Z3773,Z7750,(R u1 Z423 1)⟩,⟨(R u26 Z1415 26),(R (R Z4950 u62 62) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨Z2796,(R Z6965 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z703 78),Z4220,Z7834,(R u78 Z703 78)⟩,⟨(R u26 Z1524 26),Z5247,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2240 107),(R (R Z5855 u62 62) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2993 u126 126),Z7131,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z999,Z4720,Z999,Z999⟩,⟨Z1744,(R (R Z5406 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3238,Z7284,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z188,Z3557,(R Z7629 u64 64),Z188⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (R Z4866 u8 8) u62 62) u126 126),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1981,Z5671,Z1981,Z1981⟩,⟨Z2670,Z6851,Z2670,Z2670⟩⟩,⟨⟨Z512,Z3859,Z7769,Z512⟩,⟨Z1433,Z5001,Z1433,Z1433⟩,⟨Z2097,Z5779,Z2097,Z2097⟩,⟨(R Z2836 u87 87),(R Z6996 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z776,(R Z4404 u87 87),Z776,Z776⟩,⟨Z1580,Z5276,Z1580,Z1580⟩,⟨(R u107 Z2272 107),Z6006,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3037 107),Z7150,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1065,(R Z4769 u8 8),Z1065,Z1065⟩,⟨Z1782,Z5480,Z1782,Z1782⟩,⟨(R u49 Z2497 49),Z6694,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3299,Z7523,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3312 u126 126),(R Z7530 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z1089 u81 81) u87 87),(R Z4776 u8 8),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),(R (R Z5497 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z6714 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z193,Z3572,Z7690,Z193⟩,⟨(R u26 Z1308 26),(R Z4871 u8 8),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z1992 u70 70),Z5682,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2675,Z6857,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z545 107),Z3866,Z7774,(R u107 Z545 107)⟩,⟨Z1447,Z5007,Z1447,Z1447⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5785,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z7002 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z810 80),Z4476,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1585,Z5289,Z1585,Z1585⟩,⟨(R u107 Z2278 107),(R Z6050 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3047,(R Z7166 u64 64),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z7557,(R u1 Z37 1)⟩,⟨(R u82 Z1128 82),(R Z4795 u8 8),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1863,(R Z5541 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6751,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3633,Z7715,(R (R Z273 u8 8) u14 14)⟩,⟨Z1371,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1371,Z1371⟩,⟨Z2028,Z5713,Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R Z6883 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4004 u8 8),(R Z7793 u64 64),(R u80 Z592 80)⟩,⟨Z1471,Z5032,Z1471,Z1471⟩,⟨Z2201,Z5808,Z2201,Z2201⟩,⟨Z2877,(R (R Z7030 u64 64) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u82 Z925 82),Z4592,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1620 u87 87),(R Z5330 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2316 109),Z6208,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3092,Z7225,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,Z7589,(R u65 Z116 65)⟩,⟨Z1164,(R (R Z4821 u8 8) u87 87),Z1164,Z1164⟩,⟨Z1887,(R Z5563 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z6809,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3756,Z7737,(R Z349 u87 87)⟩,⟨Z1398,Z4929,Z1398,Z1398⟩,⟨Z2055,Z5744,Z2055,Z2055⟩,⟨Z2773,(R Z6950 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4092,Z7815,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,Z5203,Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z5836,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7104,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z982,(R (R Z4687 u62 62) u126 126),Z982,Z982⟩,⟨(R u80 Z1667 80),Z5376,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),Z7268,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3517,Z7610,(R Z166 u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4852 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z1960,Z5659,Z1960,Z1960⟩,⟨Z2653,Z6840,Z2653,Z2653⟩⟩,⟨⟨Z455,Z3799,Z7756,Z455⟩,⟨Z1421,(R Z4970 u87 87),Z1421,Z1421⟩,⟨Z2085,Z5765,Z2085,Z2085⟩,⟨Z2807,(R Z6982 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4248 u62 62) u126 126),(R Z7842 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1553 78),Z5257,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2245 43),Z5863,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7139,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u82 Z1018 82),(R (R Z4737 u8 8) u87 87),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1769,(R Z5423 u87 87),Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6600 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3252,(R Z7292 u64 64),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3316 u126 126),Z7534,(R u65 Z20 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z4781 u8 8),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u107 Z1830 107),(R (R Z5508 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2513 113),(R Z6721 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,Z7695,(R u1 Z206 1)⟩,⟨(R u26 Z1314 26),(R Z4875 u8 8),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z1996,Z5693,Z1996,Z1996⟩,⟨Z2679,(R Z6868 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u107 Z554 107),Z3881,Z7778,(R u107 Z554 107)⟩,⟨Z1457,Z5014,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2847 24),(R Z7006 u70 70),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4520,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1589,(R (R Z5296 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2300 45),(R Z6066 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3074 u64 64),(R Z7172 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R Z7563 u64 64),(R u1 Z44 1)⟩,⟨(R u24 Z1149 24),(R (R Z4799 u8 8) u87 87),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1869,(R Z5545 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6760,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z318,Z3654,(R Z7722 u64 64),Z318⟩,⟨Z1384,(R Z4897 u8 8),Z1384,Z1384⟩,⟨Z2038,Z5720,Z2038,Z2038⟩,⟨Z2734,(R (R Z6900 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z602 80),(R Z4032 u8 8),Z7797,(R u80 Z602 80)⟩,⟨Z1489,Z5037,Z1489,Z1489⟩,⟨Z2205,Z5813,Z2205,Z2205⟩,⟨Z2887,(R (R Z7036 u64 64) u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4608,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R Z1624 u87 87),(R Z5336 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3096,(R Z7247 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7597,(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),(R (R Z4825 u8 8) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z1892 45),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),Z6813,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3761,Z7742,(R u80 Z384 80)⟩,⟨Z1408,(R (R Z4935 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2063,Z5749,Z2063,Z2063⟩,⟨(R Z2782 u126 126),(R Z6955 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4116 u62 62) u126 126),Z7823,(R u109 Z657 109)⟩,⟨Z1515,(R Z5223 u87 87),Z1515,Z1515⟩,⟨(R u107 Z2233 107),Z5843,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,Z7123,Z2949,Z2949⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4701 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6506,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3153 u126 126),Z7274,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z176,Z3525,Z7614,Z176⟩,⟨(R u26 Z1258 26),(R Z4859 u8 8),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1966,Z5664,Z1966,Z1966⟩,⟨Z2662,Z6844,Z2662,Z2662⟩⟩,⟨⟨(R u26 Z473 26),Z3813,Z7760,(R u26 Z473 26)⟩,⟨(R u26 Z1426 26),Z4993,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2089,Z5769,Z2089,Z2089⟩,⟨Z2818,(R Z6988 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R Z748 u16 16),Z4312,Z7846,(R Z748 u16 16)⟩,⟨Z1573,(R (R Z5266 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u43 Z2249 43),(R (R Z5868 u62 62) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),Z7143,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4744 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1774,Z5449,Z1774,Z1774⟩,⟨(R u80 Z2479 80),(R Z6628 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3261,Z7496,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7539,(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),(R Z4787 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,(R Z5527 u87 87),Z1847,Z1847⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6727 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z7704 u64 64),(R u65 Z237 65)⟩,⟨(R u26 Z1323 26),(R Z4880 u8 8),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2015,(R (R Z5700 u62 62) u126 126),Z2015,Z2015⟩,⟨(R u49 Z2688 49),Z6872,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,Z3885,Z7783,Z559⟩,⟨(R Z1461 u90 90),(R (R Z5019 u62 62) u126 126),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2175,Z5795,Z2175,Z2175⟩,⟨(R u24 Z2856 24),(R Z7012 u70 70),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z820 80),Z4556,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1599,Z5304,Z1599,Z1599⟩,⟨(R u45 Z2308 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3079,(R Z7214 u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3375,Z7578,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1153 24),(R Z4810 u8 8),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1878,(R Z5550 u87 87),Z1878,Z1878⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6796,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3684,Z7727,(R Z323 u8 8)⟩,⟨Z1389,(R (R (R Z4901 u8 8) u62 62) u126 126),Z1389,Z1389⟩,⟨Z2046,Z5727,Z2046,Z2046⟩,⟨Z2757,(R Z6908 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z608 80),(R (R (R Z4043 u8 8) u62 62) u126 126),Z7803,(R u80 Z608 80)⟩,⟨Z1497,Z5048,Z1497,Z1497⟩,⟨(R u43 Z2214 43),Z5819,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u88 88),Z7085,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z941,Z4632,Z941,Z941⟩,⟨(R u24 Z1636 24),Z5360,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 Z2325 109),Z6410,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3101,Z7253,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z139,Z3465,Z7601,Z139⟩,⟨(R u24 Z1210 24),(R Z4844 u8 8),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z1925 109),(R Z5580 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z6832,Z2628,Z2628⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3765,(R Z7747 u64 64),(R (R Z402 u70 70) u88 88)⟩,⟨Z1412,Z4944,Z1412,Z1412⟩,⟨Z2077,Z5754,Z2077,Z2077⟩,⟨(R Z2786 u126 126),(R Z6962 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4208,(R Z7831 u64 64),(R u109 Z664 109)⟩,⟨Z1519,(R Z5232 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2237 107),(R (R Z5848 u62 62) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u26 Z2966 26),(R Z7127 u64 64),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4713 u62 62) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1731,Z5394,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6546,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),Z7281,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z185,Z3550,Z7623,Z185⟩,⟨Z1293,(R Z4863 u8 8),Z1293,Z1293⟩,⟨Z1972,Z5668,Z1972,Z1972⟩,⟨Z2667,Z6848,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z498 78),Z3830,(R Z7765 u64 64),(R u78 Z498 78)⟩,⟨Z1430,Z4998,Z1430,Z1430⟩,⟨Z2093,Z5773,Z2093,Z2093⟩,⟨Z2830,(R Z6993 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z758 80),(R Z4392 u87 87),(R Z7850 u64 64),(R u80 Z758 80)⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨(R u107 Z2269 107),Z5978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3031 107),Z7147,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1044,(R Z4748 u8 8),Z1044,Z1044⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨(R u49 Z2490 49),(R Z6672 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3296,Z7518,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,Z7543,(R u65 Z32 65)⟩,⟨(R u24 Z1110 24),(R Z4791 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1856,(R Z5533 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z6740,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3618,(R Z7711 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1330 26),(R Z4885 u8 8),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2021,(R (R Z5705 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R Z6877 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z3976 u8 8),Z7788,(R Z587 u16 16)⟩,⟨(R Z1465 u90 90),Z5023,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2195,(R (R Z5800 u62 62) u126 126),Z2195,Z2195⟩,⟨Z2869,(R (R Z7021 u64 64) u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,(R (R Z5308 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3085,Z7219,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7584,(R u1 Z89 1)⟩,⟨(R u24 Z1157 24),(R (R Z4816 u8 8) u87 87),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1882,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z3715,(R Z7732 u64 64),Z341⟩,⟨Z1393,(R Z4923 u87 87),Z1393,Z1393⟩,⟨Z2050,(R (R Z5736 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2763,(R Z6913 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z618,(R Z4068 u87 87),(R Z7811 u64 64),Z618⟩,⟨Z1503,Z5055,Z1503,Z1503⟩,⟨(R u43 Z2224 43),Z5828,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7091,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z960,Z4648,Z960,Z960⟩,⟨(R u80 Z1657 80),(R (R Z5371 u62 62) u126 126),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3105,Z7261,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z161,Z3501,Z7606,Z161⟩,⟨(R u24 Z1219 24),(R Z4848 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1943,(R Z5585 u87 87),Z1943,Z1943⟩,⟨Z2648,Z6836,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7752,(R u65 Z434 65)⟩,⟨(R u26 Z1416 26),Z4954,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2081,(R (R Z5759 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2797,(R Z6966 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4224,(R Z7836 u64 64),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1530 26),Z5248,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2241 107),Z5856,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7133,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4724 u62 62) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1754,Z5407,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3239,(R Z7286 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z189,Z3559,Z7630,Z189⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z4867 u8 8),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1983,Z5672,Z1983,Z1983⟩,⟨Z2671,Z6852,Z2671,Z2671⟩⟩,⟨⟨(R u43 Z519 43),Z3860,Z7770,(R u43 Z519 43)⟩,⟨Z1438,Z5002,Z1438,Z1438⟩,⟨Z2098,Z5780,Z2098,Z2098⟩,⟨(R Z2837 u87 87),(R Z6997 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4408 u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1581,Z5277,Z1581,Z1581⟩,⟨(R u107 Z2273 107),Z6008,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),(R Z7151 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1067,(R (R Z4770 u8 8) u87 87),Z1067,Z1067⟩,⟨Z1784,Z5485,Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R Z6698 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3307,Z7525,Z3307,Z3307⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39493 ok39493)
