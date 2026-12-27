import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s27966 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900819985864507427) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 9371846796239801221150) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 17180983304) (lf 581655) (lf 581655)) (node (lf 141303419248833) (lf 1153049059365027882) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7748434236364146507923) (lf 756688302966505488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 1008911876090232876) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457348688) (lf 96766955749396) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293509) (lf 8707800054874742849596) (lf 3293509) (lf 3293509))) (node (node (lf 352291) (lf 954868679756480528) (lf 352291) (lf 352291)) (node (lf 1144019871287656606) (lf 7600959378354602573878) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16040960235) (lf 130853293113386) (lf 16040960235) (lf 16040960235)) (lf 3408255)) (node (node (lf 128655344099490) (lf 8264979098121896673304) (lf 128655344099490) (lf 128655344099490)) (node (lf 1712331) (lf 14966489108) (lf 1712331) (lf 1712331)) (node (lf 8892402629997261095088) (lf 7674611236765148987428) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 954852741804097566))) (node (node (node (lf 11208302727) (lf 927848738104918074) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 1008898681950535720) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 8560117987306438590472) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3490065) (lf 8781496952580097933360) (lf 3490065) (lf 3490065))) (node (node (lf 12282175639) (lf 837756396002066448) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 1144046255204073516) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 6494019607249497178132) (lf 1990891) (lf 1990891)) (node (lf 3473749) (lf 1099009166532264040) (lf 3473749) (lf 3473749))) (node (node (lf 100616656707719) (lf 1144037459110920208) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 9371810782835944980538) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957302051044) (lf 104465550524466) (lf 131957302051044) (lf 131957302051044)) (lf 107214866432016)) (node (node (lf 26941189349391) (lf 8855392002071987912728) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 14966980688) (lf 114912858267791) (lf 114912858267791)) (node (lf 1040503) (lf 6936804524210208047140) (lf 1040503) (lf 1040503)) (lf 1008913530189774888))) (node (node (node (lf 110512261243017) (lf 1008911880586788928) (lf 110512261243017) (lf 110512261243017)) (node (lf 466999) (lf 7379562412976084877352) (lf 466999) (lf 466999)) (node (lf 15101272217) (lf 127552879132686) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 6936804531906789441586) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 105557411594256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356244511) (lf 927847081589604398) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 1099008061383475220) (lf 16443613413) (lf 16443613413)) (lf 3228003)) (node (node (lf 31339370061861) (lf 9371702677753190219800) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295834821) (lf 8265042170506912530496) (lf 14295834821) (lf 14295834821)) (node (lf 1144046262788341966) (lf 129754989428796) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 89620398587928)) (node (node (lf 35737416622125) (lf 1080950779504066590) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 1004399485335765034) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007731) (lf 8560081975002093977638) (lf 1007731) (lf 1007731)) (lf 109964249595948))) (node (node (node (lf 13825720463) (lf 954876383787122766) (lf 13825720463) (lf 13825720463)) (node (lf 106115288604825) (lf 900819985864507436) (lf 106115288604825) (lf 106115288604825)) (node (lf 1126021966727823514) (lf 1098975075631497230) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440955) (lf 1153024871048380472) (lf 3440955) (lf 3440955))) (node (node (lf 12617728148) (lf 837769590141796368) (lf 12617728148) (lf 12617728148)) (node (lf 69823216672799) (lf 1144030862041055278) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 93469628776486) (lf 15503777959) (lf 15503777959)) (lf 3424633)) (node (node (lf 128104984289445) (lf 954846689523777560) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527523827993837576) (lf 8265096218100487585864) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13577312604388730732592) (lf 17181573200) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1144021517937393688)) (node (node (lf 62126769446929) (lf 7084387480700872769566) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745107) (lf 6051171642093026263048) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 7010564482205951082538) (lf 2089087) (lf 2089087)) (lf 105564055535662)))) (node (node (node (node (lf 1335443) (lf 927848737836482614) (lf 1335443) (lf 1335443)) (node (lf 4094058533) (lf 8265096195010743402526) (lf 4094058533) (lf 4094058533)) (node (lf 1827033) (lf 6936714436824497684488) (lf 1827033) (lf 1827033)) (node (lf 1157564758318907584) (lf 8707664940288851722288) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 5704425477) (lf 837753097467133968) (lf 5704425477) (lf 5704425477)) (node (lf 103916399583387) (lf 954873077803057196) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668568) (lf 104463537258516) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457353) (lf 1153052359107919932) (lf 3457353) (lf 3457353))) (node (node (lf 1466531) (lf 927851479636181008) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9371846809433940754486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16846282987) (lf 101166881374256) (lf 16846282987) (lf 16846282987)) (lf 3539327)) (node (node (lf 26941055131685) (lf 7600923333064909127704) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712325) (lf 14966620196) (lf 1712325) (lf 1712325)) (node (lf 16443662515) (lf 6567833613938326896676) (lf 16443662515) (lf 16443662515)) (lf 1080953531370700830))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 837761893560336424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729173) (lf 1153035862943596552) (lf 729173) (lf 729173)) (node (lf 3424537) (lf 1153029268558086192) (lf 3424537) (lf 3424537))) (node (node (lf 12282224791) (lf 954849988058529808) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 927841584031383598) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 6789203541226405904404) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 6715326495137909162008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 8855337977568157040698) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856700463) (lf 17181327410) (lf 62129856700463) (lf 62129856700463)) (lf 116559171977232)) (node (node (lf 61027123601455) (lf 756691601769955358) (lf 61027123601455) (lf 61027123601455)) (node (lf 8191291231262545068174) (lf 2097363) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783987) (lf 1153022670682914852) (lf 17114783987) (lf 17114783987)) (lf 13086605356))) (node (node (node (lf 109962438312073) (lf 1144019869408149568) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 17181032462) (lf 761883) (lf 761883)) (node (lf 3457325) (lf 1153022671622438962) (lf 3457325) (lf 3457325))) (node (node (lf 972878684850651272) (lf 123151745122320) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823350956087) (lf 1144019866924613678) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 96768029491236) (lf 16443547813) (lf 16443547813)) (lf 3309929)) (node (node (lf 57728185999397) (lf 864774695634173976) (lf 57728185999397) (lf 57728185999397)) (node (lf 6912860231) (lf 8855365002464456196160) (lf 6912860231) (lf 6912860231)) (node (lf 62129856946257) (lf 127556100358206) (lf 62129856946257) (lf 62129856946257)) (lf 837759151089598488)) (node (node (lf 35737416622097) (lf 864777994169073694) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027448521) (lf 950373882396278832) (lf 14027448521) (lf 14027448521)) (node (lf 17114816755) (lf 8560118003799113007142) (lf 17114816755) (lf 17114816755)) (lf 123156241842220))) (node (node (node (lf 44533509398543) (lf 1008922875703066708) (lf 44533509398543) (lf 44533509398543)) (node (lf 864792845495894168) (lf 1080963973643681836) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794719) (lf 7674692289463813898254) (lf 794719) (lf 794719)) (node (lf 3244351) (lf 1099005864776106040) (lf 3244351) (lf 3244351))) (node (node (lf 10551960982613777399822) (lf 1008906378532012048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 7084387493895012302902) (lf 106115691405471) (lf 106115691405471)) (node (lf 7584161833) (lf 129753513033766) (lf 7584161833) (lf 7584161833)) (lf 3539321)) (node (node (lf 128105521225897) (lf 6863008534118911098904) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035269) (lf 9372026963314640552008) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303419363561) (lf 17181769832) (lf 141303419363561) (lf 141303419363561)) (lf 107212987269150)) (node (node (lf 16107700401) (lf 8855274911780210950174) (lf 16107700401) (lf 16107700401)) (node (lf 1744981) (lf 6936615357632695353352) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 1153022671085568042) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 109964249595950)))) (node (node (node (node (lf 4630585349) (lf 1008913531129298998) (lf 4630585349) (lf 4630585349)) (node (lf 4094107669) (lf 9372026940224896368670) (lf 4094107669) (lf 4094107669)) (node (lf 1728711) (lf 8560036922513145774088) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 8560118009296671146032) (lf 3252619) (lf 3252619))) (node (node (lf 116558434312338) (lf 954846689523597328) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911211163) (lf 954876376337989676) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 6272631656766815633428) (lf 1892581) (lf 1892581)) (node (lf 3440975) (lf 1099008064604700740) (lf 3440975) (lf 3440975))) (node (node (lf 11275640994) (lf 1144024264971190288) (lf 11275640994) (lf 11275640994)) (node (lf 1441187618913452080) (lf 9371900852629469298742) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15772246187) (lf 114361021104176) (lf 15772246187) (lf 15772246187)) (lf 92369915805712)) (node (node (lf 59926403964965) (lf 7600959361861928157208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 14966718512) (lf 1695823) (lf 1695823)) (node (lf 134706416615636) (lf 8560081973902582349860) (lf 134706416615636) (lf 134706416615636)) (lf 92369915838504))) (node (node (node (lf 40133852274697) (lf 1144016568389754938) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 1008898681950552104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 140753864032264) (lf 6510288921) (lf 6510288921)) (node (lf 3359007) (lf 1098992670099505200) (lf 3359007) (lf 3359007))) (node (node (lf 10330428896601853558792) (lf 92361929850896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532541) (lf 1144014369366392878) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 1153019371074240532) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 31338833174565) (lf 7600770210677578252312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (node (lf 132507192090831) (lf 129754720993336) (lf 132507192090831) (lf 132507192090831)) (lf 131952334995472)) (node (node (lf 61026049810471) (lf 86864505962526) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1004399484933111844) (lf 1712209) (lf 1712209)) (node (lf 1144050111280365750) (lf 8707709969688055742500) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 102265520603180))) (node (node (node (lf 43432789811215) (lf 954873085252239432) (lf 43432789811215) (lf 43432789811215)) (node (lf 466985) (lf 109955994992684) (lf 466985) (lf 466985)) (node (lf 1007691) (lf 7010501416418004992014) (lf 1007691) (lf 1007691)) (node (lf 3522869) (lf 1153024870645727282) (lf 3522869) (lf 3522869))) (node (node (lf 1269907) (lf 102258474074128) (lf 1269907) (lf 1269907)) (node (lf 34638576148527) (lf 1080973869248479278) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 104464611000356) (lf 7047274535) (lf 7047274535)) (lf 3375473)) (node (node (lf 97318121824421) (lf 1008889885857513496) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 9371900858127027437632) (lf 13893165191) (lf 13893165191)) (node (lf 62129856716849) (lf 114362363281476) (lf 62129856716849) (lf 62129856716849)) (lf 900827138058944536)) (node (node (lf 26941055115281) (lf 1080950779504082974) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595529) (lf 140752455090226) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250171) (lf 6567833617236861780010) (lf 16846250171) (lf 16846250171)) (lf 139648916504620))) (node (node (node (lf 10035389090457605750792) (lf 1144030866671910996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638710399019) (lf 927843783054671916) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843423) (lf 1098981672701362190) (lf 1843423) (lf 1843423)) (node (lf 3440961) (lf 140753864425528) (lf 3440961) (lf 3440961))) (node (node (lf 105014031999119) (lf 900822184887795728) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 8855274924974350483510) (lf 140200686117023) (lf 140200686117023)) (node (lf 132506789159081) (lf 97867943788586) (lf 132506789159081) (lf 132506789159081)) (lf 3391869)) (node (node (lf 8560118009301034123428) (lf 7822239225953552613400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 9372026966613175435342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057856689) (lf 16376512622) (lf 132507057856689) (lf 132507057856689)) (lf 878301993499017246)) (node (node (lf 3959873587) (lf 7822284265248361283614) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 96766150443016) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358887615) (lf 8707709972986590625834) (lf 141304358887615) (lf 141304358887615)) (lf 123156241842222)))) (node (node (node (node (lf 2617319431) (lf 1144021519950659638) (lf 2617319431) (lf 2617319431)) (node (lf 1387141674337452052) (lf 864783491727196200) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1826967) (lf 6936768480020026228744) (lf 1826967) (lf 1826967)) (node (lf 3326217) (lf 7010609521500759752752) (lf 3326217) (lf 3326217))) (node (node (lf 3691241495) (lf 756691601501437968) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 1080980466318344236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 6936714443421567451156) (lf 1876131) (lf 1876131)) (node (lf 3244369) (lf 8781713142954398154832) (lf 3244369) (lf 3244369))) (node (node (lf 30239724216359) (lf 1008922871206674448) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691389105) (lf 7600923351756606799930) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693613) (lf 16376004656) (lf 7315693613) (lf 7315693613)) (lf 4496670736)) (node (node (lf 59927477755949) (lf 9371846792941266337816) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465358) (lf 14161510460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615636) (lf 6936777502612443775012) (lf 134706416615636) (lf 134706416615636)) (lf 878307491728326696))) (node (node (node (lf 79791760605869319544422404) (lf 927848738507571264) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653868811560468630) (lf 9371765736944066543656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 96766553096206) (lf 15101272277) (lf 15101272277)) (node (lf 3490079) (lf 8781713125362212110384) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028832560988168) (lf 1144006672784883728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12886450362) (lf 1008908577555300398) (lf 12886450362) (lf 12886450362)) (node (lf 15906709733) (lf 1153022669609173012) (lf 15906709733) (lf 15906709733)) (lf 3514795)) (node (node (lf 26940786663433) (lf 9371657641756916432920) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 9371954898024021098554) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762366017742) (lf 104466221613116) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 734173610880778264)) (node (node (lf 61027123585063) (lf 900806791724892190) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192783) (lf 1062972118612672548) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693418338057388088) (lf 1153051257985663012) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 105564055535660))) (node (node (node (lf 113810124955783) (lf 1144024264971190307) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825541145) (lf 131948911902764) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 6936741461720796839950) (lf 1728715) (lf 1728715)) (node (lf 3506487) (lf 1153051258925187122) (lf 3506487) (lf 3506487))) (node (node (lf 1269909) (lf 116553870065680) (lf 1269909) (lf 1269909)) (node (lf 69823216705583) (lf 1080977167783411758) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257831) (lf 129753378816036) (lf 15638257831) (lf 15638257831)) (lf 3506545)) (node (node (lf 128104984289447) (lf 837753097467314200) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 7822347338732888768584) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665)) (lf 1008913529116033048)) (node (node (lf 62125695672337) (lf 7379517371482252951582) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079633) (lf 140752455237700) (lf 16175079633) (lf 16175079633)) (node (lf 208915397312572) (lf 8560081977201117233194) (lf 208915397312572) (lf 208915397312572)) (lf 102258474074147))) (node (node (node (lf 10134659219) (lf 1144037463741677664) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 1144016568389681196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1099008060980822030) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1153025970828460092) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552427150) (lf 1080966172666970128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833759) (lf 7822284278442500816950) (lf 140200551833759) (lf 140200551833759)) (node (lf 1080992018976014504) (lf 107763548586026) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506557)) (node (node (lf 32438747504683) (lf 7084387477402337886232) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 9372026976508780085344) (lf 1663051) (lf 1663051)) (node (lf 141303419314385) (lf 8560036937906308562980) (lf 141303419314385) (lf 141303419314385)) (lf 864780749256523806)) (node (node (lf 837769598262853778) (lf 7600959365160463040542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974937) (lf 114358336749576) (lf 974937) (lf 974937)) (node (lf 9408965512754617893054) (lf 8707718980185845383210) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 139651063988270))))) (node (node (node (node (node (lf 1204359) (lf 900819991971561526) (lf 1204359) (lf 1204359)) (node (lf 4094107699) (lf 8265069173412979130398) (lf 4094107699) (lf 4094107699)) (node (lf 974871) (lf 6125057697579801018376) (lf 974871) (lf 974871)) (node (lf 141304291786976) (lf 1099008062859870250) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1220629) (lf 83565836697616) (lf 1220629) (lf 1220629)) (node (lf 138001528627387) (lf 1080969471201902636) (lf 138001528627387) (lf 138001528627387)) (node (lf 1585320401457315920) (lf 97866467393556) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 8781587031169715273788) (lf 3342661) (lf 3342661))) (node (node (lf 1351843) (lf 1008911876090232848) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 16375955498) (lf 16846266603) (lf 16846266603)) (lf 3441023)) (node (node (lf 15704875170) (lf 8855274908481676066840) (lf 15704875170) (lf 15704875170)) (node (lf 1663173) (lf 134155385077780) (lf 1663173) (lf 1663173)) (node (lf 9445818464107209818288) (lf 8560054952304818077732) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 954870333990141982))) (node (node (node (lf 13355786375) (lf 954865386523361338) (lf 13355786375) (lf 13355786375)) (node (lf 34638307680295) (lf 1080956277062205480) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 7231970428395444469768) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 1098981674983063600) (lf 3522833) (lf 3522833))) (node (node (lf 10671546515) (lf 864777994168942608) (lf 10671546515) (lf 10671546515)) (node (lf 4362575931) (lf 837769590141796398) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 8707628896098669903892) (lf 1925315) (lf 1925315)) (node (lf 3490133) (lf 140753864818792) (lf 3490133) (lf 3490133))) (node (node (lf 127005875298439) (lf 1144046255204073488) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197728433) (lf 7600959380553625829434) (lf 141300197728433) (lf 141300197728433)) (node (lf 1957999) (lf 107764085456946) (lf 1957999) (lf 1957999)) (lf 105564055535632)) (node (node (lf 61026184060971) (lf 9371900836136794882072) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967695) (lf 15839420524) (lf 131405666967695) (lf 131405666967695)) (node (lf 974951) (lf 8560118002699601379364) (lf 974951) (lf 974951)) (lf 1144006675268616232))) (node (node (node (lf 92369178402950) (lf 1008913531800387648) (lf 92369178402950) (lf 92369178402950)) (node (lf 35737953558553) (lf 8855301938875533361192) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 129751902421006) (lf 14564270233) (lf 14564270233)) (node (lf 3211559) (lf 7010591508201761865778) (lf 3211559) (lf 3211559))) (node (node (lf 972861642219094152) (lf 109955994976272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956091) (lf 954868679756480558) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 140753864130580) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 26940786647049) (lf 83565971079192) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369674949) (lf 8855337980866691924032) (lf 15369674949) (lf 15369674949)) (node (lf 1144045712696983758) (lf 130854501072956) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107212584632344)) (node (node (lf 26941189365777) (lf 1144001175226777630) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 1004406082405629994) (lf 62127843385361) (lf 62127843385361)) (node (lf 1007723) (lf 6936777503711955402790) (lf 1007723) (lf 1007723)) (lf 113262784528428))) (node (node (node (lf 113260302033030) (lf 1008919579315667022) (lf 113260302033030) (lf 113260302033030)) (node (lf 105565532897448) (lf 927841584031383596) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321749) (lf 7010564466812788293646) (lf 6510321749) (lf 6510321749)) (node (lf 3473723) (lf 1098982775031578680) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 864791188308672528) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 1080987063388209198) (lf 69823216607263) (lf 69823216607263)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 101716168319113) (lf 1008889885857529880) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 8855392028460266979400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241)) (lf 86864371671070)) (node (node (lf 132504104607913) (lf 7379535385880762466334) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728707) (lf 6272532570977943535624) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 8707664936990316838954) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 107215269134382)))) (node (node (node (node (lf 1597587) (lf 954863187500105782) (lf 1597587) (lf 1597587)) (node (lf 4094058517) (lf 8855392005370522796062) (lf 4094058517) (lf 4094058517)) (node (lf 1777863) (lf 7231862342004387381256) (lf 1777863) (lf 1777863)) (node (lf 1157564758318907584) (lf 1098976177424842800) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10268876947) (lf 864774695634010128) (lf 10268876947) (lf 10268876947)) (node (lf 138001394393259) (lf 1008916274136809516) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668560) (lf 129752305074196) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490121) (lf 140753864458300) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 954873077803057168) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855364996966898057270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040943819) (lf 103365904662576) (lf 16040943819) (lf 16040943819)) (lf 107212584452112)) (node (node (lf 33538393350187) (lf 7822284261949826400280) (lf 33538393350187) (lf 33538393350187)) (node (lf 1941713) (lf 14161362986) (lf 1941713) (lf 1941713)) (node (lf 16577880243) (lf 6789194542823244169252) (lf 16577880243) (lf 16577880243)) (lf 1080971123556745246))) (node (node (node (lf 13356032135) (lf 1080971125435793466) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091735) (lf 864783491727212584) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 8707908112678497615880) (lf 5973385241) (lf 5973385241)) (node (lf 3473689) (lf 8560226095687728234544) (lf 3473689) (lf 3473689))) (node (node (lf 12282159239) (lf 1008893184392282128) (lf 12282159239) (lf 12282159239)) (node (lf 499771) (lf 954863182198259758) (lf 499771) (lf 499771)) (node (lf 8929278100447367282850) (lf 6936777493816350752788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135)) (node (node (lf 1035927981061849222) (lf 6862900447727854010392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151792) (lf 9371846811632964010042) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69826438094895) (lf 103366441533496) (lf 69826438094895) (lf 69826438094895)) (lf 116561319460880)) (node (node (lf 61026184060943) (lf 6862945487022662680606) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297806) (lf 2097375) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 7010609514903689986084) (lf 16577880247) (lf 16577880247)) (lf 100066497314860))) (node (node (node (lf 2885804043) (lf 1144021520621748288) (lf 2885804043) (lf 2885804043)) (node (lf 4362543145) (lf 100059182383148) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 6493992582353198022670) (lf 680011) (lf 680011)) (node (lf 3375413) (lf 7010609522600271380530) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 131948911886352) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 927851479636181038) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 97867541135396) (lf 15369543845) (lf 15369543845)) (lf 3342697)) (node (node (lf 57727112224777) (lf 900803493190008856) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 9371873836529263165504) (lf 13893181639) (lf 13893181639)) (node (lf 62129856946225) (lf 129755123646526) (lf 62129856946225) (lf 62129856946225)) (lf 878304192119652376)) (node (node (lf 62126769446959) (lf 900806791724908574) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 1004417077924724784) (lf 15101206735) (lf 15101206735)) (node (lf 17114816747) (lf 1153022670817132582) (lf 17114816747) (lf 17114816747)) (lf 123158389325868))) (node (node (node (lf 44533509398537) (lf 1008922877850550356) (lf 44533509398537) (lf 44533509398537)) (node (lf 105565532782744) (lf 1144014369366392876) (lf 105565532782744) (lf 105565532782744)) (node (lf 778319) (lf 8560136005003482988558) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 8781713129760258621496) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 1080963973643681808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117051) (lf 7379535399074901999670) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047028777) (lf 16375922726) (lf 7047028777) (lf 7047028777)) (lf 3187075)) (node (node (lf 128104984289417) (lf 7084369463003828371480) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 8855392031758801862734) (lf 119311039013001) (lf 119311039013001)) (node (lf 141303419363537) (lf 130857722298476) (lf 141303419363537) (lf 141303419363537)) (lf 89620801241118)) (node (node (lf 131954281685160) (lf 9371783745845017919518) (lf 131954281685160) (lf 131954281685160)) (node (lf 12544200349672429731908) (lf 90169080578056) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141304358985967) (lf 7010609518202224869418) (lf 141304358985967) (lf 141304358985967)) (lf 113262784528430)))) (node (node (node (node (lf 4630683653) (lf 1080963977066709046) (lf 4630683653) (lf 4630683653)) (node (lf 3825508373) (lf 92362064101416) (lf 3825508373) (lf 3825508373)) (node (lf 2023635) (lf 7231889363602151653384) (lf 2023635) (lf 2023635)) (node (lf 3482023) (lf 8707691961886615994416) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1008889885857349648) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 1008919572671741996) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 6493992585651732906004) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 1153051260133146692) (lf 3457359) (lf 3457359))) (node (node (lf 125355601207458) (lf 954876376337989648) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115691421881) (lf 8855446061760190873654) (lf 106115691421881) (lf 106115691421881)) (node (lf 1941613) (lf 127555160834096) (lf 1941613) (lf 1941613)) (lf 10939105296)) (node (node (lf 59927477723179) (lf 7822320290746845429784) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 14161428530) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443654372) (lf 1098975077107892260) (lf 16443654372) (lf 16443654372)) (lf 107213658357800))) (node (node (node (lf 40134926016521) (lf 1144021520219095098) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925158) (lf 1144006672784932904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729161) (lf 90169483231246) (lf 729161) (lf 729161)) (node (lf 3408159) (lf 1153035865627951152) (lf 3408159) (lf 3408159))) (node (node (lf 10330573011789929414664) (lf 92362064068624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 864793387331960878) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 6936804515414115024916) (lf 7315693637) (lf 7315693637)) (lf 3440993)) (node (node (lf 22542605918217) (lf 7822131139562495524888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 8855392020763685584954) (lf 1630403) (lf 1630403)) (node (lf 140203907735783) (lf 130854232637496) (lf 140203907735783) (lf 140203907735783)) (lf 131954482479120)) (node (node (lf 34637770743823) (lf 819741997224263710) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 950362886474530852) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716105719896) (lf 1098981674177757220) (lf 206716105719896) (lf 206716105719896)) (lf 102259078152236))) (node (node (node (lf 43433863553039) (lf 1008916280780783688) (lf 43433863553039) (lf 43433863553039)) (node (lf 466969) (lf 113254932529196) (lf 466969) (lf 466969)) (node (lf 614427) (lf 6936723447322287325198) (lf 614427) (lf 614427)) (node (lf 3359031) (lf 8707718984583891894322) (lf 3359031) (lf 3359031))) (node (node (lf 1532059) (lf 105557411610640) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 1144024264971190318) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449927719) (lf 107763145932836) (lf 7449927719) (lf 7449927719)) (lf 3441009)) (node (node (lf 92919941079177) (lf 1080947480969183256) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 8855446067257749012544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761)) (lf 927848735823216664)) (node (node (lf 62125695672361) (lf 1144001175226794014) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 134155385372728) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144052310303654074) (lf 6789194546121779052586) (lf 1144052310303654074) (lf 1144052310303654074)) (lf 139651063988268))) (node (node (node (lf 1225023082331250702) (lf 1080987066810892384) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 33539064487979) (lf 954865381221548076) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1098982772213006350) (lf 1827023) (lf 1827023)) (node (lf 3473729) (lf 8560145037491505184828) (lf 3473729) (lf 3473729))) (node (node (lf 999886538786652302) (lf 927843783054671888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015911309471) (lf 9371783759039157452854) (lf 105015911309471) (lf 105015911309471)) (node (lf 1080992019110461640) (lf 101166478721066) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 8560081976655523119240) (lf 8264961083723387158552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 8855446078252865290324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419347153) (lf 2097396) (lf 141303419347153) (lf 141303419347153)) (lf 837756396002107422)) (node (node (lf 63225610002451) (lf 8265006123018195828766) (lf 63225610002451) (lf 63225610002451)) (node (lf 1098997070630109332) (lf 101164197019656) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445881521099733975230) (lf 8781496949281563050026) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 123158389325870)))) (node (node (node (node (lf 2617368583) (lf 864793393975787578) (lf 2617368583) (lf 2617368583)) (node (lf 1387141674337337364) (lf 900812289283031080) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 2023623) (lf 7674638242969750470664) (lf 2023623) (lf 2023623)) (node (lf 3326223) (lf 7674692308155511570480) (lf 3326223) (lf 3326223))) (node (node (lf 10268893331) (lf 86864371630096) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 1144030862041055276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 8707601874500905631764) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 8781713156148537688168) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952419553314) (lf 1080980466318344208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744825) (lf 7822284280641524072506) (lf 141300197744825) (lf 141300197744825)) (node (lf 13429734148749317144620) (lf 17181311024) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 13086605328)) (node (node (lf 59927477723173) (lf 8855364980474223640600) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 14966816828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443539668) (lf 8707664933691781955620) (lf 16443539668) (lf 16443539668)) (lf 900812295390167080))) (node (node (node (lf 92919001325703) (lf 954868685058244672) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 101164599672846) (lf 14564368585) (lf 14564368585)) (node (lf 3522847) (lf 1099008063262523440) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028832560971784) (lf 3087368208) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 1080966172666970158) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 7010609506107596963860) (lf 16443580645) (lf 16443580645)) (lf 3539297)) (node (node (lf 57727649128487) (lf 756688303235072024) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940565910847266882) (lf 9372026955618059157562) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1144046262788374758) (lf 107764756545596) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 878288798956634136)) (node (node (lf 61026049777679) (lf 927828389891768350) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 134154579902500) (lf 53331750412305) (lf 53331750412305)) (node (lf 206715166064696) (lf 140753864261668) (lf 206715166064696) (lf 206715166064696)) (lf 105557613084716))) (node (node (node (lf 10604372102) (lf 1144024267454660680) (lf 10604372102) (lf 10604372102)) (node (lf 106115288719529) (lf 139646432821292) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 1098971777096564750) (lf 1728667) (lf 1728667)) (node (lf 3522871) (lf 140753864376370) (lf 3522871) (lf 3522871))) (node (node (lf 12684845205) (lf 123151745138704) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705567) (lf 1144027563506122798) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 101716168335497) (lf 864774695634190360) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 8265069196502723313736) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577312605488510992432) (lf 129756331606096) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1080953530968047640)) (node (node (lf 35737416572945) (lf 7822239229252087496734) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353737) (lf 140753059438696) (lf 132506252353737) (lf 132506252353737)) (node (lf 1711434935858593852) (lf 1098975077510545450) (lf 1711434935858593852) (lf 1711434935858593852)) (lf 102265520603182))) (node (node (node (lf 12013707411) (lf 1144046257687216240) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 900825483422728236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517712) (lf 140753864081422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 7674728343549600366652) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140077751713934) (lf 1144016568389681168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287689398) (lf 8265006136212335362102) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7449976939) (lf 114360618450986) (lf 7449976939) (lf 7449976939)) (lf 3539325)) (node (node (lf 25841543503883) (lf 7379535382582227583000) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695947) (lf 140752454746120) (lf 1695947) (lf 1695947)) (node (lf 141303419314353) (lf 6567806592340562624548) (lf 141303419314353) (lf 141303419314353)) (lf 878307491057238046)) (node (node (lf 1089973376620322978) (lf 7822320294045380313118) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729111) (lf 129751499767816) (lf 729111) (lf 729111)) (node (lf 141304358904033) (lf 1153029268155433002) (lf 141304358904033) (lf 141304358904033)) (lf 837769597188259894))))) (node (node (node (node (node (lf 1335431) (lf 900819985864613942) (lf 1335431) (lf 1335431)) (node (lf 3825623077) (lf 8855364983772758523934) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 6493992579054663139336) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304291786944) (lf 1153051258388316202) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 46730922074117) (lf 83565970915344) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916399648939) (lf 1144019866924613676) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564909264) (lf 101165002326036) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375433) (lf 1099008064067829820) (lf 3375433) (lf 3375433))) (node (node (lf 1368227) (lf 1080969471201902608) (lf 1368227) (lf 1368227)) (node (lf 35738356260921) (lf 8265042165009354391606) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906726091) (lf 17181261866) (lf 15906726091) (lf 15906726091)) (lf 3473791)) (node (node (lf 128655344099490) (lf 9371783742546483036184) (lf 128655344099490) (lf 128655344099490)) (node (lf 1941707) (lf 140752454844436) (lf 1941707) (lf 1941707)) (node (lf 16577896691) (lf 1098971778572959780) (lf 16577896691) (lf 16577896691)) (lf 1008895937332641822))) (node (node (node (lf 10134610055) (lf 954870335869190202) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 1144006672784916520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 7674692286165279014920) (lf 6510288981) (lf 6510288981)) (node (lf 3375385) (lf 1153024870511509552) (lf 3375385) (lf 3375385))) (node (node (lf 12282159251) (lf 900806791724777488) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 864791188308672558) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 8707655917696434176020) (lf 1925283) (lf 1925283)) (node (lf 3539285) (lf 140753864851564) (lf 3539285) (lf 3539285))) (node (node (lf 819747502366670982) (lf 711652306961285144) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197695665) (lf 7822320309438543102010) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574799) (lf 129754318340146) (lf 69826572574799) (lf 69826572574799)) (lf 107215269134352)) (node (node (lf 26941189316623) (lf 8855446045267516456984) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 15839518828) (lf 113813078204559) (lf 113813078204559)) (node (lf 974903) (lf 8707691955289546227748) (lf 974903) (lf 974903)) (lf 3087368227))) (node (node (node (lf 109961364447366) (lf 1080969474624847936) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362543159) (lf 9371810772940340330536) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 130851414065166) (lf 761931) (lf 761931)) (node (lf 3326247) (lf 8707691962986127622194) (lf 3326247) (lf 3326247))) (node (node (lf 972878684850667668) (lf 113254932512784) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356211759) (lf 1008911876090232878) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3178857)) (node (node (lf 57727649128485) (lf 819738698689380376) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276696404162) (lf 9371846814931498893376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1974385) (lf 16376102972) (lf 1974385) (lf 1974385)) (lf 819744752580083736)) (node (node (lf 62125695688749) (lf 819741997224280094) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 950362887279837232) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007675) (lf 1098976176753754150) (lf 1007675) (lf 1007675)) (lf 116559171977260))) (node (node (node (lf 26939175854089) (lf 1080977173353726030) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897432) (lf 954863182198259756) (lf 105565532897432) (lf 105565532897432)) (node (lf 794717) (lf 6936804512115580141582) (lf 794717) (lf 794717)) (node (lf 3506491) (lf 1153025970560024632) (lf 3506491) (lf 3506491))) (node (node (lf 10551960965571011592206) (lf 900819985864507408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 96114251522628260181950494) (lf 1144037459110920238) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047274569) (lf 103365233573926) (lf 7047274569) (lf 7047274569)) (lf 3473785)) (node (node (lf 128104447385737) (lf 1080947480969199640) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 9371900862525073948744) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363565) (lf 130857453863016) (lf 141303419363565) (lf 141303419363565)) (lf 89620801224734)) (node (node (lf 12886352040) (lf 7822257243650597011486) (lf 12886352040) (lf 12886352040)) (node (lf 1990867) (lf 6493893499862860808200) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902398014) (lf 6936804527508742930474) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 109955994992675)))) (node (node (node (node (lf 106663500726406) (lf 954870335600754742) (lf 106663500726406) (lf 106663500726406)) (node (lf 3422855189) (lf 9371900839435329765406) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 8560027915313891016712) (lf 2023641) (lf 2023641)) (node (lf 141303352131776) (lf 6936804530807277813808) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14295408787) (lf 900803493189845008) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 1080973869248479276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564909264) (lf 16375775252) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359055) (lf 1098992671039029310) (lf 3359055) (lf 3359055))) (node (node (lf 3020234789) (lf 1008916274136809488) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047702576) (lf 8265096208204882935862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943787) (lf 104465416306736) (lf 16040943787) (lf 16040943787)) (lf 89620801110032)) (node (node (lf 59926672416811) (lf 8855301930079440338968) (lf 59926672416811) (lf 59926672416811)) (node (lf 1941701) (lf 14966669354) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 6936768495413189017636) (lf 16846315699) (lf 16846315699)) (lf 1144003926154002462))) (node (node (node (lf 1122313) (lf 1144016568389681187) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 900812289283047464) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1099005861554880520) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 8707800048277673082928) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 1080950779503951888) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 1008906378532012078) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 8707664924895688933396) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 1384489) (lf 7084261376612771282968) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 7822347331036307374138) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 110620845065368920025317422) (lf 104465953177656) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123156241842192)) (node (node (lf 34637770743847) (lf 7084306415907579953182) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125265038) (lf 1004396186398179364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114783927) (lf 7674692301558441803812) (lf 17114783927) (lf 17114783927)) (lf 107214597963820))) (node (node (node (lf 1171471) (lf 927851485340483656) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 102258474074156) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 6789140487533087719438) (lf 1007699) (lf 1007699)) (node (lf 3391797) (lf 8707709977384637136946) (lf 3391797) (lf 3391797))) (node (node (lf 3959676955) (lf 139646432804880) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 954873077803057198) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041038983332) (lf 101166076067876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178861)) (node (node (lf 57728186064937) (lf 927825091356885016) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512007) (lf 8265096213702441074752) (lf 13490512007) (lf 13490512007)) (node (lf 62129856913489) (lf 16376119358) (lf 62129856913489) (lf 62129856913489)) (lf 864780748853870616)) (node (node (lf 62125695688721) (lf 927828389891784734) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948559) (lf 1062965522348212272) (lf 16174948559) (lf 16174948559)) (node (lf 17114816699) (lf 7010609516003201613862) (lf 17114816699) (lf 17114816699)) (lf 131952334995500))) (node (node (node (lf 1225005488064806920) (lf 1080980471888609364) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1531963) (lf 864793387331960876) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 8707709957593427836942) (lf 1040479) (lf 1040479)) (node (lf 3375425) (lf 1099008063799394360) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572064459407374) (lf 1144014369366392848) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 7822257256844736544822) (lf 106115691372703) (lf 106115691372703)) (node (lf 108807456308923179341512744) (lf 17181229094) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3219847)) (node (node (lf 128105521160329) (lf 7379517368183718068248) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 9371900865823608832078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363505) (lf 16376496236) (lf 141303419363505) (lf 141303419363505)) (lf 107212987285534)) (node (node (lf 131954281685160) (lf 7379562407478526738462) (lf 131954281685160) (lf 131954281685160)) (node (lf 12544200349672429731860) (lf 91268592222216) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141304358985919) (lf 7674692304856976687146) (lf 141304358985919) (lf 141304358985919)) (lf 116559171977262)))) (node (node (node (node (lf 4630814725) (lf 1080971125167358006) (lf 4630814725) (lf 4630814725)) (node (lf 4093943829) (lf 819747494782402600) (lf 4093943829) (lf 4093943829)) (node (lf 1728663) (lf 1153014972222357512) (lf 1728663) (lf 1728663)) (node (lf 3514795) (lf 1098979475959775280) (lf 3514795) (lf 3514795))) (node (node (lf 2080579607) (lf 1080947480969019408) (lf 2080579607) (lf 2080579607)) (node (lf 7010609527555859234970) (lf 1144027563506122796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 6567779561946705330196) (lf 1990885) (lf 1990885)) (node (lf 3490127) (lf 8707908152260916215888) (lf 3490127) (lf 3490127))) (node (node (lf 125355601207458) (lf 1080977167783411728) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115691421873) (lf 9372026953419035902006) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742765) (lf 129754184122416) (lf 7315742765) (lf 7315742765)) (lf 13086588944)) (node (node (lf 33538393350181) (lf 8265042148516679974936) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 14966734898) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443654356) (lf 1153018272636338212) (lf 16443654356) (lf 16443654356)) (lf 819747502097350696))) (node (node (node (lf 40134926082057) (lf 900825489529700416) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925142) (lf 6863008542915004121128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 91268994875406) (lf 5973286937) (lf 5973286937)) (node (lf 3440927) (lf 8707908134668730171440) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028832560988180) (lf 864783491727163408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 900822184887795758) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 8707691946493453205524) (lf 7315693605) (lf 7315693605)) (lf 3473761)) (node (node (lf 57727112241189) (lf 8264852997332330070040) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 9371900854828492554298) (lf 1663171) (lf 1663171)) (node (lf 132507192058063) (lf 16376070200) (lf 132507192058063) (lf 132507192058063)) (lf 139648916504592)) (node (node (lf 61026049810447) (lf 837756396002181150) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 1004406082002976804) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716105719864) (lf 1153024869706203172) (lf 206716105719864) (lf 206716105719864)) (lf 107214866432044))) (node (node (node (lf 43433863667727) (lf 1080973872671359048) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362543145) (lf 116553870065708) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 6494019603950962294798) (lf 1007643) (lf 1007643)) (node (lf 3408183) (lf 1098982774628925490) (lf 3408183) (lf 3408183))) (node (node (lf 10671579283) (lf 109955994992656) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 954876376337989678) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577798375) (lf 114360215797796) (lf 16577798375) (lf 16577798375)) (lf 3457393)) (node (node (lf 101716705222823) (lf 1143997876691894296) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 62129722695729) (lf 16376168516) (lf 62129722695729) (lf 62129722695729)) (lf 954870333587488792)) (node (node (lf 35737416605713) (lf 6863008537417445982238) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 1062965523153518652) (lf 15101206729) (lf 15101206729)) (node (lf 208915397443676) (lf 6936768498711723900970) (lf 208915397443676) (lf 208915397443676)) (lf 100066497314862))) (node (node (node (lf 10035389090457605750792) (lf 1080987068958376032) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638576115755) (lf 1008908577555300396) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 1098992667817803790) (lf 2089183) (lf 2089183)) (node (lf 3506497) (lf 8707718990081450033212) (lf 3506497) (lf 3506497))) (node (node (lf 999903581552459926) (lf 954865381221548048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551866551) (lf 7379562420672666271798) (lf 140200551866551) (lf 140200551866551)) (node (lf 1080992019110461608) (lf 103365502009386) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3441021)) (node (node (lf 8560118009301034107016) (lf 8855256894083166552088) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 9371954912317672259668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 141303419347121) (lf 6494001601647080685604) (lf 141303419347121) (lf 141303419347121)) (lf 837759151492251678)) (node (node (lf 102816619585683) (lf 8855301933377975222302) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 103363220307976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099197104318) (lf 1098981674580410410) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 131954482479150)))) (node (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 927833887449907240) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 8560081958509419560968) (lf 1630359) (lf 1630359)) (node (lf 3440913) (lf 8560136023695180660784) (lf 3440913) (lf 3440913))) (node (node (lf 10671562903) (lf 86864505847824) (lf 10671562903) (lf 10671562903)) (node (lf 9224218816401005428890) (lf 1080987063388209196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990887) (lf 1098968478964285460) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 1099008067020619880) (lf 3391829) (lf 3391829))) (node (node (lf 88859811084653856798556166) (lf 1144030862041055248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744817) (lf 8265006138411358617658) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177963) (lf 101167015591986) (lf 16175177963) (lf 16175177963)) (lf 100066497314832)) (node (node (lf 11068532865974057410602) (lf 9371873814539030609944) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 100949364644899552838074382) (lf 14966833214) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 1098976176619536420) (lf 2023543) (lf 2023543)) (lf 927848736896958504))) (node (node (node (lf 110511187370119) (lf 954870336271843392) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543159) (lf 7379535391378320605224) (lf 4362543159) (lf 4362543159)) (node (lf 14564368537) (lf 104463134605326) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 1153051258790969392) (lf 3309861) (lf 3309861))) (node (node (lf 101715094462601) (lf 100059182366736) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 1144016568389681198) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 1098981673104015380) (lf 15638241477) (lf 15638241477)) (lf 3162467)) (node (node (lf 57728185999399) (lf 7084306412609045069848) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940559313576148996) (lf 7600959383852160712768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080995317913796814) (lf 114361826410556) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 89620398571544)) (node (node (lf 1450033) (lf 954849988058644510) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 134155385208868) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056315) (lf 6936741474914936373286) (lf 2056315) (lf 2056315)) (lf 107215269134380))) (node (node (node (lf 113260302033030) (lf 1144024264971190339) (lf 113260302033030) (lf 113260302033030)) (node (lf 106115288719513) (lf 837769590141796396) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 6789194530728616263694) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 7010609525898806263864) (lf 3359035) (lf 3359035))) (node (node (lf 1548443) (lf 131948911902736) (lf 1548443) (lf 1548443)) (node (lf 34638307647519) (lf 1008922871206674478) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 16375906340) (lf 16040911015) (lf 16040911015)) (lf 3375481)) (node (node (lf 101716705222821) (lf 900803493190025240) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874249) (lf 8855365006862502707272) (lf 57729796874249) (lf 57729796874249)) (node (lf 13577312605488510795824) (lf 130855843250256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1080971123154092056)) (node (node (lf 62126769446953) (lf 8264961087021922041886) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 134156258009196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1711434935858593852) (lf 1153018273038991402) (lf 1711434935858593852) (lf 1711434935858593852)) (lf 102259078152238))) (node (node (node (lf 12013723795) (lf 1144046259834699888) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 927847081589604396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195205) (lf 8560172059089269456956) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 900825483422728208) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 8855301946572114755638) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315742763) (lf 127554758180906) (lf 7315742763) (lf 7315742763)) (lf 3359103)) (node (node (lf 90068884478223274941366282) (lf 7600896311467144855576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 950356287928270862) (lf 1925323) (lf 1925323)) (node (lf 132506789224625) (lf 6789167521225479897124) (lf 132506789224625) (lf 132506789224625)) (lf 900827138461597726)) (node (node (lf 1089971177395601554) (lf 8265042151815214858270) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778263) (lf 130851011411976) (lf 778263) (lf 778263)) (node (lf 141304358904001) (lf 8707800044979138199594) (lf 141304358904001) (lf 141304358904001)) (lf 878304194132918326))))) (node (node (node (node (node (lf 1597575) (lf 900827140072210486) (lf 1597575) (lf 1597575)) (node (lf 3825623061) (lf 9371873817837565493278) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 6789140484234552836104) (lf 1777875) (lf 1777875)) (node (lf 141304291655872) (lf 140753864310826) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 5704458261) (lf 819738698689216528) (lf 5704458261) (lf 5704458261)) (node (lf 138001394393267) (lf 927851479636181036) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709958062288) (lf 103364025614356) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424585) (lf 1153051259596275772) (lf 3424585) (lf 3424585))) (node (node (lf 1400995) (lf 1144019866924613648) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 8855337975369133785142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726059) (lf 97868346441776) (lf 15906726059) (lf 15906726059)) (lf 3506559)) (node (node (lf 128655344099490) (lf 7379562404179991855128) (lf 128655344099490) (lf 128655344099490)) (node (lf 15906513093) (lf 14161313828) (lf 15906513093) (lf 15906513093)) (node (lf 16846332147) (lf 1153014974101405732) (lf 16846332147) (lf 16846332147)) (lf 1008913529518686238))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 819747494782418984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 8560136001704948105224) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 1153025970023153712) (lf 3408153) (lf 3408153))) (node (node (lf 10671546503) (lf 927828389891653648) (lf 10671546503) (lf 10671546503)) (node (lf 4362575931) (lf 900819985864507438) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 1098975076034150420) (lf 1990851) (lf 1990851)) (node (lf 3359063) (lf 140753864867950) (lf 3359063) (lf 3359063))) (node (node (lf 1035920284480454790) (lf 711652307095502872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194305118384) (lf 8265042167208377647162) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826572574767) (lf 16376021042) (lf 69826572574767) (lf 69826572574767)) (lf 109964249595920)) (node (node (lf 34637904994319) (lf 9372026936926361485336) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 1999059) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800631) (lf 1098979475154468900) (lf 8523800631) (lf 8523800631)) (lf 4496670764))) (node (node (node (lf 109962438189190) (lf 1080971125838446656) (lf 109962438189190) (lf 109962438189190)) (node (lf 3825655849) (lf 7822320299542938452008) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 16375726094) (lf 1007709) (lf 1007709)) (node (lf 3244331) (lf 1098979476093993010) (lf 3244331) (lf 3244331))) (node (node (lf 972878684850667656) (lf 116553870049296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356211743) (lf 1080969471201902638) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845)) (lf 3211625)) (node (node (lf 31338833158153) (lf 837753097467297816) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 8265069192104676802624) (lf 5302198343) (lf 5302198343)) (node (lf 62129856946281) (lf 17181409340) (lf 62129856946281) (lf 62129856946281)) (lf 878301993096364056)) (node (node (lf 26941189333009) (lf 837756396002197534) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396716473473078771784) (lf 1004406082808283184) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523833403) (lf 6936804525309719674918) (lf 8523833403) (lf 8523833403)) (lf 116561319460908))) (node (node (node (lf 44531361898505) (lf 1144027568137027662) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717040758936) (lf 1008906378532012076) (lf 101717040758936) (lf 101717040758936)) (node (lf 761941) (lf 7010609502809062080526) (lf 761941) (lf 761941)) (node (lf 3522875) (lf 8707908139066776682552) (lf 3522875) (lf 3522875))) (node (node (lf 10551960982613777399830) (lf 954863182198259728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 1144046255204073518) (lf 106115691405495) (lf 106115691405495)) (node (lf 7584161865) (lf 104464745218086) (lf 7584161865) (lf 7584161865)) (lf 3506553)) (node (node (lf 101716705222793) (lf 1143997876691910680) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 9371954905720602493000) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107185) (lf 16376463464) (lf 132507192107185) (lf 132507192107185)) (lf 86865915248670)) (node (node (lf 131954281685160) (lf 8264979101420431556638) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728659) (lf 6789041405042750504968) (lf 1728659) (lf 1728659)) (node (lf 14093884496544365527102) (lf 8707691958588081111082) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 109955995164718)))) (node (node (node (node (lf 2483101701) (lf 1008906383028650038) (lf 2483101701) (lf 2483101701)) (node (lf 4094107685) (lf 8855446048566051340318) (lf 4094107685) (lf 4094107685)) (node (lf 1777815) (lf 6494001586253917896712) (lf 1777815) (lf 1777815)) (node (lf 3162371) (lf 7010591507102250238000) (lf 3162371) (lf 3162371))) (node (node (lf 14295441557) (lf 927825091356721168) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610995) (lf 1144024264971190316) (lf 138001528610995) (lf 138001528610995)) (node (lf 106994141370981130044981282) (lf 17181081620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408207) (lf 140753864474686) (lf 3408207) (lf 3408207))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 8855392018564662329398) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16846250155) (lf 107763951239216) (lf 16846250155) (lf 16846250155)) (lf 107212987154448)) (node (node (lf 33538124898341) (lf 9371810764144247308312) (lf 33538124898341) (lf 33538124898341)) (node (lf 129756332376260) (lf 14161412144) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224480056519836713138) (lf 7674638258362913259556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144021518340046878))) (node (node (node (lf 22541666230281) (lf 1144016570873266234) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802102669479) (lf 927833887449923624) (lf 135802102669479) (lf 135802102669479)) (node (lf 794713) (lf 1153051256106614792) (lf 794713) (lf 794713)) (node (lf 3522841) (lf 8781587024572645507120) (lf 3522841) (lf 3522841))) (node (node (lf 31337759285257) (lf 1144001175226662928) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 1080963973643681838) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1098976175545794580) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 26940786663461) (lf 7379409281792660979736) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 8855364999165921312826) (lf 565315) (lf 565315)) (node (lf 140203907735787) (lf 114361557975096) (lf 140203907735787) (lf 140203907735787)) (lf 123158389325840)) (node (node (lf 25841409253391) (lf 9371702681051725103134) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 950356289404665892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 8560136017098110894116) (lf 16577781943) (lf 16577781943)) (lf 102258474057763))) (node (node (node (lf 25840603766799) (lf 954873083104755784) (lf 25840603766799) (lf 25840603766799)) (node (lf 532537) (lf 105557411610668) (lf 532537) (lf 532537)) (node (lf 679963) (lf 6936714440123032567822) (lf 679963) (lf 679963)) (node (lf 3506485) (lf 1098981675117281330) (lf 3506485) (lf 3506485))) (node (node (lf 1302683) (lf 100059182383120) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 1008916274136809518) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 103365099356196) (lf 7449944167) (lf 7449944167)) (lf 3342703)) (node (node (lf 57727649128457) (lf 954846689523761176) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 8855392024062220468288) (lf 15503843527) (lf 15503843527)) (node (lf 62129856913457) (lf 17181425726) (lf 62129856913457) (lf 62129856913457)) (lf 878307490654584856)) (node (node (lf 35737416605737) (lf 1008893184392413214) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 1062972119417978928) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 1153024869840420902) (lf 16846315707) (lf 16846315707)) (lf 131954482479148))) (node (node (node (lf 1225023080250851336) (lf 1144030864524427348) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 34638710399027) (lf 900822184887795756) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 8781496933888400261134) (lf 778271) (lf 778271)) (node (lf 3408193) (lf 1153051259327840312) (lf 3408193) (lf 3408193))) (node (node (lf 105014032031887) (lf 864793387331960848) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 8264979114614571089974) (lf 140200686117047) (lf 140200686117047)) (node (lf 132506789404841) (lf 96768432144426) (lf 132506789404841) (lf 132506789404841)) (lf 3375485)) (node (node (lf 6789194545579406164104) (lf 7600878297068635340824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 9371954909019137376334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419347177) (lf 17181802604) (lf 141303419347177) (lf 141303419347177)) (lf 819744752982736926)) (node (node (lf 1466419) (lf 7600923336363444011038) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 93467615510536) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141304358953151) (lf 8560136020396645777450) (lf 141304358953151) (lf 141304358953151)) (lf 116561319460910)))) (node (node (node (node (lf 1006706695) (lf 1144014371850010678) (lf 1006706695) (lf 1006706695)) (node (lf 1387141674337452068) (lf 837761893560320040) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 2023647) (lf 6789194527430081380360) (lf 2023647) (lf 2023647)) (node (lf 3547567) (lf 1153022671488221232) (lf 3547567) (lf 3547567))) (node (node (lf 3691192343) (lf 1143997876691730448) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1008922871206674476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 6789140490831622602772) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 8781695128555888640080) (lf 3539279) (lf 3539279))) (node (node (lf 15302172834) (lf 1144027563506122768) (lf 15302172834) (lf 15302172834)) (node (lf 141300197744829) (lf 7379562422871689527354) (lf 141300197744829) (lf 141300197744829)) (node (lf 7584194605) (lf 130853695766576) (lf 7584194605) (lf 7584194605)) (lf 3087294480)) (node (node (lf 59926672416805) (lf 8855337958876459368472) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 12348809272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706416615636) (lf 6789203550022498926628) (lf 134706416615636) (lf 134706416615636)) (lf 837761900606865448))) (node (node (node (lf 79791760605864921497911300) (lf 900827140743299136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651826838) (lf 8264961092519480180776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729113) (lf 93468018163726) (lf 729113) (lf 729113)) (node (lf 3473695) (lf 8781695110963702595632) (lf 3473695) (lf 3473695))) (node (node (lf 84628054252196339615170568) (lf 954855485616750608) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559227) (lf 927843783054671918) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 1098979474080727060) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 31339370061863) (lf 8855148807692109463576) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 17181376568) (lf 140203907735759) (lf 140203907735759)) (lf 139651063988240)) (node (node (lf 34637770711055) (lf 864777994169057310) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523123217) (lf 1062965521542905892) (lf 44535523123217) (lf 44535523123217)) (node (lf 206716105588792) (lf 1099008062457217060) (lf 206716105588792) (lf 206716105588792)) (lf 105557411594275))) (node (node (node (lf 81605370723237347941498886) (lf 1080973874818842696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362543129) (lf 123151745138732) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 6789167509130851991566) (lf 1827019) (lf 1827019)) (node (lf 3424567) (lf 1099008063396741170) (lf 3424567) (lf 3424567))) (node (node (lf 12550660251) (lf 113254932529168) (lf 12550660251) (lf 12550660251)) (node (lf 34638576082975) (lf 1008919572671741998) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257863) (lf 127554355527716) (lf 15638257863) (lf 15638257863)) (lf 3482023)) (node (node (lf 97318121824393) (lf 819738698689396760) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 9372026958916594040896) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722499121) (lf 17181474884) (lf 62129722499121) (lf 62129722499121)) (lf 1008895936929988632)) (node (node (lf 62126769446957) (lf 7084369466302363254814) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948553) (lf 1062972120223285308) (lf 16174948553) (lf 16174948553)) (node (lf 208915397443644) (lf 7674638261661448142890) (lf 208915397443644) (lf 208915397443644)) (lf 107214597963822))) (node (node (node (lf 1225023082331250696) (lf 1144037461594194016) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 94902964506261946789871642) (lf 1080966172666970156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826975) (lf 1099005861957533710) (lf 1826975) (lf 1826975)) (node (lf 3522881) (lf 1098982775300014140) (lf 3522881) (lf 3522881))) (node (node (lf 999903581552459918) (lf 1008908577555300368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866527) (lf 7600923349557583544374) (lf 140200551866527) (lf 140200551866527)) (node (lf 1080992019110232232) (lf 104465013653546) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473789)) (node (node (lf 1400875) (lf 9371765728147973521432) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9372026969911710318676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057660081) (lf 6789149506826970382372) (lf 132507057660081) (lf 132507057660081)) (lf 878304192522305566)) (node (node (lf 133603213631667) (lf 9371810767442782191646) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 104462731952136) (lf 729159) (lf 729159)) (node (lf 9445881518900173848766) (lf 1153024870108856362) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 139648916504622)))) (node (node (node (node (lf 10134560903) (lf 900827140340645946) (lf 10134560903) (lf 10134560903)) (node (lf 34638441930803) (lf 954855485616783400) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023575) (lf 1153018270757289992) (lf 2023575) (lf 2023575)) (node (lf 3457297) (lf 8707709976285125509168) (lf 3457297) (lf 3457297))) (node (node (lf 10268893319) (lf 819741997224149008) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 1144037459110920236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1153011674492731412) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 1153051262549065832) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120682653817520134) (lf 1080987063388209168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 8855301948771138011194) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177957) (lf 103366038880306) (lf 16175177957) (lf 16175177957)) (lf 107214597963792)) (node (node (lf 26941189349415) (lf 8265096191712208519192) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 14161674320) (lf 114912858300559) (lf 114912858300559)) (node (lf 974963) (lf 1153019372147982372) (lf 974963) (lf 974963)) (lf 1008898686447255592))) (node (node (node (lf 110512261111943) (lf 1008911876090232867) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825655833) (lf 9371783751342576058408) (lf 3825655833) (lf 3825655833)) (node (lf 15101272265) (lf 114358739402766) (lf 15101272265) (lf 15101272265)) (node (lf 3326245) (lf 140753864359984) (lf 3326245) (lf 3326245))) (node (node (lf 101715094446217) (lf 102258474057744) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244527) (lf 900825483422728238) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241445) (lf 1153024868632461332) (lf 15638241445) (lf 15638241445)) (lf 3195235)) (node (node (lf 57727112241161) (lf 7822176175558769311768) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 7822320312737077985344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144046262788374734) (lf 127555966140476) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 107212584615960)) (node (node (lf 26941189365801) (lf 1008893184392396830) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 140752454975524) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040507) (lf 6789194543922755797030) (lf 1040507) (lf 1040507)) (lf 109962102112300))) (node (node (node (lf 13825597574) (lf 1144024269602144328) (lf 13825597574) (lf 13825597574)) (node (lf 101717107875993) (lf 864791188308672556) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056347) (lf 6936768483318561112078) (lf 2056347) (lf 2056347)) (node (lf 3391803) (lf 1098981675519934520) (lf 3391803) (lf 3391803))) (node (node (lf 1548437) (lf 139646432821264) (lf 1548437) (lf 1548437)) (node (lf 69823216672815) (lf 1080980466318344238) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 17181212708) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 97318121808009) (lf 927825091356901400) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 9371873840927309676616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577312605488242360368) (lf 16376266832) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1144003925751349272)) (node (node (lf 62125695639569) (lf 8855256897381701435422) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 78074452492296) (lf 696403) (lf 696403)) (node (lf 208914457788476) (lf 6936777505910978658346) (lf 208914457788476) (lf 208914457788476)) (lf 107214866432046))) (node (node (node (lf 12013756563) (lf 711652306021711888) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 954868679756480556) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457348696) (lf 93468420816916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227973) (lf 8560226102284798001212) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 927847081589604368) (lf 319523) (lf 319523)) (node (lf 1144019871287689374) (lf 9371810780636921724982) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7449960491) (lf 129753781469226) (lf 7449960491) (lf 7449960491)) (lf 3383707)) (node (node (lf 12483649698) (lf 7822257240352062128152) (lf 12483649698) (lf 12483649698)) (node (lf 15772278987) (lf 14161182740) (lf 15772278987) (lf 15772278987)) (node (lf 141303419117745) (lf 6936741473815424745508) (lf 141303419117745) (lf 141303419117745)) (lf 927848736225869854)) (node (node (lf 1089973376418857106) (lf 8855337962174994251806) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 16375676936) (lf 974919) (lf 974919)) (node (lf 141304358772929) (lf 1153035865225297962) (lf 141304358772929) (lf 141304358772929)) (lf 878307492667850806))))))
set_option maxRecDepth 524288 in
private def p27966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c16a8fcd8bca3eb423f4fa5888224ea671cf13053503c650a8a19203e3f3407841a58dfe1bf47d240f1942a28641228791013a029c1348d2d1a6e03c45098125200e30ec67181bb034a34cc2b68d08a03f11dc17b8ec0a03b10cc27385b89f8b11b41718fc49ecf0b6c0668f66a0370b9c15b8326a033033c7dd447b885a0efc23d501787ca11827edc3e11fb540560188bf0a0270ffc1b150118b7e3e82807c3d909093e9623685a71f49402e23b900a9ffb16fc7fe8eb2a01b10b41e0847ca0170ba476050098dfe1bf47d44fd38cda19d437f86b90c621adc7e980e6a00f284c50c8a2303ce072c6844f9b9f36025435d80e70c7719e431d500585e63b027d2cfa50bc9400e11486578dc6195a800c6b31fff1b8c3144f9d83c201447ce4ffd9d963e827accf5901cd3ec67d8830a9ff71bcc37885da9ff33fd47fbc66d0cea1bfc35c86310d6e039c224847e9f2f0b247cb8fa89eab3d5437e4ff585620c2a7f9c3e704fe02027f8c47505e217cc22f80f49f7b11a4066847d0d5e1bfc04a82d71f793fbe23a82f11d693efe7df86308b1f0f942e4858e9fdb18e47d8830c9fd706d47104fe988ea173417b85f887e70f841f943ef86820fba7f3c0991efd3f9623284690cda1abc377830d0902155c2ed4fe38cea3d7c0744fe1897214827efc3e107dd3f7635c86b69fb7023c1f94fd980f607e2768ced101693f5e2e682b89fab090c1874fd19fa203aa7e9c3fb08fd3f460278a129f9f020c0478a1f07be10941f64fcd858a284a7e5c0e705ae284a7e4c5c5054e17627e3c1f11c9514be297853309553dde1588f769f8b149c2f34fc3847e08a27e0c0c7003a3e327dbc46d1f6d3efe37f86ae9ecf11b47b34fbd8c62039a7ddc47705da02a407a4fb9855617627dbc47f0d5e1bfc7b3c6310dfa3d9a7c9c46d1f253dae21583df1ed5196e33c865a9f6b3adc1858fb38d6e3ec635c86749f5f0ac47a74f6d9eda1a727d6c6af1f571bfc37e4fa988da169c16485e49f4f020c0704fa585be284a7d1c08f01c13e8623685a705c217927cfc2f301523b027ceca1d07a6288a7cdc43108fd3e662f28f978dfa3e5637f866d06153e4e2328f4f1ee21bc41fc86f30d6211fa7c8c46f013207c4169827b0cbe1bcc31980e69f1f169c1648f709f1b022c0064f8b81523ad27c4c47109113e1e1a583749f0b3b7c2ec4f838de61bc27c0c42b1efb0f7c2318f7c9eff11bc16080cd01cd3df60438f729ef707c410c4f798d461ae437c85d89eef176476f8eb68d3f1b8c34f4f7587be10947b9c3ed1dc63ada7b8c46d0b7e3d3c2f28f6f8de23db637987009ed70fb405a8f698d3a1bcc3134f6781ce100c2f24f65813a03127b1c5d908fe3b7e76f86f09ec3014403a4f5f8d7218e27aec5b71eb71adc35c86e69eb30c2c7abc6311eab1bfc3364f53814216b411a4f51858e09146964f4f8b7e17627a6c2cb14253c462388f10821f00540874f4b88760fc27a4c34107e1138612b84370171137e27084df08413d1e2e685ad0be500ae0828263045e1084270802a80ff1284252807f03fd3d163738f438d7218b27a0c4bb09e9061608381849e7f137429d4f3d8af6079a0c0c50703013cee25085209e470424791402b8056049a19fc32f067d1ab6084858d03f91a0635686809e730e142304f378706118279ac4d509553cce1a6800c9e6312ec78f4f2f88761082796c58903f53cae28085208c1f1bfc36e40018c1e0002317c50f08c1185e30b862e9e5313140894f2780561082792c4c90227040c0894f2380f63c52320c6eb0c813c86366851a8b5f140c2828460824712ac0068123095600342d780ab046d3c7e2c485929e3b141c0c14f1b8aea148208bc103022d3c6619884cb06893c5e08184bf02251b6e001834d0122110c1ba467f8db619fa78ac58903fd04460818110822b040c26581148d8314440c246118c221b042474f138a1a060a788c439090d3c3e080801b035e0472786c6ff0c613c2e25e84f29e13101431a86e30d513c1e08480d101a607fa782c01909a20472781c30f1e031b8437186708c2b250c0438a548c271b9437386130c2a1a243168363080202da77fc6e51dfb1b5c3444efb925e139c49b44f98af213de27c849109ed07ae2bf81ea9df307840e489649def07340e18a829deb11c41f084390841303609d812f18193bce23883cb06f60ea2778c0cf01e53bbe286853c9ddb143c0c145cf853a0dde2e885cf09550dc61bb840b06e13bae08184cb022d142e0278ee88a13142c28484609dd3249c02989309dcf03440064ee58886031a771c6b11dc31bcc34e4edf8de61ac276eccd302ba343a34ac6150d290ff620183fd0bc93b6e239834b06f60f241d44ed98b9a17d276bc47107aa121276ac37b071d15062e6858d03fd061e28681868a7f150424d853e9da702e4768c6310dfe1892767c46f019a171c0748ecd8bca3b2e31c86b90e0d3b260bf818301a6143c064c51108c10306064840f01810a5e1448184852b0a5c22f829489ff133c27f852c81ab028c06a80fa9d8f12ec2794ec5849e3b0e151830a9d83035c07a4ebf83e208a275ec41b081a3aee02083729d7310dc12485b69d6f11a4212846308fd3ad606780f49d6702640734eb188d20f1421884829d5f10c423d4ead894a124c08b4eab80f607f2754c0fd021d) (ReplayFast.packedGroup 6 0x17cc2448d730b9210e42ca4639943e22c449d82b7142e1714078901913520334150846f04ce168416d8a190bca353c37f87070c020c8c36e86ef0d72288c68685d70c72155407383fb0b65287e458893b056e285c07890191352099c23883171442122404a8fa49277099c4588a1f142e24ec51285ff0556351a49dc93b143e285c45880f1203226a416d82ab1a7124ee50f8a17116203c480c89a904ce0bbc5108a251432024c04a86ff12761a6c220825d1fce0312510c8b101e240644d480cd08de0aec17780e7144a18e42d085c70d721c1c2f24a1f916203c480c89a908de099c17380d30d6e038451280830b423d341948601144618c450f8fa3127610dc1298a208c63119c3184f4d916203c480c89a90476097449d8f47886e288604a8a1b816a1e4e7a285b68d6f0b9c23885ff1e8d08ce37986de846308c420f82328c6316fc2d083df08521e4a133c0f1116228847b38a1708ca10bc234847f203226a406686af0dfe18c41338f4c8d3b17147dc4267916203c45108f67142e40644d4842f08d2119423f86af0dfe286451282ef0d621bcc37885c504ba3cb450f82670bb2288c15085fd0651099e45880f104ba0284510842f08d2119423f86b30dc61a1c35b86b90dce1ac4379869d04ce03140608443005a286c27383bf1ee7404c2d94ecd9d9a039a796c08f1e593d9e45880f1203226a47b3893b012a2884217846908ca11fc35986e30c520adc06982531f4e02d27b3c8b1056e034c0708f7314413d3649d80951f953cb6050843d018928662e38f6687db0f7c1f64a1588ee3e7a458ca191e5a26a450a893b04ae02544588a1705823e547bf48b194323cb44d48f4d116228640698f2d1352285449d809504ae10dc2378a1d0dfe18c47e8502985ea3d1a812c2c11d8a19b433886ff0dc618c43708f7f200b0fec7cec4030b6d285650c8a15049e11c422084891e5a26a415888b11f3a0c2c18882cf20493e7650a84710882121c45883b101e2028479689a9143219bc33986f30dae1a7430f8fe7018600b40378f9d00ed3f9e041808f206d3cb650a8471143203c405490051d6a285c15d82f9144a11b48148f2c942b28645108469085e119423f86af0d6e1acc37f86b90dc618c437e86750c523f9c49d82571e5a26a404a8f7f016a285c04180d301c20a8450a4f2d81e202a47964fe7885e11a4232847f0d5e1bfc37e80f101423cb44d48fe72076285a7f3c469143210bc232847f0d5e1bfc37e80f101423cb44d486b70d7219d40698fe70542093c50a4f2d81e211dc8028eb51e5a285a81dca1920730b042178469049e3b143388ff720571b8c20186e10b6d40a637e86ff0cda3b12803c5a105863e627fcc0e71f9f3d5c1874f719eaa0c32796c0f105760be451285a10b8e179250acf4d06151e4e1f6869d0d461bcc35c86df0e021be42d985e30a8e17523c8cee10dbd099e2318fce834b16847b840f18f221e4c50a85a501e2069415082b7142e09040f885c51ec6288413389a901320b4c066865484cf3f041338d351e5a34727b1c469085e11947b141a5942a06944d4809901e2401c5109029127640e407080cb2056351c7fc8d72a073285412484370b4a020c05a8f451d7140a68038a2108e206944d480f1142a110424485ff205628940658449089e40440708fa30dfa020c50f86ff08521a6c1f65007834a26a42378a150b4a10bc232847f0d5e1adc37f86b90c621b9c803846f142a032c0699028834b03c423b9039144206945128fef0bfe103c2445039819e28542d28469085e119423f86b70d721b9c803c0e1200e3ae449d4655845209ec32a865f8de6197a81bca1f205f0f7c214846707d9194e37f8652a00f10bc50a85a5200e1a7412086f320131b7c2db500788ca3f3a721c1f11c8506963c9879101e23f0449d85bf142a169475c81a50db93f060678477013a110475a8ef109120c5c18d8fc101c13fe63c880d301a2285c0bf8d0504e634a42c482009fcf03847b9c083085e3e8c50f8f5187be118c7b94d339f561b72353c6ff0d4e10125cbc2c71f2a3f9a509c4551f41121623883db087e1212078ca151432091407889a901320b1c7fc893b04d210dc7a88d371426401c2fd8a2505fa16fc0698b969427285450c82451ff209a469b80f113523d4449d8437058e02642378a211fee0c3c30384650be211fc69986af0dfe284c31881ab01d53e5631882a71f293fe67fc8a2108e2110450a8a19090e0f641228263200d3fe650a8a1901e226a47d8c2c7013211bc122842f1ff13dd61048ccc873f118c7ba40f1942a286412280cf073e24ec1348097086e34dc07890070bf6289416485bf172f402450e40f1942a2864122839f04d22e5c69b893b086e2884303846501e211fc50b86b7057a3ec233bc6790ced28763368625061602d41508fa6873f033c23b8a19013a3ad4778902f0882122424388b107b2288c0f6860503c217c42f68b8f1a2e284c2308529073e287281acf5d1d6d40be510842f08d211dc04e8eb50576285450c8245205e181c23280f108fe285c819c6b71f630a9c7d8503183920c3a817ca15143209141318d36a05b1c14349c6d70d2540ae2ff8ffd144940a650b82d31d65409e01880b8a04b078451285fb14453ff623782e11ff9408e29b834b06f60e9a75fc5a504823afa810c4690b4a)) (q (ReplayFast.packedGroup 6 0x3b3c2338949136e02540438fbd9f7a0fb2864c68706c543168628a809d9f3b3c54090c792922304018905d14f53b3e2338ecea18b11f43588ee12187119c04383ec9d9f120c3588ee11d9e0fb281bd03701c940860669020a18316fc859c5a1216542fe04a90bd80a21bfa85dc2f7217317342f950b78d2618da85ac5bf0bc53e761298f9d016942ce29285e2a1630d141c74f699ed202c2759c4510bc5284e7868fab14263aca857c253010e286a246c439091942b63498398a15716fc854c5a10bc5429e02782e301d63b2c2f24fa19f4234cc75c50a59dc20faa7a2d0971e8a4112851c5ad181a0112850d0471fc60e6a84fc6350d221bfa84ed0971e8a3ae284dc5c7213316842f250458492411284bc097049202e284ac5a104cd1aa635486c6a127139c7b9509189821482055c37d08c1029605580a4a11f3d7c0754ee388c63adc77183eaa11b3eb423f508b8ca63afa844c39b205a179a843c6950db1285e1a38a16a10b028c00650838b4242062df85e4a0ff103c778507d8126025477889b6a0f71e441f5506586f60e9a2cdc529073516562cd84950b294026215846707da3dac7708403201140862e382d31445403622983969fef118c23e8ee307d93f4e284853c9f8b16b42f94fbd9ed202ca7dbc43b1e913dde36184e70b753c1678686af09053bde2df8fc49d9f021c4a44ec986960db2606c0ab00461082052c0a500191bfe23590648de711947bb446988d23fda376c4691fa5184e21a86128dd7041c7644689819a1a22371c0cd1f6d1b862188fbc8daf10bc81046cf85b63b3a365c4692019043e25b810e827304e460646b983923bda33cc13f1e0903a623780e8890711a4241411d81fe047208dc0ff023505f6080817c867b0cbc19e433b865e0cea1cbc46b072d0fae1ef83ea890311a424045e588da1792076c46f01d9039623780e481d711bc07545e788da179a2f1c46d0bc50e76235839c873711ac1cd439588d60e521ccc46b0731199e33c86668ca319e432846ab8d721aaa310c6b90c411a2e35c868a8d531bb4354467d8dda19f2324c6d70c91187e36b861e880b1b8c20246c38dc61b82326c6f30c99197637f865c8cd719ac36746bd8cd61b2a341c66b0d05123e375848e80031bac000448f8d7a123a35fc6c3091d1aa635f848e880b1aa420246ab8d56101283cc5a1144b171c0668a24823f03fc08f447b88d211ea83bc4bb0b2541d604c80e788de039a839c43108fb11a423e43ef88760fba838c0cf20df027407a45e988da17a275cc5a51d713f660848fd89e970f847a54ef188ee3bc278ac1091e293bbe26e8eee9ddb041c7764ed988ea3b622a0c1090a81061e0838186868b0cc41a24297820e0a5a040c3e7010104a6082812882570414095417f820e05fa245c4710915121e2388486824f04140934125820a04921fac3e107e90fc61f083f0875311cc1d4448d88e212321a9c33306a5060e0838182875711cc1d543a788e60e9a1d6c47307590ebe23983ae8bf311d42fc45f588ea17d20ffc10903fd0806084820083fb04240fe41f9821207e20fdc10903f53aae0848eaa81f311dc07c40f388ee03ca760c4771d8103d623b80f481ef11dc07b45f388ea17ca2fbc4750bed28661798a188b1f16a42c74181820e0602360c1070d813b5e21f8ed681ab11dc06a506d801a3e3404d80c2a0d711c421f83db090d417621f905c81f711dc07d506985763ad623b8eb4a0cf034c070502388ea408a832c0e508a60e5a831c00301213abe21884690172400475750619a6616da7c5c47505f23e2a1b0c4eb06c1417e32f8632a0bb11c41ea8486a0b71a8c37c500f88e2403a1b0c035086e09641b084030c5b02e431686b90dce16ea82cc09d203d11fe234847e9ecf08cc2ec4689812a3d9a1b0c3e1086e096427590590b72100437286e70dae1ae4344862d06c202c419b808307e1416621b8259006a13ac05c8f450b71415e1e5838ea0ab1b7c2d9505388de025407350519e020c22827cf55061d1a367aa83088c1f183c346504d89d216842dc46878dc61a1a314c6290dc619c4185500788da171c803504b8b721b7437ec6ff08da1bf42f250498b8e11b416a85a70bc9411e2948a4e9f6f10bc2e382db1f6d41162d285b8a08700cc03b4ff988de3fe2820c4e909d62a3281fc34706c51b4e37086e30da53e6e2378f9a9e27041c789503d812a02d281dc02f01713ace23782e11d6540a623a9028a0470ec41dd902314f940de0278a4ea06b16742d284210142297a351c6b90d45188e33c8622a0273ffc30e4fe78052017a7f1c6ff0d193c7623685a11fc502ee0838f1c816302ec1fd80b09fc7149c2af85e91fa33eac3684fcd8ca619b27e5c0b51f733ffc33843ef87c20fba7a4c3e11e913e96275843300660d1c1db83629f3f1aec7ccc67706211b5636b86d499c716b46718fe89f2b19b41874f678b8a16845124f5988de3d62378c5b7046708cc3784f57858202541858f571efd3d3623781c9009e3f8c1864ec59d8a1a74766cf830cdd338e2e682f501ae338a512c2db144711b47664a1b886e286a510c7910b6d287e2368f98943311dc05480d701f5285e273836293530dec230493b8b7e3d8a458c2a70c7317147b14489885e40d2133c46908ca16fc7e640f181e222c41338471143e18e451285ff0b5a) (ReplayFast.packedGroup 6 0x192e7bd90491f56192a579caf313462c4459a8eb91ef619443744af38852119c54283ed0b4a1a7c57991178dea1a72327c6a30c9d44561ec848a9d7f0b5475f4f7b85563dea889cf890626103c07a510d9f064432801d0490b4e0b54801511181c20c841898e5b1d1e09d40c28e06a21f1bc434e5003a0061c0a72ace550626393a886c5d905420382885c5a520c24122884c3c5090111a6163809908d20c2a772c04104be0284772510781a629ea53ec46514fa11fa37ec6fd0d5d44163718946a2070b5c52a51019f06176287fc5270bd143f60e685270abd43ee54d82e314a943e685b839aa1ef094c24450f58b8e0b642f2503b84b240ea879ca130d5d43c619a8460a1df3f7475b50ed9d723d6c75b50eb8dc629da874c2e3208d435e231847ca1a714dc1d34fbf9f7e3ada866c1cd009e01d2863c04f149942be01884e71e8942862df85a70bca0b7c4d8509385ba411e02780eaa04314440c14fbd85ae03a2541c4c5022d2a061298a7f8b4216da53ecf5b1d711afe35f8681067929ee2e6829894bf16fc2d085d50b66151c2f14a4f80a2434c1cc49b780a2039237dc0cd149d18fe2d28097215d184e341863e80ef184c37d808f00ed23061a9842080ef184c03b86fb0882432c78847bd813240823c8c7910b651ee63618687080a16e41b180930476424a37dc07720ba29ec53f842708ce1bec04187b9136e0fb434d8fe30c26027403b905d14f6110424383cb14fa0d1c1ec8a830762411c77847b98df629fc03b86130882121c1e58a7d11820144233905d14f60d1c1ec8a83084e0ec486390a10d351bee53f807720ba29ec3098441090e0f2c53e834708d60f64541842707620f7c37d89b7013a3bc4061801d00bd1bee30980770882139c37d8a5f0142030c062802d1f7a435a37dc24101321694355c5bb0d561b9a333d0cd01c9106624e8592810309ec33386fa80ef184c03b87b90f7a2a04047843d07e60fc42638f210b263b9c2c385890706003420c8080a1cf3f7423f50e58b0e164a540c61300ee10f404790e515020304062809f008d2a0654090e514f610b423288c1078211f435986c321ad439603b861321c710f40478f48a1c3188c37d50df8b9a17e286ec2410b6d424e01680c6a06f02840634ff386960e9a790c03b013e030a3ddc40d083e030a3dbc41f0189139602880e880ef2a0403b8a7f1d6e1ac47708a7f0673118c21290c680ef01dc53d8a8106720f044604339a12601dc53d8a8114fe118c212861308fa1acc361868721ae03044608f7301e200ec19c89b70c2602743dc87bd20e2033c86d82b91fe6003219cc613084a118c23e86b30d86435c06086871ee603c401d86b11dc20fb41f583391f0615143dd87b90f6e1ef481b84e51e420a8486dcee701c143661a390bc9dab0f3476a4f219ec6177c2e085c3091e3c8281bc6b30d861abc78685bb0b66100c1088f6308aa40da7b9c03309d63dca86bc613047616ec2db84eb0b4a03c412f8a5ea1272a0403b8a7b15060efc53f8463084a184c23d86b30d86139c7fb86db0b76020c016823b018141ee1cd80650abd408e2d390808db71a1c361909280ef184c54080770db6010407888c114fe109483d8083017e16547fb82512046181c738507b950201dc36d87b90f7a184c01e8ee70082110c070800d0136020406282b903ea098a81ac6930d691b6e53f90350c2641ec27887b90f7a0f5c36d507ba0f603c2866c401072d40d63098443206a0ec4866503588c6109481a507b94fe184c23184250f721ef41eb9035218e3b8412886df0b76138c36dc6db1f1940d630984430182030c11d84150832107481a836f0b6e0cdc83d506d85a6033483a407794fe2a0454188c1078a118c212847d0d621aec7708623218e0f1430984430f721ef4836802d008203c40ef8076a0db030c04f906ca1ab14941cd83990802434e22980e4a1a316fc29285e307fe0e6a867c2d31d7d433623184250c2611f47fb86b301061b0c06180c1082a106420e823b206a16da863c08307d942b60108170a08f0134823839aa14b0be407a507d84a616da1c1c3e108c20e0c1f84fbd9dfe0d8a767c0510d9d2a1651083ec94db00c48494a4f85b6414a4a4d0ad0e09184e4a486130762293c215843114fe3c445404a4f9d9e2a0c1d888c1149e2a04788906b090e122c53f8a7b081617ec23383b7150a29f42df85a106f60e9c29185650bc60e3c38083372149293e1d888c108ca0f041dd8a7b14fa408c1a5837b150a0e9c2df852308fe293c3578fab0bc6179c2d382e305b229b452f4ecf876223041e283c315023b3c53d4613929210dc30946b9872a40b42f146138d7229fc3098fbd20fa2a04862c3d91e2141f64a4846520f929b65368a15136d184e35c8a7f12922a0c7de90c508ca2a0421c8f1120ba184a862cfbd15061ae453f8949218a10e478890c70c2729ec865808304a6139c30985baa13f3ffc84f50cb87120fc2863d05d218b3ef44a48a8120fb11f435986c304a616dc2018eae9f7b431c5408465129223040188a7b0d7229fc21d8a8108fa1acc3618fff1f3a020c7a446b99182252423386b9218a021c8618fbd0d4241f430f804d00dd431623388c1129200c453d906b21893b3e21f84868d7323044a48ecf213a297c86580cf015203d417c8605149e07a435c8d1aa197))) (q (q (ReplayFast.packedGroup 6 0x3a12899c437016942be21b90aea25b11441ca4f7b8b4a3dea88fc589222713042c950f98b26131c1f850d98b4a10dc836d06d227e18d283ac4f106e93efe2df8fa18b6e34cc2f14f7d9d6a433c053800c9d1f17142ec4af3886211fa195c2b7065525a606b80f6883b103c20e837290d33efc83a421b90d2098410d84d71f423df44348fa104c2086c26b825b04762bcc89e8321064a118c2ca89690b4a16dc3738fdd08fa3a3c86c89830bfa261489a82df12b143661e288889d1f118c747496992d2443c155869d225a388c37c86f50bfa3f74361897508fa15642dd4af395e63a1275fc4a10b2d24a675f8929041a082c6674ebf9906347c10a8cca8cb7412432d8ebe9f43098410d84d710d2096c11d859508ca11fc6b986b306421b0c6a285b7056a16945324e8f8b4a443a5bac5a704cd028e051900a926b16dc11985de90d3086c130825b10d225cc5ba8935166a2604130821b0b2a0adc6a282b512a12dd63ac875722223a3c86c898090d3086c579825b16ea43e47d0886910d62824888cffd201543e67d08a0922a62cc486cc5950556349c6a281f90626433e0518eb4a10b033c0704fa1810e16546464b758436096c11d809516ea3dac5868b3516612dd6071821b04c2096c7d08b0d0b2a2dd41758d4d05ba2b72747c97303e2260259acb351d1e41b27b5c0871ed53ff605390849fe310a42198992965b17fc5964b6d96da14a45704b2d9f122c46206840f1fe1196621b8031212d086e1308af3043619645968b10944328841f54b358132433a596c5a5047610a4233910e9623444c742823b08520f7c2d2863f125611bc04c85b70dba3eac3539011130a17fc2458ed712f60d1c1e5897c8cb3086c57991131d0a098412d823b162227940f88b2d1f12103432c8a0d0b2a0aac59a83130be617240fd9156966b038472780d103f119661308af322262c4449988a904763a1410d8b2d1dae27ec0188097086e279475f86591e86425a596c933086e27942d285ff226e2832588c21b15e63a1412d8b1106360c842ff80e1019603440fc8b2d1ffa2cd2596c1f105a60aac7254b11843602642d28af31d0a08ec76b8b2d16222c92747cf5f0cb12cb67c4842309160ec410d809915e63a141308e8f12fe23d401890970c4a3c347f190d9165a44948578b329d1f086c04c85a504762c460f880cd05a608a432c8f5f20e9276e87c80ec8b970344070421b95e6444c742825b04362bb44ed85cb06360c842ff8b110b2a0b6c1558e768b97096c1308af32226086c4b8843713b63a1457680cd04763b5c7c48b03081a172c070845f1d1e0aec4b8809511ce039c0188ed29d1f096c1308971012a17cc588913311ce2aac2e390a68b973e24206911313b63a1457683130b2a3a3c58885cb08be17ca2e5ce8515da444c4ed8e8f16223e24203848b08e244642e485cb03f6444288cc38108c1444e06780e10642444a10dcaf31d0a086a747c2db1d1d3a1606982b701c124a6643820918f9086e579826104b61654494826104b6086c4b480871919086e130825b0b8a0aac7d0821b1d0a0c9418f8e8a9d0b098412d8945055644640708e2301a207e4727820d1b662a0c08b8e85092606340c28df4a2330c846b9421b847632f418f8ca7043625127d0c23b1cab021c8ad49298476275449485c50556021c65e831f22ba329a579caf3223e3e84130825b09ae39548b2916713aa4464494516784b609847d08e5522ca135c041823b1ea2456c4b95165961a2bb48b1c5c522c30aac7b14e5584c2135c88f859504b63e847ec8083047616948b0809922c63954232910f143625fa72acb3122a60aac72a51638b4a08ec88e51618b4a135c3278a0913ca457e232910ea2af455c4f2515d843626ca72ac2d31ca9456e04a8f6b88ce3daa579caf322b317fc89e515783e2396a8aac4671ef33de41f6464f8b4a447210cc3ed0c9e086288fc26115e6447c7f75153966207c458651218856446623390c3222f1a7c88b4de185a205e46f04af39f42020c130825b04762bcc2d0911d2232448421b864b12e1448611d808315e6168488e85bf0b6e192c36e8fab0bca0aec16d912113b5446611d80830b4244747d0825b15da3e8488c46d788ca1b5a89bc2d5226d45460c48197032a37c28a7c18f0322387a8a6c4c9022d4486067912089af10bc26b4ed1812a3b44829514b888e11fa8a4c5e9133f3eb423e44d7885210dc4cf44d589ae1354210514788c60fb28a2c18f032a377237ec6fd08f9450e2d085a511d945062318a849f4316547d0831b1ae544fe36185b6a257025c05a4fa1a256098415b80d30106024403c807b20160a642de8fa0a24f35148938d269f431654130825b047644fc6a282b514ca26f47d08a9aa27f10a48048467225a2a1289ec5951ae544ee2d0911c9f433e84170913b129d416e82d8f4ea2770ad473b4b75933e2dd45868a09227316fc7d05137941a44d62df90610bc944ce2d085a5162144c62db912f9eb611f2896c5a10b4a25da895c261056e0bac883912980f6024253ec43714f919462c48eaa8bbb0a64776829484370ad4214846707da1a9434f86510dea086c0cb85dca24f082466e512587a6122a891c449088e288a890c0f5223f028c048465b8cb61c2288ec4292237119c54251198b42020c130823b0c9625fc7bdc0971435) (ReplayFast.packedGroup 6 0x32d464d8205195948362048460a3b316248ec51c189ce4702905c6012413459489e5207885210cc5b05205885244d2901c34d06e9480617091ff848244d62d09134a3fb3d0c81e51fb898216428fccdf71bba06546c351f788e60d2c79750f9a1f20fca8facd33210543762d2842f21b947ce1758ed89427284c37750ada15a05d28f8c2d722f147be2fe902884fb197413e51ed85b21bf2856d0ad008947ae16d909aa3d3013c0e18072a3cf025c32d51e58b422c52852d0a51d69478e217847f0d661b0c7ff8f9ca3c31b0c8ee51df881a42e28edc5ad05de028412e80c1018a110c8ed51dd8b4a43728edc327046e055c0108046a3b313242c951d7a26e27a28eac2e315c5474e16d91d19f56420a8e7c25320794736010812a8ee309043b84fdb887a3f6a8e5c2a9239305e413e51c784a609044ba51c5a07a400457951c388aa03a28e0c2330b69401e1519006944b025451251bf819a0a9c7a651bd9f0646ee15885d8a09f0b348279082a373072c2d08527059a3d527c3cecd06190f3e21f83cf1f0d3f3e02782cb1f9e03aa8dbc30f1f9b3f3411451b585463d5a6fcc5a11bf2378e7868fab1bc53fe615781d5062139d61678f5908aa287a729c0cd05823fe2726c08d001937e612b84371be31b742db4de3859e426422a905295ff0b0c82791a684e7024407042718b4a168457f426f84de37e472982731ce909be1388df104de378a138c27504e23932701c33307c610826c2cd85236a065c0c48e02a36b38ec0c88dda8f6f10343db51b38886030c062804104c546c621485b6a0db1c0432f827a8b773e2424383db0c0916d62da83f90b751dc62d2906c8edf1dbc3b8800ca35f027c01e80c29d7f124c75f51ad887e0f3c243514f881e121a77fc40b090d0d7e8d483370b763bfc1af50c383aa0a9418450a5814e01e40064fbf8b423efa7c8c0cd1f2140ee21b903aa13b10dc84e4f45886e3d127a6c2cb1e99424e0c4914ea08b02648494ee3884a3b8a7f8c437208916362df8fa88b1710dc7f8453d81524292087c42b218503f607e810e893b162c250849d0a7a16342fc463188da18c28d5c09d201546a621c83f0a34f171c1619098a34b09740508e44a2fb149489685e68ccb09ec332865f1ebe1c048be51a39fda03a28d0c47b077e1ad48cfc6d50ac13cbe1f08f2ea33b0ecc1a383948de316843788f4ea337035c07951998662129c24b918ca32f46543f182d10ffd465615f82bd0fad37f66fe8e2d03163a028c9c42522a9445e2318425222e0fb274ec4f302723a7282bc331066a415a8c8c4391fbd1f0e3e187d30a4a1f3a8c7c331094e125c21e918d8b263f7a8c5c5d308c146267d091878d623a5e7c1869c9d2b3a54715854b1d2d46168b38cb7040a32728c1c53b075d46060af8112a2df139c3a84c11980621f429587f4980714a429287f8827345bc43a4133980604cc09c8d79028630428bfc3310666110c1b9517d819a0b6c2f2840301cd0a4614884609bcf43646f381971ba543660c481911c253aee2218331066613c475d4ff788ea0f8c1998bd78b5a2f5a272c2db09c9303e21e8c0e983b0cd419990d28267300c60e8d9102663702764c1611e2d2f5e05084208bbf095c899427987a23b2213bc27908aa09da2aec1d90ab9175e2eb84470bbd157628b855c97872f0c529804f11892f0e02a8bc2979f10bc7fb4bc7849243625e1c05111752f062178f04976b111c22a8f9a97630b8416d8a5c975b2ec45da8bc3032a2eb25dac18b17692ec65e38bb1031e2f025dccbd7177206540cd8bce97732ec40cc8bb8974b014456b4b9b97362e940cd8b888cf30424083829c81ff03fc33c4f55861e3d542f44bb583122ed25ebcbd7178e065c5da4b9197122e440c48b8ca2f72e245d28197172145e6066905282cb12fc0b2811282fb13f40be517788c61b8a092c027024929161718b20935f2b0402888d2935b008426c81268f7b169c3de49ab88ea11dc4d5847508ee26bc4d682db148926be23a847705820b0c4d7517582ae008426e8126823f006408f411d88e611d429f401b803606ec08e49ab947626ac1678a3e823b134c08e48b380d222ca86bc42521ad1af635e8644a2e711047c44d9785ae03347824ca98422084c6d9422785b20b8c4da4225844e100c1124c97992e32a410a8d96992f082c1048c969e0b01441dd8f0501d145c629585e69c8b11040624d9b9c8a084c1038d9a9c8b36941068e448a6b323c66f82131a6d0d3e29a834f074d45a61bd83cd0a3e0d0c1c75035885a0ecc23e4fa1885a120a6f7d035072937662d08fa0981f023c1f84c05835a1f6a601cc05028a04ec0a78c02980b30140a58135181d30168b48c049b07360c6f78daf031238726c1cdd9031606546c14dd99b22063c6ec5041a08203c28b7c4e710a536de31186ba9b0b36146db818d1b2544be13a8d048a1b1b04286829708c116e689785b8a2db00ec006516b8322322a8b4c13f1ae938260bc82d719ed36260af81109af735ec6c48e090312366a6c4c18d032236226bdcde31ba2065c6bd51679c8e36741098caea2cb10e47c4515d86da05b41b7515b8732455e222847c80b30164006509788620f0401884832002425a8a9c105020605ca891c0990b4a10bc170912321e743cc23f513f8d863ae27a4c43b1e92020c7bd51378106)) (q (ReplayFast.packedGroup 6 0x183492085230a6e11947b18aa908fe11441a383b31bdd0cee12781dd252a0aec1658475060616b4814856b21be183429185370ada15942b4833b06a6165469a8d5f1ace097c2758a2f076628c21a9c0a10b5a437c299853706aa11d41f0843d08420d4c606808f01850cee94a82cb049e106c4b1833b012a3dac56e441b88664a5416582b1049e11947b1847f08a21abc3598fe30d863ffc8ce900512be138401888d686770f8456b833b076e236a19dcd111ab61bac52b818d19f500ae12781dd05624a5415d82cb058e0c0c071833b00562a9c20d90b921be18349208537085e11947b18aa908fe115435786b31e1a1b0c80280e500a2233a20dc443083e106c2ce85a92366020c88e851b0c7a16545878d3504c602fc83a463d87de0d042c984bb06d9146e1d883d71626123e2329086805711d418185ad205215ac05090df0c1a14dc2b685330ad2123c2218ee50a3616545d38d351abe34646b3802b00c233ac623813b1165146e0508f2f1f6e0d040938371017e08da247c7e50fce2b3c21784651ec611fc2e185c10d621acc35d8f830d8619dc0e7c5d70b6a16dc18884ad0b46123c36686c5039d0cee12781dd252a0b2c16383030676099469a8595154e3edc041924112ae135e23291e28677093c0ee82b1252a0aec16583030b5a40a42b590df0c1a14dc2b685650ad2146c19d863d0b2a135c69a8d191ada359c13584ad025a1d042328f6308fe11542e185c10d5e1acc78686c3200a16dc07285a300d213b438c87170d511d0694a82c70596093c58688f312c518f694a82cb08760fbc7db83412466020c1b6834d0c7a11948f187411c9918f63f88e4c8677357c6978d111ab635642ca826b095a0fa41a0812d1aa20dc419d81630d02335431e8015032e3aa228dc95d15962b3c04a843708ca3d8c23f84550d5e3c34072805111a9073e25684ed039e146a843c42f226115ae814856b0c192cbe2af908707350d7e04a925483bb093c1589025252a0b2c163928706be110459781dd20ba45cc24383b124d616545518d3504be4794947526b8882121c1c48c0e83bb093c93581dd1f333e643744b2fa2e617ec55d435fa50e4094158824f06062cbc1af859505723512479c08720110d7e82e86271e220ec41e5835f03c20c44336866f0ce23c347f18f830d863ddc2eb85b5200a2c8c2a38a4e86bf222447888f3086e40f4273834701060d7a597d287165e4a162fd9114965f4174812824f13062ca404a8f6b250a3c441d883cb11f249545975287a53216549438441174e173423a80d308c20e042435287a53216545d3824f1a6a0ac42e68475060609ac94b862701a6118482e837b0b160e046af888f207a021c9438d191e7205a46b685531acd223e44783bd07862642447c88d076a223a94bcd730bf62e9c2e6824f08ea034c82e8461252e0dec6af929b012a3dac5b18b6b076e246a94dc99713360edc44a46278c4e3ffc30b8f830ce21ba42eb83110aaa16d294ccf1107c24a5e2e6847501a6446294ac2b1049e0c2c33886c3200a4992949c6d50ded4a460f088cea0570fec8155031859640c234ac6950ce94a3e69a8d5f1ace097c27c528d8b420b3c93dc5bf143d2c361818b0d0c0e0bd493d8d4c88d30914234528b8a6e49da944c4e724e149ae128926aa50f07840e588d8a50b40945995283886644d2940c24111c549fe1208afca4fb0724567527b85962b7293cc67705620c4251bc255048a28da2b5c6070ad649de2d682f521bd49d67668308926b169449a5273809e01444af5025849e4092767c5a11d9d49c62d082db0b8e4264937c7030d8616ca936c24f200d49ae27485b49e073c0c2db5267859e499a934c1e1062125660e48958a09f072482752678596259a367c5a10d9d3fc62718ff0a4cb0c2c7ac92638cde1124930c45522013cce1998f32a4bf075452d525d83ae0abc188525b8ce23fe292cc5951a6916ee21f85baa4af139c2b05255806201441a3909f09c146f68de86dea4a70b2c46851258bf64492928c2d71591493e05285ad1e5d18b621b803109ce18b2926c0871ef1492e0e288d2a49306246da52478b4a09142db5245897213ca921d2430396075c52b524395c6070454e4ffb8cde11547fd524185960b1c556523f83923f3a91ecfe3073944fe89f8670a47712642548592a46f48dc91cc2cb05822ae291bcb1d05ae2b1220cc491083148d60528f2e9967095c8da4c97992e3684720820d19650206040869ca467125c2538592a463137c09445b1893e129c2d88e02a317129c2518335231547fe24b849f09e5135626a84f2a307127c19984a3066a460a542c42915092f4600e805a977f10a48ff4b85977e2e141068bd0927f24fc0198890a027404c03a522f80f607fa915c4370f2648aa916c095214d48ae21b8095016d3cbe1a68f2ea4531b042305227832a36e2912c2091b4d488e0ba816f09b23b1a910c5ff23bf0bac8ef8f88a43f034c2e6829a9eef10cc7bb521d8976106427a521b8d12268211ac40d081e08d290cc5870ba5485e1a6803f06e5485624984a10b25484e0288396a423161c2e9849321c9483e2ff8fc585de3f12735ce6b1a6147962738a3ca39b16948f24e6b991602bc5fd4e679cbe08546d34e139c26399c2a78e6a9b3705c48e68174936f02544db4cb58b8a16fc59d4cad9b36) (ReplayFast.packedGroup 6 0xf940fe50bd856642f28bec5e907fe45f2969c5bf22e2423c38383fb25a33f7420d508fa2e21c1c02a908ea59f43a455752cd800e0ccc02d83a8a01b3f8c786805101d603a4200900ca0cb10c420d47e788e60dec1e687e720c94b2e0e488eaa28f10bc8a352c984a609044b550e789ce439a963c4431fed473e21791cea58b0b5c57452c38b9a034c23a829b0dd63c4c20990dea5830b8c84141c7838e01d295fc2cb25294aee15292baa57b07840e48abaa1e30f8c87852bb83820c3295cc24f061d4ade1e28482a56b0eec59e43bf877e23f41e28b42a567125c2538596877f0f041df8904a56311947a752af8a6e1832956c2531319492e0ec924a9e93094c7a452ab88c60faa586c2c116194aa60f48e3e9d5f171428b8eaea54f07840ea8a6895530a9455452a58d664a8e36192a1849e16da80bc1d503b603c2299c2530b4214ca6f7c4f106d926a623989a88ccf0eec0288fe31e1a115422886668a3f10bc6f7434f88e60dec1e6834f1daa147c28e9016a1ab014486a43ef9f6e3c8c1f7525587160e141d34a4fa4aa293a94fc4ed067a4a7633e86c6949f0eec527528780a24a1a94dc887253310bc20d91e1a3c21aca94bc22905ba2362947c4830d624a367c1924ca50f293c92ac4010735158628b81d90ac14936232869c9f7b03347de524186f60f247f9523985ae2aba91bc03100e9455e31b8f0d0d261abc8ab8396a02f12ac1bb9016a46b16b417785f6a3cb039452784491fc61abc839515b8c6e3c3434986af22b5434e1bd83cd21a53ef60278fbc95e7118c57951c5a1ae3d6c1a151a189ce46823c8c79107d9027e04f800ca34714ac563467981a619e28aec25304a224f28a5c19119e944f666f812f19d944c621e8f210019439e016836292e7091412b8972a17b075c18650b98cea3f747d05075877e120a322c66b0c8941868738674a09716848254bb5885e19b433a8fab1fba2ed2586c2c716191dc621487709fdb0b041678b2a9f37168483091a69edb099469b41dd8b5a07727b5c109020e0a52777c5ad05ea437c11c8eef053d130e26184c11fbd2cbe2948b2e8d2f1a5c31d80e493b70ed41a3805513b53d7692284b91e5d39561298e549eaf2d141718abe8a5f16b417a852f21bd3cce1698de29e5f126c290434384a20d0a77cd0831eda40ba769d1371a5d3b1e252852093b70b5c29489da8fbb139c3ee459b868e166a75ec0951da6039243dc2b510f53abe15685da9d53119c9264def84a634ba6f1c4651f3535862bd860c9a5f11948e242338852119c92382331f9130362918716976b452c84c4bab89c616d25b7c1c900e92c361658aa295af19dc1864ab787b2121a272c0cd09c92aa60ea830c944701440308c48922f3ee418848b38106447243dc5170bad189e013805a81cf3fb407343dd9df222140e58894839f10bc16785a1012a378c5da86af039e288a1afc42f08350d4e041902e868713ac2da402b86a600ac18188b30c0e35cc2ca808f181e323c1a185930b1234a4106811719bd0d4e01583031166181c89e82b100560c0c4598607049e4a549468d471a6e35cc81282cb04d610644b383dd06a6037c7db4353886e0254812802b060622cc3038d7317560ac4127928d06be0d4c6b0862710f6106c7b186af0d661aec22a8f0d1ffe19dc07284e100ca0c4243dc3e116722d9c06983b708c20dec5b7462787c2248447d891101a60ecc230837b122d0d7e21b8095204a0ac4127928d07620f34313835f08ca106c8438eaf0d5e0ffc0188f0d1fc642fc5af435f96de0d7c5b3462787c2248447d8f6301a616f488c43dd812a34dc94683dd15520d047db843b22ba020c0468f332266189c43d4aa9886e02546b9928d1d8e2aa46b4841b1ec61abc35886b30d7611547868f831ffe19dc07285d709c20c44032855512450f7604a928d07620f747db83c901063d1c89983ff0c4a189c7868fe3124642f45b843dd876210dc04a8d7317564a341f083dd1d8e0dec6b48aa908ca106c7b18eaf0d5e1ac435d84550b7a3c347c1867708c203942eb831101a601942aa88f895532de45b3862d124122ce0158303116628c6220917311af235c24348b3a0ba0c0c517858b1166093c94a82cb12ce02547b58ae0945f3c448b288d787b21812459c24f059e44d23f3c41108c11f961a083708d5710cc273834707be1aaa3eec5b50466175a3ecc1dd1f6d1d062338fc88e33095c7ab471787963bfc83246cd83c201448d146a99f66106a31ec3cb090d0cee1a1919083bb48d472641cf889211fa015c1dd049e0c0c1589295204a0aec163802b0c7a073c35483550c1a0cec6b984e708323b1c6b446a988660b2c15d92391ec6106c22885bd0d5e17e47f185230a6e467455b445d8b2a0d4e22e90e506860d4a31ec59d0b5a2bbc299c42f1eba106a0e7c02b03ba0ac418181cf0a8a183415c8d46839f00ac12781dd0562409494a82cb060648dc2178f630836170c2e086b10d661aec7c186c30cee1f643ee81ce86a713041c7433b8c1a2cdc2f985bd1ec500ae12781dd252a0aec16582c7060600ac2a2860d205234dc6b990b904ca098c2ca85a90b260d0c25d8ebd1ad2139c553402b849e07741589295005610cc19d83530b3a16dc3738fdd0836490228dc451088a46ea20dc46508fd0d4e21982c705960aec18190b921be)))) (q (q (q (ReplayFast.packedGroup 6 0x4064480472b8b8e0b5439547299cca400c39488a8a007239c59a88f49ccb23d473288a9166a239a732c8e71122025c11f88f503e23994801891c9ccb23d447388910c1e240411f8b2d0f722462395c1f120da4122394c8f50c1e240439587291f82027480c89191fde239c36b891c9c4f4a343804e0f8b8a472a189ce0f1c4e0c541898e169c4f383c732831f1c4d383e19083170646383a307d2e9123a2364166860f123242562179094a0c34184186531588ca3b4e218847f0d7619dc769530f848a0b1418552e9805622a430780cf0a7a239c98a88f520b222443078a7d12313f9e15382bf06153c26273890a8c1f183c454930f2529244e1639294815702ac255460f9fce239c2d2824525d2246c82e890b203a183c974891b019e3f9c47385a5048a11c480e86dd1f563c2448e931911ea407c17b85cd081e105420f88c10bf226a42308487009a148c489837907620e62784c5a51e114ba67f388e7048a41ac4858433250a247416491349fcf033c29e8a15123a23d42d091a70e061b0c7f392dd11213f9e067853d060628c21d0c441015211c42d682f90a7a4ba422d848708420e847f3531991ce169412293152632407482e890aa6331ba433b88e7262f08f4761530788ca10c48309306a62b239c48c9313847a1ee62d287b8a623072c15f830c81031714040530f85962362986c441090d4c2e1588306a11b10bc84691a6a6130bcc8384f099e1223627c8c0a91d693b962e392711f2213a427388e712163b9445b40b5812e092405a4f3d9d0e36d40c88df68d7f0cbc35f4a479a8a32341088d34927f24fc5238035005e242a49fc93f1325393e1ac833c9b3b3cf46824caf841a3372105c20b1c9e4c241048cae841732746d9820b1b394c2665e8e4f842a0834727530784863b0a895c2432255409e21a9026a60b020c8d24f69810e3da40875303859e0ff40e48f94a25f023c7424e499a9e44bc6944cb986260992658ccb1042608347244cb1997208146585301991e08346944cbf997e4c0464f820b1b3d4c0610a8209196132fe6da8cbf041a394297fc00300bd4bf64148811166a1e1a2dcc42f0b7136de6db8072a5f70bdc7898ed8a5f31be47ee90d6a5ef02747f741fb8b1207ea97acd170be2346a076c0cd01320b4c07652f3895a13441ae855309d9190e257864301fd4bc69488aae88030fec2008362a5df2cb452d86152416296230ac61525cb15142f091650c0a11b44a192ef25ca26c2977d1650a8a178430288bb20ba2944857901914954b9630a8f110796038c2a285e10a7e01849725225a44a3674727820f1c8d48969128db3040a397a912c20324494bb623b80cf21e14bae9718fad234d4b7621b82570b6d48de2ff9164a1ff09747964f65a0e242141898f6486a30e9c1d5835100b5368e6c58da3027635da460c0cf01ed137e26f88c08db30c84135450f8a1e0612240cedb009a078403943958da21b647f18fdd0902120c22283f70729330e6618e71042636ea784c2cd21fd113e1e09236889b16b42fc4405889a17943818707080a3d7c22780ec889b11542268f0901d93d5629582cd03923d5234bc3bb250e1abc96e8696a5d3027407c46438c8619f419e52e786b60cf2907cd371a120c8c6954ec3857a3b0a8b0c1e11f3e44228afc2bb05863b045264ed3849a0c2a3dcc42f22bd022e217910b0116250c12987b91da62932045d10b0116292c8b08b3514994586885808b1496169406982b71f4629548b08083228309048a051619d0a442e0158076824f031c193802102ae049a045c25d1e5a2954056808b14b6442c52b842908c61b8c7a891371499442e23691730c022962045c943014209742d682ef0116483c2f98a570bfa11942178a5922163cb452a859525ce29342e2869d1ef21be40419160a5cf0adc6a2510b854209748ed8f2d01060e7c52a408b85de442c2ff8a5708ca17f452c85cd149a250c12e8f530142150434e808b0df245860628fdd088611ec528510b85de250c050825d0b5a08dc7a985f709ba1504001808b024e03040ab832c8f7311e42e2916114ad1ae6699858c88db16fc23684410b42442c52a8f11076241741e58a5114a6139c29290c1068e1c0c35c844b0f71442e22086310852020c8d28a4b25ce26c48d5809d149a031411d910aa5cf168480887030d8616cc82e84e714a118560568a550c2a18c2972cbc314a6149462240e9819a0b040744307847a0c1a943cfe31e1a4a1a8adc63722b61a4c1fb839a8d2f120424184450d2d4b8e2328480a16f0eec806d00d0d5e42da970c00500b54b7e2328eaea55710949555207885e481a8d7c443235d1ee621987b8a0f70ef483d4f7388663dca36dc4270db53e7621b8f9ca28310a48a0518788ca461c20d43fd85c60ff28e1c049186144060288ada87fb3c348e183fca16f01441dd91010906112422283f701d242dc909469787f61a5a8e1c04f23854b7622484808d2f014434b8398949f01441dd910109020aec35785f91e1a3f8c2918a4e8fcf14dc3f352db884a08447a84ad795ae1aea7d0c3c11f41455e041839ea2030eec240900d0d5d1bfe1dd8051085a1b2c1a386af22ae3f8c37f4f599eb20c2c22a91010cdd4b662df82b11f2f08f47cb43fd9f563c3417183fd21d1291e45b8031148d4b5e2df85daa5a70b8c96952d587ce) (ReplayFast.packedGroup 6 0x2cc838827b05f5188631086748ccb02cc57e82a70b8a09b407180cd058232cc4ba8bd7162609ec58a82fd23a6199433686ef0616081c3a08c89011e2c3a5ebc0b320722bf2552c3fb0835189682f8e0e880b08ec19440b391d6204c4ef840512ea02cc15d8625162a2a9431d870921052a9604a92ce902b03346f1462581660aec40989df080a25d41758af1019a18946f18b128c4b10144ba881313be02cc15d82eb15e245e431a8fff012a17fc76b8b07238e409a059c81313be02cc58a8625162648842ff8af12472353a312c0b3162a204c4ef840512ea10c420d86af1e1a2abc8f88af1056e4b0a059c81313be10144ba8095154a2c4c21b907915e241747428b07010600c405988150c492a9640989df080a25d4218841b0d5e20561fe8aae902720544098aa51ef922de45b86b0961b3e1423f4aa591d62abc1748af114d205e40e1817f19de0c746824405880a49ac5898405011e10f47b289df21c62c1c8978af111d610b41e084830d5e3c345524405961e2c344ef88eb08522f5c589930d20ba09ec1e58b07162a2c2c1a38051080a020c817869b1f564b04557440584f6473458a846f1d0a2bc48f582db0e0610143618093200a08ec7224bd7961e109420d86b11f06119c34e839f226e2bc2597cdd5063a37da586d071155e46ac578809d1fde2c542e38813102a3f0458988eb14d205fc15681c302f2464c0419085062e0c546ee4aa59f7a2aba542c3a30a7d08c60848105046112be25792e694b3035c2e682f70535069623381a494af16fc1598f712131294615f92ba9487094c54249c5a37205b2347c00500bd1a162d288b28cc30264729444b87ca07fa1a1c0831ef109ee8b985ff261a0d8413d427d80a62cba13dd05d0cc21a1498683b122e617fc2fd8441079609f482c80cf20e214f415d89c516862c7c57e927f0866171415585a503e2443c224827a84fb29444828b49168627d41a3843308962bf4050827d0d1e1a4477086c30686290c12f8f2d018a0d4c5a7427d920a0d1c219844b15fa0144909839b08a61144222852324ee2c7c155869d158e1bbc16b81a304f9112e23585a50132477436e8fe30d4e112c9094a538a96175a528d24b00ed271603b81d911fa4a048e0887a91a3076403b46618d0a19840f081cb138a416406790710a7a0aec467865511a12716342866103c2072c015889c923b00ac44f46618d0a45cc2fd866120b2033c838853d0576247432a92bd11f1247696592f08cab1714158824f03e2169432a46618d0a45cc2fd890b0392247232ac27b089246ec88786ef07f6422a13dc5a504f619548158660929300ac4e0491d8056274248dc1d50e6524660158768921700ac4564685a4d61a12480cb0d11ce275415f89c491cf0af416289c691b311d45eb48c7819e1dec3bc8ee68d0b165468c461589223cba236cebf2121027e55989c905a62a9204dc09b013d0e862d091b086c315fc0f4416d94ae0e844a1905d14a210d430a8a5902da122c45d83b1079600c452984e7068e40fc3428f0d1fc642fc4d892ef00ee07a40f08d1a82db185452c905d14a20e844a184e708da17fc03b8257118e295421c88bb03d200c40f0836117e23424689816d01e1231e1d0894304ae4174528861514b2139c2da86df116f3b84087446d8c2a29641d0846d128518561d08943156e482c942840f087201dc52d8a550056095c2d089b12362457c8fa446d8c2a296a1d0c8a90742292c52c84411f1211b403b82450c0a00ac82e89b114a222ec7bb905903c219c452682a7057a0c221d0ca5908823e24236807720ba0e8452888bb116e00cc078446d88da17fc52d43a188823e2424383b120ba0f2c5288a530866139c1a383630d0a3eac8608a5b0bfe0e844638076916f22dc52d83a1118f00ac4d848b78142110412f80c5010622a452c92e50c622952454c441156d2246448915121263752448cd8d1b6206346bf47299cce32da35bc07b1d560b9c0ff454185de16b47a985410be514c62988ff28c1f0ef494344dd850a07fa170c52b00a625242f141278e52183c48082b7024e165474582b5118d049e30789010e5213748d588a9024e239c35b89190bfe2474170905d1216090494146b7912210bc09388e70b4a1adc6f84891824e090447346b78ca63eac30789010e5213748d588a9024e239c35b901112391ade394860f12020adc09388e709ba46ac45480990b4a0bac88381ef252d137626e812711ce22441248f7a89bb1ca430791371201049e394860f12023a14394860f1202137450a88a9043622dc09388910106399226ec1271122094c92c415984ba406a093c5950c1e240439480a104ba0b9c46c82b7064e1adc48e91ef24ee16b448d823709ba049c221890b09ce359c0ac84f68d6f1adc307890104ba1ca417382b7064e16548d588a90bc20b8c3018e6303c6094445b46b78c1e240412e872905ce0adc19381bd235622a435b8601261a247448d83b105c63c7482e8f089ccb096421b87290c1e2404697903d1232185c35b86010dd22474826891a927f4b4437c48f584924072394c729115223d48b189191cca224404a893f20f2247249fc89104a6183c48085ff0b2a39c410d8ed7127e470a732c9190c1e2404732891d0bfe45ca732c9190c1e240415591730c02417448d890b08663b92394c7290c1e)) (q (ReplayFast.packedGroup 6 0x3dc54380370a5205b207bc42107961c5c24584870be2103c75a4037a0ba0d4403b8421118607842a2847907220ef407b8a6f02da07a402982bf006d03de06b901f05ee029c02f80f688430d4403b905d129611e42108a8e899f10a449a44cb809a0aec46044b3859a05b2257cf710bcd108612b89c4878f00ac4924351a0ba252c46187bf0f820d444dc8b2d203244445478a6123ce29ba1a8c437012a482c54683510bfe2a3c83c85bf14de3a14041863115123c441e58a8704a60e8e2928dd886a3038c24583cb14462a1a197c051076e0d1c04a909f204d07ce4e084e71371079e79384de8193032414f41b585be0b54526417b9a3a3dd469541259b9205146df411f849a3da2080c3e707c2116c13940ef805e033475e40af857a3f1a02bc0312026409a01cd0012255004e25c85630a410046077800f86a20182000c513001e00e475980130572000466980dd17122e1c00882871e6d004600780390a263acc0088ec301be31f41038cca8027003c01c85131d6633840c68013199100e60008eeb229a3552008c00119c206340c9800f0a2600447598d3b1a16057408a40118022045c08884cb1db900460578cc919a600441c48cd48023004401c4017884208bc91840118aa60c7c256835d002e30cc02b8011198a03fc66d812503d103fe26784ed0d8a19040d880fe802305540084057825a04fc0088cc4802f00b4026804b002e019c0808cdb036a0e4c27f811f00ad04065f58c3306ba04046628155063e079c092c56d19bd0406268813f09da1af478740af820202ba08fc66b0c35040608d8eeb1a1d0006670818d001e33c40008101015e046c5c68d128237057408840af9992335c18f8169015e079a080c001001e04047618cd7023631f41038ccb1e62337208dc0df19e104060008b8d229a359a057c57b19bd00e663f8bea803310f47ef4001801e338400c800119e20d5c66a818d199205ec66f401980020d6c670818d229a34646c48bfe800333840c6800f000200640888cc880330004088800f19e200040f280138646337a008c62703ca4064092400199e2338400780010022004c0f9803902be006201cc18d02010006670818d001e040400084d1023e003c670818d19e2000419784d10236005c09684b3198a0554761833d0d06186401c80af03e50cbe26784d10966040408d832f1866331466d802700be0e441d18cd50aa6393c33f8699078e11e466f83230ada1832197c4d1023d0006670818d001e0404000811f001e04b467884b3067a1a0436484ed0a8a337c19181e883e7037c63e417b86460d8208fc151229a33aa08dc11b17da05445f5411b82ae057c6624001825a000432184b319c2063400780190202057c0b38ec3067a19ec320824102350406664914d1a3100060968cf10966338427e818d0202003c0bd81af036206b40008019253e15142a9803702be334466a8cdf062a0d8201bcc391a2e343468892f5150900665f5914d17fd000600086c70cfa12ba000c01909660cbc97984af0d7e19ec341859f0c82000430c811f007200dc04b81f3049201cc11486570c3933c6670818d0326003c2898eb31a1633c4096815d02be05840a88d2b17ea34fc672801106b6006426884af0cf61a0c3208619023e092401c464386b600443214cf18a26003c0888eb299c3003c6638befa29a340a5c6c4bf022d003e2898e53032e0644677800f17de2e3463fc31f02ce079205ec01f017a010a5c6c10b1d86144c5c6821318fd2e3628980df1ca5003e0c885131ca6003c7688e44801f065c0c88cef0a26394c18f800f02d23672007c1911a06144c0cb819119de394c18f8b8d001e151468285950c1a12d606f91a8801f144c731810b171a39941ad814b032e06446778e53063e003c25a833d0d021b2427684d119c205540f24b8d8322144c7298e450322065c6778b8d0a26399c729820d1da233c418f8ee501ba3cda772c28705713b4608582131d8539967328cd29d8733340c88cf29d67331c66c8193199d399e5c58191174539966a9819119f131fe8b58c7e9cc733f40c88d629ca7394c0cd914a9ca733fc0c78d409c8b037c63f44018802409a244c5a5048a12226f8c42b1d5136c62148ec31a133c049234cb78c0a3e2258ac2a5239123ae16080cd11d5184e31d87090c6e1a4c02890d081fb184c07e4b139a1a0c8c69c4b0f9ffa1082585c25d0b5a08da52bc2cf14ad0e6e1a383b707352c1e295908895fb07241864af1811e10f47b24aaf848a42e418746a9854e1aa41864a699de2001c02f49dfa06a14ac3578fe31f563acc8ce45df84ae40142ef40b19f7202c24bac1d1208523ae12680871da10e6636191b0816702cc57e83990c1a23ac1278d3691d702cc1cc88eb15fa2c4c58386bb0cee08ec7fc8a688d2b119c2138f788ccb4ae48e8866c8733277c23b88eb0cca2bc406980b315fa29a495382b3155e2c5413d85cd203e0bdc4ba840f082a107c46090df090e118402685230746095c1d8837916160c4434a8398955f23ac0598afd161e0b345574b0f8b7e29a415992a7061a19b47d585e70a461c5c585852b155d277e0598afd0056277a583c46508363adc3658431161e2c1c871897497af45cc13d86048ccb02cc57e82a70cca18e4589466581662bf413682a70cca277c5eb8975049a099415c8d2a97af) (ReplayFast.packedGroup 6 0x1dec02880ef0e9e1a2c421827b0d9e212a345c05101de1d3c1f183330776403434582db05a61acc42587ff0d0e23647d28443106d03be21b825901dd20f613686e1819e21a234cc43b2331010602087248d170cc486b8c0f107916ee1dc842f251d0db68a6919085c303344ed404182320b8442385bb08ea010413d874f06620ccc34584e309ce20dc21f83d506d91a2e34b883d08ce171421b83bd0556176434c86f90dea10fc34586c314da20da34cc4370bb20e54377859d07fe16947868fe31c0642fc3ff80a90ef51a5e21c9198872b17647c1905480830b8442385bb0232010429487e28083211c4218119077a0e5441e90d70d5e1acc35a8fe30d0e1b5422288370d2e1d3c020917f09c623442af46978232211c1de8843072a20f486b86b30d861a5c3bd8eb91f161ffa1cac843077a0cc4607874f1d620e5435786b31fc61a1c2229199087620da2ddc119108e0ef442585c70a4a42a43838fdd0b764b8c42145bb908e046442585250b8e42a438186870e0a1a4c36a84450b7620da222c3bd0866139c1a3869885c309b408c86e110960b84767847107c6001c463918a85c3212c2d08843109609b425184a705c23aec3a785d3144a4bb43bd42e18776171c41b88f5088a0b843f148f593be1f8a461c3310666230a370c6e1090a210a461c43f07b637ba242c5fb0232001c8b9874f090a20dc02283b700620f6461446e182320eec23286e11d76462441b46e188ca04641dd874f20e61acc3618eb90ffe1d3c3f186e11f161dea0e3c02f0fc6014c0e34813a032204a448c0cd136d21a623b886787c6462a06dc33507c6036c2304809819a08743de880890c3084c68e4839815229a2410c04d160d202643c887110d220623f5c2bf0fe51efe7c587ac8eff0cc419a838e8ea73e2c8ca411990c2219c08c88390ea61dfc3df88211f16202432ac2bd0ca91efe430886711221faa3a9c7bf0ea6046441c825710c2219c3f591b5104222462e6886388e2034c878486190c621842df811910721efc3a9842b05623aa2431c3310fd648cc8c847eb8fd6219c08c88390f7e1d4c43187f78862106c3588f830b7e11948dd47eb8fee1efc3a981191072095c431843108361aec33b88650fd62082432c5cd06851fae7f387ea8fef046441c802b0efd1efe08c88390f7e219c3f6877f059e4a523f6c09d14d11f067c187408f7f1efc13d88628f7f046441c802b0efe41c415d87bf212a219a3dfc119107200ac3bf82f71f16208498988088f3b16fc37946d7887a0fc21a1c47701ae43c208cc79d0dae0d0c431842f02320cc460791991d0a1d4c20780831a5e402c3bf479d86621b5c60782530ea51b5e08c80d3056e3e9c4308343073e218a1a1c1190662129c24b82b724423a1443380830b2616848c88861223a3be4318823b05762194094c60106510466410811910c2129c24b8593066246448b188628233002c25381ff1042127c00383e925660d0c404824103e2391c10d879d0252371408c87ea868710a400584a703fe208423385c505561b5c1a183e92566125c08b87b9a2ce4614103820d1b4d1b5e41082ab0b8a10a412e8ea90ea51b2602f8ef08d8f394c75946c585be2dd2341c4770152380a288c923142201445b8441795ca0afc59c4289882e104c288817f05121182320c46525f21a72176c2ed0c811a06233869c8cd7478486b465988524772176c2bb0d060bb4178905d15a61a04568909b0e023e0c23c8659159a119c757816c8cb30aec34182ed05e24174569868115a2426c38286d511aa11e478883b107962b2c292855d02d90bb617886590ff21fdc1768fc112cd0bb617682f10cb22ac43408ae7215e237a32cc6590d020bb415d866b0166420c2d08d33084d19ae34190490d061964233866a884f109c35ec4e70b651a6683d903e8cb31964341868105da0bc456f8aab0fde1fb457086991f82258234cc5a720921c0c36188f48cb31a0417682f10cb22ac446f8ae715e242bc4b346598d020bb415d90830d321c0c05988dd1ffe2bc432c89648d33420c21985a109ce49ba341c68105d20bb417882bb15462af455d85a721021c0c361905d156a090480e4681a416190617482f10576190455e90951571190632082ed05e20aec713909b156219f612087b88c83190457882ed05e20aec5568ae5177e2b72320c2ed05e219f4340867f0c822ac2340c9570dae259a33fc2bb212919f617682f1155a2b948f3896289bf194c26f467b88360fe4840466b9d2e1c02320c23f0f71189e21490491a66477230ec7e907661faa2eec2b5112107f62ee8183094207f224ec49d03f9186e87787068c331bac14e461389ce412a07bc1e1059203dc7ca45e784ae025491f4563868e0ed4292912d215113fe01884e70786407437286e71dfa3d0c20044fd8262384226fc09703e23f0a210c5a522810e4612e903686a311043008f8881ef3eac7f18525077a45f201bd05d0f7e1f0401b917304f64c3454783b101ee01dc7e0860113722a341e5926b11862a1c544861300a218c404191a51d0a29840768a6e81ef00dc22080f7156e2a3207bc303006e15145eb4037a0ba00dc546928520ba2a3c01b8a8d12960d4403b8257086e2adc207913500560aec75a89b8806f41744a58037137202541a880771186078423c82571f9e05b201bd05d08f2))) (q (q (ReplayFast.packedGroup 6 0x7fe06984750b9a43c20edc331094e125c2fe8b11231904ae2d0842f0b8e47b206dcc35186e06c46224041808208ac90580db02561d640ed80cd0c72414c319865f0f96383c3f9412b83b610bc11580db019a07fc09584650dc61d847998818825709b400584a70402010425185fd02560aec0c28e48825709b406680e30232128c24f80071e0a0614031812b1a0a312467681af0e3507fe0ed822b01b6010408c837304da128c253800b088a0bbc0c281ff1c911116232835f0dc61abc3b08f0d11221cda1b9c37307c71abc1af43738bfa3c348e9876123e21fe2115c0db03b60334115837310ea1d746f182d70fe90dce08c85bb0456076c06d8759012a038c0208119000e41e443c83e309c604e43978051077a224402e86370c3e0dcc5e3881086e70cc42538333092e0bbc222802d06e610ec3f9859105ae31ca222d0cd0fe50f8e11581db01b61d641f191f10fe50f8e11580db0eb218d436182530b6908ae34b84a7092e164402080db03b60464251849f1ae617fc29c8d710456300c43e422b8b421494512875c81b711141988c0f03b6038c020826d0232128c24f800700ba08ac29c84df01b60f8c0288c1118890f8e1f1873681b709741988c0f0946129c005849708e246942c885d301b607fc6938d350406351226fc22b0662303c95984df08e211042d88093188e41e437d44df84560cc460784df05a6202226fc4df0e3d08ae1988c0f04da09ec27280e304da4acc97e822b0c761a4e0288c468c77190409344e5894e002c12e82ef03fe3d4a222c1db0082002c22284e50c761cdc2fe85408c772cd438f454184ba150231cc2d70fe5139600381db01c6017408c84df80a20cc460792b3188d111602083510662303c0ed80cd01c6046400382db00ba0f8c5e0805105b60d441988c0f094e125c3e58591055a31cc63d831718e10f8e3979177024d09561dd870e83b7076c12a80410ed20ab431c920b0f0d0f6e6f68dd7032a36021cbc3e3165a462a12ac04104da0f8c12a8471072e2cb427243978082095434b81190946129c24f84970f16164482e877d23fe139c75185ff0a721e3c2928ea084ab04640ed87870b761e2a0edc041000e20f417881c780be2302074c597041501061ed8397008204640e381db088a038c02880e90c761c248d3905d04aa4b1c43c4445872e41740e383db10721e1a0edc3db0d260e5a0e3c1db008204640e384450e3e09145cb4445888a2cd40594445819a0b0415386cc838f0f6c1cb81c720ba20420e3c1db0082169412282bd038e1e2c06787ed0eba10dc04b84df1439071e020839707b61a4c15e82450b4a1a0c33886c320ba11148d88423038d1a4e82e872e8d070784187466183c24c2a115c3bb07721cca0edc04111620e5c0ed80ef00821fac1cb81db01de1984115843b10d601043ac8257054e119c1858ecd1f9109561cb822b087621ac0208759086e23ac3c3422b80821d6439782570232001c12a887908ea16b43418e030f0e01741608051187608ac61e42558b423d543f941db8cc20e5c02083e30666110c8358ebb11b21e84397887904aa076c57f4661872e01041ed869320d63aec4088a370f421cbc0ed87ed0cc21e1a349c0ef10221d6421b84459a124c5a1edc8b1008103be1988333000e10fc46183db01dd0e5e0208397088a183434946c9a1ae1f0435846938b8a0a9c8ff92331d463d8c09c444588e209b41f186c9088a1396067918a888b1b241cb8041023211143c5887d234e1c1c7af84e50e651116364804102321b3c3be878f234e149438187050d0e1a4c36a84450e1d1b3e02084a3072e127c364853923fe04643678119000e01742738d651882149437dc0510e6d1b3e42f91a70e0a1c1c3498f5f0df61d44986872707624352364c0410d9209ec3a884370d2e214465987410efa1bd47c586c3248e201a364c3970082001c36492ed00be3bc4460840f0bda3e22364c27b000e01148ff8119094e125c02e86970b221b24659870f0f1600c42738c2c8d93129c24b859123fe1c2c39d875d00a245bc63b43978082046400383970d9e1c64364805d04f617ec25384970d2e16443a7870b0e76014463d474f894e125c34b8591000e09ec02285fb19661c3c0188c308d9317ec00386c88e33129c13684a30ba64bb434b83d9261a246438c802b0e751c6615287190f1e1e0c16181a48d9f0e5c02086cf0efa0f649868cb30ea11b3e00386cf0bf61b267c4840f0d911b3e936885e872f01041cb88b110a513d605480f8872f0e5c08c83b3085a010427a84830d7619dc528871b25d62aa43fc82c10ea61db227ac119076610b438a87a909ea0afc6cb81c9155e1efc3b4468b8afe15d43bf46219bee38940c68e8689eb4bac3e94453857e2c521cbc119068e010439783b70c4213d4345866d0cba3f8c1cb845308a21fcc15f8b150f951a2e39780070fe6017c15f868b048a204405091bf1de21e1a310c3b70eb2095c01886210fe51a2e86187ca8c430afc0e4805316de188418744f580a61fca242c3e3066610f446c41c7a33221aa077c04306dd01062428843085e046439283bb00821e64232847d0d76188c07781c70e9d03be3f680ee890b1a2c13d868b00821e64392874f005e0964003804301de127c24b84851f16211c27a826909d23082345c83d01df1c9402087990232) (ReplayFast.packedGroup 6 0x1c6c1e287e325c61aec311834309021fa21a1c7f50fe61c6c1e292e30d6a1b5424287df0c4a002c19a833309ce157c2918343074d12063f983c50902002a242c7f30e3618943fa83c500160cc419a833325c61aec35a86230daa18ec3f7848507520e9c026852300ea157c01684e309ce0dc43f4463b8fea1fcc38d83c50d921f8a242c7e30fe60ec497587f925c61aec33b862505460c34188919704ae12143a1434387621fcc3f1863b0b9a15ac3eb8fb106861db231dc7f308ca1f8c97186b11f063ebc3fc4639876210dc00583c914da1fa2312c625108e1f8c0e687248c4b18943fa81c90e6518960e581e10e35027e480809e8117022c0b643b388ce0eca05ac43701690cae174832a8bc702845854531858e239a0a6c4b70299012e0c6804a80271404009437f86fe14c21cdc335073516e68c1800a89fb307400544e5a0ae002a26fc1c9038601da118c43314d9048e1188122890710a43c843b98b9a3bba1d9c42914410e8e21b907c87374b340054399885a41d219fc431207905f6127915c829b005419f41418bc640b41cd413d819a3ef409bc2d70c49012e0d0804b02f9049609283991b4604dc09e8d90824b05340928141029237020a6cd771aea05346bc4399825e04d427e411988ee118420a80f481df08344304063a03e107c7f4405fa19e07e4690405d856e441a020c2e3211d002e031804100be038c08c8007001603bc0ff805d07321d6443c872f012a16842df90a70fe50e6625384970b260e5c349870a872f0d7c3598fff1d0a03e604191ce81df129c24b8041225e1644005805f01c6046400381ff00ba3a1404186930e5e1c5439b8127056a16fc8c9400b80820adc25184a7093e125c43186970b9a1644005930d06a214e46a28d710716045c3e18d6d03363372005c69700820adc069800b04e5018e020805f01c604642538497000e03e4031884310c61a5c2e6859100ba1c940288c7b0c0a0f649868c7501de0edc41b425583aa295a07cc06300be11e402080e30232001c02e872500a231240ff860680c700ac02f40418082046402f806301f2095441983970c0220a496987de872f095425180411066018c08c849f1056180c29c85250d2e129c24b85911ae10956020811900c603e42ff85fd04aa1d2c41483990082046402f806301f217fc2fe82550e9620a404a8465233210ec40f86ff0e410956414882b077210bc232847d0d661b0c27291dd0ff903e6020805f00562072031c05f01c6010408c800700ba1c840288c4880bf0954020805f0e9610dc07c882900c6033c97685bd072e207412b83a30a7a1a5c3fe88250b4a446c23391b10106443436f43a380be1b84031439780c6010407c805f1052033c23b839680bf095407c806300be1d641d190192016204420785a50492466443588b31d0a0e8e02f80f900c609543ac843710860e8c40883430b9a491c35c887887472854031405f80c6285412a811900be103c1d98f8910c646642de85cd0c0a3a14041848309be0e8c3b086310ea9137e40c863110190e8e21b85a5049244741d1887089074734059886d0eba092488e43b380be103c55b405f80c6001c02f919a83b71a44381856281f3018c07c87ed0082046426f86390e96207c24190190ffa169412487df076611942dc89df09ce20cc0ed882a8907046426f80410c72207c1d983470e9610bc235882507be435c35784830b4a025c353463985d2001c02f89688c6f103c8cc44df8d32137c08c82b70c6e1d54842870b01060eec5e74637a032046431c880d0b4a09242328637210d18e626f82b70c3b10bc7a880832109137e020874b0d32209480c90ed0ff9120e80c87fc81f3018c02080f9103a09543a5842f0082119423f86b30d86491c96e87fd0b423e2c41943999f02209212ac7ed00c503e608c886504aa03e442585a108ca466421d88f5106d03e612a92ed0b7a466421d840f0662303c432842f0232001c1cc83bb00be120c50c80f90d5e0aec7d590990ec2217c84b8818873309548cc843b081e11e443286070662303c1cc876104ae28547b64399a5da16f421781190b4211941cc861d20d21bf21ccc9df0e4d095626f82550b420d0c2de842f023211941cc87ef059a1bf431bc3bb024d0e661a185bd0731095626f84a7092e164423c88650c0e09543f1439988ca1684217847f212a3d8c35983050731137e432884b068616f47b182b30fa5095608c84a3093e14ac2a18ea6825314ac16685e880c7002c00380630ede18dc09481190f0e10bc1988c0f04aa19ac3c1406382521e1c08c863b0ef61b3408c80410eee04a43c384df0c6e18ec31c80070ad640a493b82f51fee018c3b6856d08861df41d98e8d18ea069c71846cd8f1e168412a824f091d18ee020877709be18dc12e82e7056e056434583288c730cc460792b28c6f04a408c80410eee1e1c39d8465085e095423e86b30d8610bc0ff8a810f1d137e08c81290f0e1e2c1dc842f00821ddc0ff878f08ca267c86041298d2e04a43bd80410eee04643c1842910c616f42e6878f049e137c6ec412980821ddc34b82b70f063a14910842901061e3c77c85a10c620aec88d878b047604a2319d29325ad16ee23382b11f1d16c60008d1481ef090c07b44df8a561db2222c2c51fa90dce368855c84570ad48c94201812a01441dd915b23c9)) (q (ReplayFast.packedGroup 6 0x18342fb480798be3fac6ea47ff85ee3b623fec2f701ae0a7a3fcc1c90621088e7208dc7044639723fac225033e09da3f9c1cb252118a6121862922551fbe2d082cd24f51fb60e4843704ae0b142d28f028fd7101c4d447e9812a39d23f1c3c303b61a1c21b8031142d09f61a3827c8fbf0ffc864407b85de01ea3ebc7df0fae2dac2938ad48fbf2db45bb47d78a56149456f47c394263d3a3dfc7bf1a711f0629281408f7f351c18e8d0a84fb073413e47a9857e2bf23d0c2a726291e7e2f88d428f071e0c884479b90e221bc006479985621ae22cdc0550b351e461ff81a707391e3e7ad92468f1702ec3a84787842229fa1d7c3af0015107e80f841f21751e0e0f08ad68efb07847cf477b849a0c4233dc52b028108be1fe86af0cf6106c38383fb1ebe43a2116c5471c21079e117822d03cd1dde1718055160d053688882b705d23daa07ec0fd02991c46081810522a60dc409987110f360f043cf41259e5204923b6c4990952164c105c1030212082a3b0c1891be91d566818cdd031234621edc3db0ec2063c3aa47618ec236b2322c6451cb505de0bb8d7a8c8b19147384177828e081c0bb41ab9be606ac62c476187b6062c6c747559bda062470d47538ea61d540c7819519dd1d56664818b198d1d4e6678cf50312342a3a8d1f90ea249247124751a28a062c6ca43a786660cd41d3800a8e9f3c4c1d3470b8e1636846f281891c191c2e3858dd3032a35f2385c18f0316362a0bbc13102ee1ade35b8c92827703c468d8ced0e1604ec78b8d688e1744f468d41478e16051c6c541d3821a074c6c5473b80021d0c39d8d148e87000467f473b831233620a9c1530221194632881168e6f45347ef470b9bce35f40c68da48d6f04c40c68c9a8bab32c42ea8c9e842b143c230417782ee062410a46518926061210ac147042632840a4c1911949051e86c8dd28263328c6508197192104be6b18d5306ae356a02ec2eb1a9a0bac0978cd123b20172097c2eb025e0adc69c412f85d63534175812f0542042c3858209042a096c6908651191104be17587370e7633440988d0d01e204bc0a281430e8504c6175873b19a21cdc35b83251a5a03c40a48131028e1d0e6a48ce7135a2fda39dc2eb1e4a353239bc73b05d61cdc5418d4a8e770bac668873b19ee06240c78b130d6d1cee17587370176352a39bc2eb00021cdc39d8cd103362c4c78991f28e771c9c00047378002065c66887279d5a060a35bc2eb1a9d0a6e069829a8bf30f146db8eb08b933b2c87445858b9216142fc417b8e4e05ec35b8651092a044c38c4729a2ca45cc048417b82f61ca468f820f19963c946934729840a080c6a28f25199d05ee0bd8f251a691c9e5238f250e351c7e24c84a90b311ab614a86ad05351c6e38d8d2b199e084c643471b8e36333410a8c848e37083c1088c7c8e33351469a820f19b91c3e1208e428dff39746d586ff042639dc7918cba8e1734e4696820f19a11bfe72e8dab040a392a37ec6fd144e28a416a8a328dfb1bf416c82d114711bf651a82df147d1bee302848a84c309848b680c08b671acc36186b11dc210b4955835b0b651b86176906e8d9f0f2c24546cd8b9a0a7a364c4670b7e095c2d08f6723611ae65da830c8d6b3eac7ee867a8d33072416291b68d270724348c2cd0d1b3dc4841466b8a92154468a4645840a36ea14bc2972451027e480809f0c8a0b4416e89e08c8b4b144eb40b9922e02e231dc3211a350e6e17b839a80cf019c5fc8c3f00ca3442033c06700d201ac5ef406797e2019c61c46398c720b3416789ca8c732b4c1658a008c4b17e42b685f2883b107491792248bc739e46fb81ad1b9d177e73c8e5104ea37da2eacda9040e367a2d5c0a103ce08e203dc07b2469134611f84d08a833b7c2ea44bd897a12ec7ef407b84ba178c2a08f53065a01ec8ba80c08b2f094c899453b887243e2296c43d21f1112e1f3844a8a030f2c1bd90b089db1a3481144d183e23902258c257048a251220ac5012121031e20a8407018d04d6258813509a213b2270c3e507c212ec2cb44d3880e483200dc4d30036191429643a585623e4a008c3a700220e92242c491092614ea240c3e108c1113e003805a874b11cc20883a508c11076394841d195232f2001c00300b510763948ca9041e3272148c29305210f4e2d58f348737035c53d4343a00a138203ac00b00ea0f341a1439988ca10bc4cf90aa868701d427e87f900160ccc19a83a70a460d0c3f9842f08363eb48554343801601d489287f906660cd41e983a70a4616fc85587011f060d0c3f784670baa144c2724343801601d489287f906660cd41e983a70a4642ac3818fff0d860cc424691a9231e180404187430bbe1f8a03ac4a3092e01d429084e480eb0d0c1cd87f50fe61c6c03a87e907321ad436a86bb0c460f1420e804d05da41c43d4874303b2113a20ec7f500160cd419983af0a4615743d4439b893e125c3fa87f30e3601d43f483990d6a1b5435986870d860f1400583350666001c02d839b075e148c27984e70abe107431c918f0e85107627384a7092e1fbc2c886db00ca31da03ac7f50e3601d40ec87a881eb0bb4838407586861fcc3fa871b078a4b8c35986bb0d86188c240871b0662001c026805b00ea0bb480c80cf005a41c407a87d7083a3fc43a144819db6002a1a1c7f30fea) (ReplayFast.packedGroup 6 0x2232138c5c10d7d01b61ec84e50aca0e9a00dc6930bf6180400d806d1152263a036c3d900da27dc788827116a101b61ec8e551e222d4200dc8a90d2617ec300801b05420f641d68f11057601b41ec83ad138b0aec34849b78d92049a4cfc253065d259e16c89c880371a4c300801b12ce24b445189c909be41ac80a89ec92cf0f6434985fb0c020a84788891b12bf256c171806c9237246c17189351585246e348806c908f16fc2d091bd25411a4e2fd86011462211c349801b0bf618041ec824f1e22165415c8a1504ca209470a48df824e23ec2e28df0908f1a4c83583d90b423c441d6858b0576420c421d2a30e0520ce7b891a68d2722a441985fb005622bc83588330bf600ac5008939003600c43498bf090670a8400d824f07b23c442ca8d1917fe357c0358543024d1b2621483ed88ce0fb21fbc59d22390fae02883f6810b095c7fc86711ffe1b0c3378f831dc210dc2339009236217d480285d707d602142d1859f0b86409c28c86be8d2707244e946738382221200dc01b0afe15d4300867284e3119c15c8871142a09c2348c5a1133e420a339c487080e3c4423880770b2a1bac1e7c0011ad901b64c781a51315006e2bf85fb0c02006c036930d20d63c442c583ad057606f4150830d0cde3e0c1e7825705720bcc2ca8cb91a690f3e15d89a30e8222444c282f312ed05563a088fa80db0eb415d81bd05421a3200dc57f261a006c026857b037a17ec1508061079e0554348802b1272280412b8031062219cc30f806c8d23168415088430d26272c493843304ae158a1d6d14f1d69006e2bf85750ada180400d83ac8beb119c2ec43ad89f60eb402a8077090e101c2388c430dd6000227dd07f090d0e4e2d088d31146267c960412987fa19b4419401b8afe15b42fd82a1261a006c788906b075a121c2078ef10d9200ac094893900622802094c1290062095c82789ca82ab0a843488843257e237a00dc57f261a17d42ba856d0bf615141508f11075a121c2078ef10d9204b45fe8bf917f62f7c1c984fb00362fb40aa8bf304ae142c4af412992ce249c09489308d23227434888ae817310dc12b80950171210e167868c8d9321ac093802b0d9222ba1d6ceff0759201e0008bfa8de327bc4fb852b139117d630081e48a87119c21486f08a1f06cc287407d80fa07e2287ce7f184a0d6c73d44b786660cd44214491801202420a5cf8d21b500860108806817b02f46c68c19029638721b5c2d916a906de0188bf4836706dc73e835d184506be0d981ae836f0d5c1ac8c26836706cc62981ad18b106ce0db81b31b790d9e19e8d99040e326219ec205042632aa0d7cc671b9a06bc6f541ab83563a020e8ced90a1e17d20d5cded032236b20d1d01709be074451541a18922124c76a8542828b11dc58741439ffa3bc207dcffd01f504d648d88468087418c02140218356068c0d08c6e802f008400b40bd817a30240a78dae817b05140a18c26808f333c0cb8d40802b12dc00a833d253a04d200bc0bd008e0d9c1b58016935f13148c049ad9eae27b24cfc7030d860e8a257c5bf095d25a62148890927b222c4c380331279259e774887e80ab259c4d7804f00aa23fa4b3c8a313de014c4e44963914a139c456407f80fe1182317c6c10c5d0e1e8c883871e211f0624a8f3a872b16842df83948d6f22242df87c0829300046b541318d6e04c40c4814892c300046454957887218f22d7c0011a81130e26185ae926b16fc6f84919821a074466449019dd6453400c48f585be408a46ec77711b923ae8f587071ebe239e7de816c837710f40dd83f28f8325ec4c1806512f918b60279100806b18b445a803511f918b6018802f1481100e27f84030c59157e2af85270a4a2b022afd1a316910d8e1928d4680cb139c21983c30b421f040ed83470abe1a1c03283628d7b10cc35e45dba526176a468c31b063a3832467c0a523ed231e44e81cb11591ff612b830b0ffa19c42018fff0b2d230e15e82c5157119a60c48a83199d146e28d88e885cb170c2e082e50b4616d42eb8669095a18423fac7f50db9146e32a88f687ef19b433786711fc63e0c361851b073a0fdc1ff92a08abf139c2af48b18b4a091478143b5876a495a448c24520a2491a43cc3c30db51b462d282450ac73e642db455f8a4a157c3688fe31f56158a408c92f204a25ea3fec30b1e024b72144ceed051118ee18f863a899f08ec91244158b9a1ff21e8c56508290dfe1e8837e84630f0c11842898512060a09fc467099d03fe09f80fe882f204420b4871810e290a435c02b10fd21a61818265049e34aa3f7c7ef113906ee2c4852c80370e4c0dd801a89ab494c94a44bd897a13521b6ceeb06d9219602981298a560b340e48833025212bc33683ff08a248f21d7c333066a0eba431c9a91fa50d961b2804690c30ddc06484aa867f093419f485f859a2272428c2c5139d035697f80d48103081c040481d859a2072284c07f0a1102ae1bb80aa909716fc1fcca1f0616100c1fc8fca90870ea4005483d857a18a22d7c5af0a4120e616682c3138d20de16682c9119d20ce1668afc82533dc409448298382236a412c8250392497a412c8cd0382237a408c2cd102120760e486b890330b1446f481185862ae21f6d05b07d91fd6329865d0fe920362fd900e8b370ed42cd48098b5a173417a86248bef))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5422085e10102235a1dac2cf10710e562f080810c0a431400d80810bc218148358045003a168415085950b160f6412785431abe158c6238069024d007e00f80231de90e1e835801b05b70b6c003804485b70114002801d02850a5e2de829e82df0ef47b0408185b605bc2ff8601056e32d41908323062e006c150829701022ddc6f889a6852f11c414b40818102406440991c70a8611ac8f38b3281030204599921b1415020665a85431be2020216dc16f0bfe180415b8317054241c493582db196a2cec5088b77166a10a4059930522a90b6e93585950c0205bc18b9071056e0a841c38b3314160b6c6a643878a861b2404191a5070d05be1da860106420c8c00d8471052e0ed40b782b70c0217fc1908323062e006c01682a1072a165425a825311be076470a44b5a0ba16540408a16872b00dc46683c307290ed6935930d07620c5c838816f056e17fc00d802d05420e5428b85d720ba1bdc36a83b5024e2d942738560876b1be435186f50db640bc5958a0101061dc48d28b08872b00dc53c8a9b0db6171437a85f4852f10e41b6905d052d05be15b86010bfe0c84191831700360a840b7850920ba11c41ca84bd0b2a162c09383b512fe094c25a43b58b2a15740ec83b51266094c70a455d806e4a244de450987d2150c1298080897b10e41b68296872b3ad400f804482df0adc1509071088216fc82e863d24d605bc2ca8127072a076468c4395806e0194548429787c2012402290ad003e12f20b7c4670b7e10a42fa83950dde139c7d590b313f247ac591405784a6222a00dc057052e01dc0b7801b05422f5c95682531116076428b86aa870f090405942978bfe0c8c15b831702de006c129823b0b9241741508081087218f414b8f911e220ec41c38937134e266c4cb8cb5068e1ddc4b2438786da08ec1288509112e25544a081d90a2e488c1c38e3a8a1316fc35b83b510fe24bc0328930876b16848f587010e063e0c361887b0d7a00da14bd1c70482221c4bb896d12de08d62df80648103417411d82971f2208d41da8937134e260c4d086c905b603342338080876b162c1da897f1266268c9448992846b11c431e8717080e10342078235046e142479f43b588ce162c1da83950aba3bea1dac897130a25544ce89990d02076428b929307691576233858b0b82157431882db019a020214bd1c70da60a5c1208887078625b2369c24112e10a5e120888712ee25144b684e7052d172606f80c0865f172477b41d388ce21c20b7c32f02de1b4c0e9432f83a609ec0b7805700361f744c6890513ea23cc5a784390fca2d0c197863d16911f7602b816f00ee0a8428b888f20ba1f7447e488f8036015c0b781d304f6246406985cd08e2037c44784390705223e03b81d90a2e0a842ca86ab0bae1be4351807703b2145c238905d126a223c0878b3e926b0e2c5ee9118923305bc15c48a7880623cc59f46aba0ba175c4c386f70786139c8cf469385060e0a319ccaf1a4d136649a89f089870b6c4b342978a2e119c3198560845b0f8426141d38d2605be2388317056e0c842ff816f019e219c116416f80360c5c19183210bfe074c15b84710d560f841b6816f052e2a84491891914910a5e69a92152422424414b814714ee13644e046ab86424962235c5431341074e92c869703a608b669a923b1ef9074e15b925902de0db41f08a1308e20a8411681d31a6a48549089091052e051c45388cc83a725540e98940845b49640b782a10b4211ac21b83a3096a3efc36f921508323d042918f832122384c529822c896b10dc2d083a31c2a3efc35586de88d70adc509925906da0f842388d35242a48448488297028e00dc49289470b7e11aa0b7c36d1e2205bc25a4a1792aa266428b84e71cda3d747344a138182023c92c47e5886e1f947db86e7010647f24edcf830be91f965d587e4914f483c4538bf28d573e0c52944d985b634b2235c2db0866184a1b4c46b0d5505be0ba816f06d2136478548a783b2229a3f2c3d50fc9039e28b81d7217a039c2248ffa92fb091409f4917805626d22edc2bf13a515762df894712fe25f428b84670bb61572453c031006d223e1e1803103d2306a02bc0570606006c30286d382320ae202bc30300362f5c02b44d5996613521dcd25d1d9a21ea02bc3030036015c1dc82b90a7b21ac82e83030bd60f1c447802b049e3bec2da86d30ac10ee6181801b00ae0ae4126905d06060a842f583b90056226c4b188a5114e075c28b85b50da60ed21dcc24d03c20c4433786711f061b0c343823110f600da02bc30300362f5c1dc80570606006c3028953019e14f405988cb006e00c484e43b98036252402bc3030572276c00d82a100ae02cc11e83b920ba046449189a716d2075404b8917204d0ee600d8057016608f4181826520ba242c5098bf3006200ac4ff405786060ae406989db003628542f5801b06060ae482e80571216093c1dc8a13805624da1dccff90ce23ffc3378f830cda49dc29182a114260ee414280010bad284e2078093090e409c1d889ff250e2d7202bc3031246269c50886fb0a222da40ea824d012a0ec402b45eb81a60dec1e5863d0e2e1bec2f584d28abb14941de855c93b70c0c00d85e10c091afe295899a8803095c27380310786100208cc5cd01a60bdc1d6838102311a4e00d86048b832254444887f2512) (ReplayFast.packedGroup 6 0xcc06d812108f208d40f389c0846b036c0908439046a1f343e78cb7222240644098a77238e196a11ac47903cf1f9403b8257209e05b2090d0c512a5036e23c84e70786036c4aa85a110e205b206dc43908f218f406d8a950b4212f438186f702d9036e273847904fa05b2019c4390f8a01dc91b8037006649ac31e80db09ce0484018899f1e8a298a090c955046a253206dc7c500ee49ac01987e5246e254c5509139016500ce3e28077006e0d541b68f110fca10e47c4847107c243fc31e80db01e2012427c904104a200cc610832503cd036e3e280770f8e023421c863d1e221f9491b919901c60e247ef923b0832485400685390306022c0308bc30242036a3e3cf11071246a23e2c4790c274afc0b640658c2626f401580648c27019449a8a970036033c07087c70f8a429415d8037107a2a6c2df85a10866210c84c4065926a2a5c41e8a9b0b7e1f1c3e28077006e10cc03289bd22223f0480c8a73129e299416a82490c26482c54c4065907a2a6c49a8a970b4200dc2df812724162a640328a9107964c344a7922d14a920f649a8a97107a01dc59685ff04f600dc4de848b129e049c1e5899f152120f649a8a97003609ec4a7896714e60a9c01589bd019e00dc0708f8b086a020c41e8a6492cf24d454b8119005626f249ac967126a26f450a929914c9257e96c8076926b25bc49a80770596295249ac96f0576257c4b88a73056e487c94c893514c925c6881896f92be442c02e8967a2c629ca4afd0fb212a2a6a4a0c2ef056e24fe90f89359e2649da2a7c1bd0a9e1562499c6210316066470245539e7a154c6dc81931b0d154e0c7819b1c09153604790848a8f151c7158e350a9238da2a3c5470aa6153471c45478a8e38b22acce950aa2155c74d454f8a9e156474c45b18b62062c3a14047864a011c3b0c761032a066c68a47619992066466c463b9c4636cc0bf8760829f0c8431d8c01029e35a21b1d0211dda1182023c04706c51cde7758736925b07648d042118b7e1572107c6c30cb1080e64b820f0422080c64a491b809e2e9235fc6bf12c9006608a8f250031096612c900520752466129840291e73ffc3618f9c91bf458c45048d78dc624da325c2410c95234677c81268b97172c7d148a9884a461a317c62f030900fe01f9202914f094453f488f878a4b8a438c52721fa3f4485a44e9885221c427480b290e3091c90244e989d220e62d0926f21051f9630091648b97023c2e541e783ce04ca0efc4e903be0aac3f245cba35e3b9a0fccfd90b9607e2408c2ab1d15196e16a865b07f644d23f2ce23243a38723efc4291f7d1f7620d8f5b02dd18de805863702991f6605d838e8f67332c1038ccc8f5f44144aa47778b4a109a3b8c52b22911ad635a8e608e2304ac4d846f78a4e42d230dc2f31ed517a630d85e88da7020c77c43638c760d8a110cd371a52088467645478a8e38ba206c40d0b5243e20baceeb02e912761f089a881ab035424e46bd8cfa221a0fec1fd0d591ade538924114dd0d8e1b18d0a867b018c7898a5882b7094c479401782b6005a107c20f06791ad618b88d08d57006c306468581e2078c03b401180220eaa2e8c3b10e2103262e880c884fb0f0c13e4125825a0492057c2a3015d18460008d4a8ab71ecc3d7861089871bbc35a86f888a70b0c26144498a2e07142ad44478892111c22945eb826e2b8a2e0c2cb1499158e1fd853c8abb1194586453d88ca14f2284c0cd0a1114f649f8e8e8a530be483844f586be3ecc7fc42d385f213d2076c2d3019a013c0768e0e8a130b5c7074137819a04dc8f844ff800235ba25ec6c30d0e08c20e8d1e9157d03b682f80ec830f061c0e8446b849e3e6a1f5c2531ed10e562948abe810300c421a8257010105be2d083a28037006c90440b9827a2592040c3c324d213fc27387df0ce1006e04082b9072a020405c846b04f6006c1f584bd131a222c016856300ee26240ec816f10f513660118ef288d711ac25ec3950172020400d82a10bf60f64986898f07d643144af43eb8a1224b21cac395015a02e4040801b005a18141f584bd08724174022801f0b3a16b42d492c921f2020c91544bd815a02e4040801b005a12f409380571ed112f600d802d010202e41ca84bd20ba094c45344bd815a2d3c9568f6887d7006c0568509072a02e404089f51146094c82e840313d90e5600d80ad097a17ec05c8081054243141ca84d9015a0a8448d439596a239544fb434385ea08e205cc39504f615741a185c110fe02e4812888881730e5413d855d0b820fac05c853c8b9311c43ec45c184ae15741f5834300560ee444d434386860fac0f0855d072a09ec05c82a10a7a417412783110ce21b0c2da84e71021158e04085ea86870fac00d802d0542093493486710d863ffc126834287d702e42ae890b072a09ec05c824f0aba02042b18937204a4a544c182bb058e17342f580b3129211344cd8ff90a460faa2b1c39504f602e4127855d003600b42388f6920ba00ac84e8a0b01660f8421c90a28ac3007c022455d872a09ec00d8509a0ba0b6a1cac081017218120b7d0e102dd02e645480b8870f270c95f8a5a817343141c385fb072a006c01682a10a12268c506812701722a6a284c02d0a12047c94a92670a13093c4798938897b41ac16d44b58d0a29aa05cc1d5017111ae0408604872b)) (q (ReplayFast.packedGroup 6 0x53e75b801681eb005c75b88bd006e1abc45b8945235603d2095c6b30d861ac47c186af1f56297a07aca4b07fa26ca06dc8b715e6005a01bc02f002e00dc2d380db117e03d40da86b70a4617a207ac5a7002e109423183bb149a0b7c3b840db8c4e00de00b8a5d1d6e1abc7d58a4b0b4243d2017c01708c600bc23d86b30d861684213402f8b42005c87b802f002e109423188830d961ac43598f830d8600ce1cf8787256100be0178033002e118c01b86cb0d5e0ff40454037806e231400b84630b42277c45d4037917600cc1718037117a028412e803301c60f34369837b018a03042058bd1075100de0198017166a108489b88be806700cc44d80cf1f7646ac45e8627117d00ce019801708c610941e0847d006e26cc10786b2806f00cc00b846307820c0c01b8159238a1a1201bc0170e2226d2019c01708c610941e0847d0d5e3eac0678fbb235603d447a812b14b900be2f0801708f2180c01789c10066020c77c86c922760aec15084048067204c00b8e850cfa29da017c01708c60e7c0418e8521d5005e00b801b029e01dc01b80db08ce00cc041802f0b423be4318913b09060aec11d84eb064e1a140b682e305be204c4e0402f802e053c03b802f0362482c55041b1802e036c0198083205e3b8436f86a11dfa076c0d8814f00ee00dc01783c30eee08c42138a6b12aa0ffc22090e7072100ce00b80db0362053c03b8037005e006c74280e1019e00cc4e18a7924162a841e181dd12aa00c436d863511cd07760178033029e01dc00b801b01c2033c4e1920b15421f443e980d101b600dc22091a504c218f453580f1152a169404c824706d100ce00b814f00ee006c07080cf00663a140ed803706aa07740f98839044e05b20eec017029e482c03b4033802e053c03b8e850066077c90581dc83bf168400b81d301b500ce00b801b03b606c4019814f00ee165410580e101a23a1406d803706a246945d884e9107203c427387cf04c1077600b81db006e254c944894683b7005c21980368363005c0a78077006e00bc90588cd119616842df80db084e1b743618fab03b642a460688c4829f00bc0d8825703ba077c53c81e7029e23320f3c0d3002e036c017801b1386285425a80e083bf07740d88257002e036c017801b236a1d044e186f9019e1a8c1a980e083bb06c412b801701b612cc90241b1802e036c2338429108e0c0c017801712aa01ee2208ab717ad00be00b802f00ee01ec2fd81b1129209ec1e3803704ae00ac27385b50dca1b9c77e8f430802226a0d8c27b003604640678f8b01c212c404180db205e193c34f8a5d02eb1bd43a0414f8bce05b203dc02f002e01dc00d91650b2a0ac4745402f802e48dc8ac4017919201ec00b8077005e29d415e817514cd01ee00b8077005e29d4151807b12a205d44b98a67227e0c2a03dc01700ee00bc53a82a3029e033c03d906f1f1605b453384df060e08f40f8866d0ca61974112827703620ae43cf8d4682eb053c7c5807a829f005c03b802f14ea26fc151802f14ea005c03b80cd1e9a05b209dc5c705463e5a03dc02f14ea005c03b926d153d005e0178a750f921f2c00b8a6700f62a7c59a89bf05e23df203dc01714ce01ec4a8802f23ce29d200bc07b12a240644df802f14ea1a2454f84752242094c03283e102ea07747e28d371ae6439422e825b063e12ec078813b002e053a0eec02f14ea40644df81e7064208d4696417580f625440178a75203226fc3448a9f04a60aac6a38d2b0bfa096c1928a9d03be03c203dc02f14ea01ec4df8af120324bdc0328a670c4e2a7a03dc02f14ea2cd42e282ab14ce097487f80a100ca10a434091550dde1bd40418fab018203148f5802d08862a7c545807b10f217f454e402f805e25440ba81fd14ce44bc0ee806483fb00bc4a8817502da0b9c8d589bf225e019415b8e852586020c54f82e31df1077612091370c9d05d603b8175137e07740b684df05623d34931830c83bb05d44df8077059605b20bac02f12a205b426f9059153e034c83782bb2612299c03b823d056213b2017c02f056e05d454f81dd067a26fa0eec27d02ea2a7c2e6847501a61f243e5849d1526267c5458f491f6e077453340a385d2028c0fe417582ea00be03b8613005e26fa0bac5a104a60e8c36f8ee1021e0194742863701063d1c4df402f84a22324533863f00ca10dc2d28249012e02b431b826523ba01dc374909d14360ac433b802d005e00c404186d124d203c45458f4b037a2a74278817484a302b4128827d82b60192128d01900ee09f44a8825114ea0f8406785cd13520db45494251a03201dc126825086db406403b8a1514ea0a9c80c88c900ee05b44328f8b153d09f61278a9f142a401c53a4251854e1714181826d0572033c7c58a9f05860c2c3378f830d0201942a689511f4e0fe211ac2d702d9079e17788eb153d0486957860681b7019406d8f1122ca00cc00d847107c21c4c38a80cf0a9a03844419119214a0aec2f686911199036e032926b006610e401b9165156e18f4465889b11062314015825300ee3ddc2ff81db119900ce935803701b648dc06d803300ee048449281191f16251c32a8944824301dc12b8403087201dc01880db06aa00cc090880d1381048600d823481b70d54019801b01b6048401881e71542270c3f28077046b0b6c1588bf483cf) (ReplayFast.packedGroup 6 0x175c2da84550b7a170c25680e51f8a11342ad83210a1a191c907804b19e5022e00b805f056e022c03b826d05420f1c218824d08361aec33b831100ee017c150802f002e00ac44d87670ec6137c037408b811604b402f82a1056e01dc12680170862106c35d867706220c2c35986c30d623b843578fe30b9a11dc07180d304da043c032848106f205b41d184df0352069c0e583ff11960e744629299251622f20b6c05f0542005c01787a70f4a01ba096c05f056e01dc150801711060d7c12786bb0cee04b4188408b802e017c15b8077054200bc4aa8431049a106c35d8677104a0c42037c24d0862106c35d867706161acc36186b11f0611941d191bb25320b9202fc06f0116019402f854d03b605b444d41db81a63e8a0b6c16d00ee01bc00b9039117d05b6045806500be023c87f81f902d9022e045805f80be01bc441408b802e3adc3588ee103b6005c21283e9011601bc8c388bf20b2226c2ca92990056291c45e825d00ed076e19c8016811701bc01788cc80df017c017801700de033c04581db12a9022e00b806f0116033c0edcfa30c3a01920a7c42f0f1e0d7a096c4df1285022e02f801701164a644a2408b80be1cf4037801719c603c2037c12d00de022c17a893e8117053c096806f005601dc02e81db05ba022a0edc0d300be005c4a28fa300ca3e9c1cf414f829e26ca09dc2bd0cc104b600b812d0275073e00b929914b905b64808928825b04b4037801702b2245c03b91db21fe020c1cf806482b3458c00b412d80be005c078d163128d036e2e680d308ea1862037c02f00be25543e887d3002e04b4032806f151e455c8d7814a80df00bc02f895500de005c09680650d661b0c1e08bcf0cb247140418a6b01b603c48a6825f148d04b6017805f12aa005c04790e3151e10b48c3815881b7005c1e0802f00be255403786b30d0e1b0c86e8f730e3629ac12f80f080df00bc00b8eb71f4201948718a8e80bf04b43598fff025a05b40ed81dd01a6017c03b802f002e270c7d3833e80bf017c0b68a19009a073c0ed80db00ca00bc00b86b30d76188c47980831f6e2a3c01883c100dd07760ed805f02da00bc74280832032270c28f801683b7005c0b6805f08ea0bd490f8f8100ca0f8437541cf839e01dc0b6805f005e1c4c4668ce30056226a0e7c16d00be00bc173893f119905ee789921e82db005c8b1817b002e10c402f816d00ee106c3578f0d203226d45268095009e039406580170862106c35980e1036b020c479417b836a05ec45f41b582da01dc02f9019113505ee00b843108361abc78691f1011505b60b6817b0f42005a0d8d033083505b645f816d02f604b43578f0d012a431c075417b82f60b042e0417b8576017c0b682bf1f2226c20b6c05f005e29e47c589b4825b419400b405f80be04b40b680170862106c02f80d3025a01dc3598fff1f4e44aa0b6c077002e10c420d93070d7606c45268677088904b645e805f00ee005c218841b0d5e3c3409689b3012a292c1659046825b04b40b68a5d14b24bec17b839b002e10c420d86b31ffe1b0c2e688bd00be01dc05684790962183413283a30562397c2da82590b3a10648ec84e301e218946cd416d917a017c03b80170862106c15386bb0cee1ea45254159a0ce29e20a7d299002d017e00b805f02774a6400b916314b9017e02f8017025a0cf494c89b2825b00bc00b929914d5017e1cb8016805f00bc032812d011e017c00b813b00ee073c12788832606022a09dc01700be448c217802f00ca04b404780830bc20c0c232841b23c61ebc35786b10d6625147d58f830d86297c53f88a712a608ec342901a825b00bc03280170b7e04ec48081bb025904ee02f801708ca1b8c2df813b054203840698533128d04ee7b1801681fb4c0466f405f80be00bc03280fd124a24040478017037616fc096cf63054224a207ec05f1136005c09689b904a603f2096c0170b42094c247802f00ca10ec02f889b0eca1da400b83c5077627044dd8f49068245a413c837f13660f4c46740fd88623e8435986c314fd017e02f807702b203f4096814f002e220c4a1894705462072096c0fd00be01dc0ac80172612220c4a182cd09be1e6207ec159019e11dc017806501fa04b409d8945087a023c349854c8277017c4af412d80be01dc0ac907125b2251207ec05f00ee05642f082fb20e2251409d894680bf05640178065002e2bc480c873f110625140a685a7036a251c4a190f503e21c1c02f8fdd1f42252c21d834107de1cdc6918d2919960c5c18d80fd025a05ea0acc0cf02da40640ac82b7014505660b69019002e10c40ac8a4d0d8a29720acc16d2032076c0ac80170862171c8f388bd14960b640ee8a611f421abc7d5909a83bb00bc03283e1087607743578fab22e21794531859d069605120eec41b002d076e3d691e70f6906c645f84df149905b603b87f7002d05663d891e70f55053e0178065142a0ae42a6402f805e01dc3ce801681eb19644d94037884a118c23f86bb0cee07843c192db061d00be0178017006e4b0404540378b7e109423187010e063b847c186c3228e1e1c2ec402f806e406401789b90b42005c0a786b11dc203d487b892481eb005c12e80a108860ce4062403781ea005c212846321e600dc0a786af1f56428407a4037806e46ac0a786af1f5603d447a80db1285))) (q (q (ReplayFast.packedGroup 6 0x4c342a681eb0e3e069a092c85b0e6a00143af8045036d048e074801b0086041c08482bb052a048c424882f015e0b0440b8f910f19048e083810901d2006c15d82950086048c40d82d90fc1048e083810900360aec14a82cd05861f6a074c043108221dc09c887701ca06f40218665108103960218103021203a411d8123108221dc15885bf02620494072880f0e5a0ae450a878502521fc2072c1391f521c2433b830901ca1cb209cc2cf05920b0c3c2880f142a209a098c10701be010c0918841056201a400b41258c0e32fa091c1070206048a074c107020603a4091c01b017e006c25484990242110421c85930922082a090c38b090d03d6081810904060d9a074c043108212a408184990212181c32285d50b32023c3ab824d020e04146f48dcb1c2e067c3f840bf8bba005a021c0e9094a010c05f849909520c8c00b8107020617f429085931b0903a600384a50012010c05f8321093212a418b81230646040c0828109056e03a4290856f02e204943cb86fd0e1e1e52074c043017e0c841918017020e040c08481471af6037c1038130817f02fc00b84a90932164c08381031c7e381c0c48dba817f001c02180170952129408180090932042418a831f024602fc07485210166145c72c8e6f040a36e2074c007094a002418a849909520c7c091801703c61e5408687d5002e041c08182b70ff605e466340bf80860c7c08281090441010e2548103001212640848043017e459439480e8817f010c0ed84a90206126408483250b264892021c017020e04240e782b5094a040c24c8043017e03d409085df1b32064478d826e817f001c0838109052a12a425281030012041424c81390fb602fc19286ff02461fec10f8222817f041c08285e28087005c08381030ea2041c08180170bba1264252838b07b60e141c68521175a04240e78295095215bc2fe91130ba6082c20e80d90ba2120405f821b0085073e00b84a9020e040c08481dd0bba073c18d91132449073e0e7801683bb005c18e81cf856a073a0edc017094a041c08184990bba482c29041cf802e041c08181091b6a39446fb8751040a062418c86b48273041c0848295020a392c6ef8c051b85048607a80170552041c0848295020609d437f83251cf103d600b82a9020e040c0848ddf1afe08146f283250bbd03ae00d908481cb075400b40c18cda19d47868fdd154a03aa03bd0490e02197c16a8017055207c403b8277019605e4370407785521caa036c2a70a79002e12b904e800f002c00384a3092e005c290818309fd002e003806d2332103c0058473066a0ccc24b90d3079a1d3c00b8077089e03d406792ed10ce3b0414181170ea1001e0368697000e002c199860d21a6181a003c0c100da0cc4251849f092e001c60791990d2e03943ac843b10a6073c39780450a4213cc09c8031185503061af86b11f0601b41988c0f0182005c9199299056a493443d8d730e8e35143a5875d0d160c8480d40c180da0cc41af86b3246606d41fa4071812a165a036c0710946125c272852100da445203ac2cd210501c603a8071002e03040e181c10e49030600580c1079a04843bf40c180e2183425384970b22005c06092a8824301c425384970b22076c0908e3e83b7181c2b984fc80e301c407284a7092e164400584a3093e073c290877f07923a72072c01700160ccc28b80e510e901c60e7801703b6180c25184970a42129c2c8800b0efe0ec41e48ea50a2e21f4399886d10ae16841cc90d70b66148c35886bb075e3e0c311804d2562066403841db8946125c0e78521002e002c3bf81ff07620f240ed851710da20ac86b85c5055a276c35841db88ca076c436882b21ae17142a041db88ca10bc23e86b11f064b7c40f892d0e41073e005833301cb434c0058473079a12dc1d3877f089e03d42b280e4834f097c20e409f857617cc2d6809e82db1aec126927882b3119412682b122c1054e15387a8826b066c6ca41218aee159c1d340f580160cc41998ed50ace4952078c5b10b5d0396067832b10cd030609a81d903ae1c92045c9330c4237740c98e3c80ef002c2dc83cd096d01a60008d4119ea19a4685406580ca271c55e82cf1565019603282cb148901964f582cd13c1017e16085da809708f40f882a30cb21fd4448402f88ea493a00bc04b00be005c017807700d2028412e90ff00ca16541cf8d731a6a020c18b82130f6e030411b815319b901a600b916300be00bc03b82b7039d00be181804b00be00bc00b808b01ca019475b86b30d860ae40348a6b20b203c2034c05f06060ae4025802f26120e1c00b80e500be0c0c15c804b2612165423c90290ad649dc30681210ada01846af8d19188e01a45e1889a81e300ac07a40e58096023c1f080e50606017c150802f002e0ae420d855d01a61aec2de86770376093c015830b057641c414f89c308ea1baa072c42f002d022e00b823d0116108c1fd8425085a0194025808f0606017c15080170572119406980f101ca11dc096c69320e103c61638f5881cb012c87189b88117005c02f82a108d208f4025841b0d7619dc18582bb058a41c44d8404b80be022c15c808b002e03c400b804b22c6022c0e7404b80be005c218841b0d623b84087806507c21acc3618f830d5e3c3404582a1005e40640ac8a79136a11d41778253074602542d1859f0aba) (ReplayFast.packedGroup 6 0xad412980171a8a34ac90a909104b60444023423b827201dc4098a0f0146005c4d282b703f717ac59b40a380ee02cc09c90ff16e6028c59b9019141e005c34086ef0cba142457140a382720adc09c807701660b9c12e83291282180a03bcae30272028c0fd8a0f25ee2bc403b41fb83f604e400b82b5123e03b416e8b37225e2dcc233823b05d61f0c5bc423b8b2a39da051c1fb0272005c15a891f15c6070c4d280a3048e283a051c1fb043a04e406780a3027221cc59b91e7047605c20fdc91f0272005c15b8b3715c6070c16881fb134a08fc18941fb82720adc59b8017123e2b8c0768a0f02f2070c0f8821d20e20c540bf81fa848f0b743df423b85e22de211bc0970d3101de03b8b728273005c5718b5302724afc5074139846e28545a982b315c602cc1629243047a04e411b860d083d08e65e286eb1ba907ee6e881fb1bb508de59b8b5315c629445a98b3715c619b4337865d1f06111c34e413996f213b45a94077941e01dc5a98b7902724c242dd80b2827301dc5bc8b3720e20aec5a99243027101de5bc8813044a26948d58077166d089600b842b010e0ad41f6409d818a02740f5cbd70c19027604e8fef000a07ac30140c5844a27d400b80c5141e09ec9358a11141608d62df8429046a469404182b522a908d600b80b304630ad41208542818b08944fa88ad046208d450582370166028412e894113d2445c32080830782031422189fe846f19f48eb8420846b44bc87f89e90cfa02ca118c4790c05089e162930a844b0894181827b0c1908961818bd70c11088e5c58223031606245d94223978a063c5d740d981b23ce2110c00119b100be3b08d41199e065c6854007800e00ba10fc0070b95016600380588423001c2e4414b800e052a0a2c0070289050e003814281f7001c07d40ab800e02aa107c00710c1082e00391108137001c04d414d800e0532104c007069d081600391308407001c29741ff800e42920fec0071c99029600380a483e7001c86d41eb800e3f020f3c00706ed078e00385ce83bf001c255400d800e00320eec6bf134d076e38b84851e5614020e7d2d5135105de140827f02ed06be24c8ec6834f1b1c00b4025800e0094006419f88a649444fb4125991a34d41098cdc81df049407787b2824b320c642820518f901fe05d8a83024a01fc8488755002d01fe281849315060e1409287c1002e0adc06f8593172201fc3dc412595061f0409291fb0646191466182b7245d05c60038f7c824b1f041c680df22260fd203fc44b00fd048e31c89ac821339b466082071cad041615b817e81eb0adc02140a9841a349202dc0df0f71010e36080dd042900260008d5a800b010c00280090e9a016c08181092476119431991e28013010c002805b2476040c0848fdb107618cc1cf400580b603d41508125024600140a3824f010600ac047878d0f020fdc0824005828e093c04182a1020e00240848005011e02a40b88415142a1e6c32788168153051c2e286552326202c054886e82e302bc21088228247016c07a82a1028e00ac091814f22c605c4057412388ca1e3439c81231da505c60848107082a03d4150805b142a1d1440b84310421041600481050212001421091930ede171405083430ee9051e232842f108d049607a82a100b600ac0928147057624ec3c680cf20e21d7c2188107021214f42ae8297105d051e092805b08ca03d41508ed3028e0e94212886f024a12a4296875e828f119415084a902060414084847f20c21aec0de8677061608ec12587b920ee3e4c0b887a2824b016c8b1805b0056002400281470eea049417a92990edd051e02d802b024603d415084a9020e042420a824f1f6a0c2c41186750a5a3f7483287488247178415d812502461dd405782c50fb5048e15e82bf02461daa092c1070212034c36640f58eda12a40818499021203d40478599224d03d602d80f50eda020c8b184d70e9103d602d80f51ed60aec08381030562051a07ac6790b7a03a47b582bb01ea1e3430d8817047a03d43c682b10de60c2c43786750a9a3f74832875e81eb0ac409286f30476093407a886f011e1d7a0a3c4c308ca4b5c35c8513037a02fa092c465061619bc93086ec824702a43ea40e58efa4ada057c82f01521fea02dc0af0212041c02d80e502461e1420a8827015219544074123820e0424812882701a6173414f82bb252902a62d6810502120be4054823881d3173433c40e580862104057c01b0952040c24c81090b26449a02dc043024a03940748123015e051c02d801b0cf2010c2de81030932042484c869121ca1c0c3a684cf1fb61b0c1d0883a80b7006c17f87e10ef2041c081810502120014391805b009e06bc628820918c5051e021800901d61ca40f4857f261a3c442484131856a005a092c0e501d2048c05781250086051c3488739261a04c48b9414782464a5209cc2a31065049600480eb0e520494788857f00861812092c00901d61ca4067801b008604e413940af824603a407281bd008621240928817047a02bc15883090ce2002402180eb0e52020c479875f02734c34098c57f0c0902be40b80431092006c0848131105e0bf405741318086006c083800901a60c0435641258086212409180e901ca049494a878c824b010c424801b0952040c0048a15015203ac4178ef10e520a8c34791ad024a)) (q (ReplayFast.packedGroup 6 0x8488a8061250a006c0898a071402274c278805301b1044e07f81d5056a4454300928520d6048c34640ff856a09241ec930d004244543008061250a006c02a811501fe27b408989c8822b2b245a28113838613c406c40ff8036092462c83d9261a0084300928501fe13c406c818d031231b45418c4e81ff16842df80bd245a2afa06cc54518b231ac62f856d0aea31bc63685190322313c0af815101b203fc62940d997d2064c5f140bf89e2057c7758370817b263c4ad8989130e16fc2d0867a809301244e440b9817202f45f28c5d18aa058c0c78c4a817b02f462b8be7031e057c62640bd82ba059c5f0818f17c502e662f8be902ce3192033c50b24e6249a024cac111a6267c55f403591e6496a010cab7087e0124205920b07b2006c942848b002e079412480b9017e159492a80d90ade008450a8067006a02f206cc01b04d205f4385406783ca0124030806703f502e608a81131e52068405c4021802e482c0f2801b07b22adc21f824909164a14024840b080e11c405f8d8307b614741c6856524aa008407584fb01b24bfc3478027243204cc31d81b306ae0d74609818f181506ce51e82a7148100860f2804900c2094401080bd036628b201ac04902fa09ac11f82af006a24f20aac12702720552128c2b3055a2c644f088ef162e267c4bc424b84962ebc5db81991765092e125819503362f32125cbd5032e2f12124c4710dd6101c55b4247a48215a476b423f980e065460b41fb916a220444c8df9117102de08b8a83016d009e013800c808b093c02b401d808a007426c410d803611d43038b8481fb364c653820d1c1500060fd831f002e000407e80c902220434112c28504490436088810d0086112c11dcb8716fe08345c9410d97122e7408689aa8193005c0648105000108d600d88ab0056240a115c5950a5a303c2c38f368193005c0648000844b082414580fd01ba00140c190210926126c2508481041e16645d3420997122e041068b9483f7005c00087270411032607e81fb01921c9c077420b8926060a07ec28102fd03260b3815d1e26037400d80fd0512060c810817f1dda189424984a109a6164c1f986071752032207ec01b01fa3f5c22685f70f76099207ec01b01f903260648ebf170232bc5ca40fd8c1603f2104c017000203bc0fdc28502fd07c693b8f130d99073e06f812481db10f4076412982522ae20a2c00504120ae20a1c60f077a0dca09cc4671e9d03b6047838280530f840fe81430052051206ac4c51e5503062a3854f0aaa156205ccf29022602de25f858080fb3bac1c7404f802e013c49b80b7134e02e4060898d05e240644098fef056e041403e898303e237844b240c1816e269c027893701720c0c15c847501821bac2098f131fd1030605b89a70172013c49b830305720bdc7eb80cf0d9a03040e780d48183013c49b80b90606285415c40b98172013c49b80b7134e03044c680ed05ee25941ee898302f205fc0f48dd481db013c49b875b02e103060278937016e269c3ad82f102e102e60278937016e269c1508017055a0cf44c1404f912a02dc4d3804f008e030400b85ff01da02cc81480b881db02dc4d3804f008e030400b9221130603b44b240c192ca4afc4c6404f8272263415889650596013c0608afc83b707a45c74139816e269c8b192991306250405940b98172260a05bc0a3027226340ed89370bc20ac43ce80b683bb1fac31e41db827226340ed898307ba259450a80b3059223d438486772615076e13685e1027226340ee804700ee006c00b82a503aa05fc0f481db1ba907760518463084a04e44c682c305460f7483041398bc2014400b85bf02723a14041822b014504e600b8983055a04e405990490e02197c16a81f104ee076e0bc89648273260c2f0805108ca406446b40b7816e01da051c5e10146011c0288bd7134210e465b40b782522592051c131127501de02880470c0a24144918bd70b42225412b890b22ca03ac459812680a3011c00b8051124601dc44a926b046a049a03bc04700ee3c44112812680ef011c82e890f0b7e1cc41d883cb122a0d1c03b88dd115901de07581ff05760bb4410814280a3011c0288077014624dc3ad89a7102603ac10589830106192a051c09d22e501de82e807713fe21545b4881301d6082c041864b165101de03b83cb014628445028253086a16fc6ec852b13a1028e21a80312032204c07591cd012e09240418793016d01de82e80310916121c2078f1100ee0fac5054077815a005c4098eb505b60924176831d0636070c60b405180a2011c03b8487087e3c44051815b16c5028e4cf80a316e216fc2d0922d15b1028e78881da80a3011c03b8487087e3c4498689a7132e076c0284077808e028c09c801b079601444d3926b01c6144400b8595056a0772028c433002e014474287c700ee469490080b280ef26844c18467055a47ac7b78e8e80a3020c2d085bf002e006c15a869503f649ac4cd805100ed07ee0718b6b0b2a01440eec06118e104e6023801707aa265c5b4926b046a2d8a051c047014602541ea83cb16d22d742df804115a1028e023899f012a0f2c5b885bf0b42429c56c407783ba0502023c13900ee204c0518a0f134a005c0fd813900ee02cc023823b1026283c00b82e720522de415a91d51cf1011e11d80a3134a01dc0598139002e) (ReplayFast.packedGroup 6 0x10c6c241698af605a40f6417397a62ef41098b8280ff0c842b7807e818f0ae4142873a80f3238c03c92810b4a00cc13d8045086e16dc36f80031f06241443d801680f3240c94c88e2806700cc09381731206241c063872300f210bc2a68fa3011e087c45180d301a223f4477820524e213ac45a403382e6240c2128eb70d661b0c3588f830066241a0b9c00317ae01e60228907018e1c8c03c80cf01c227140ff4079920e0e4c0224025804a01e480f402585ee407c01288c082cf336406f800082c70f0495a40c7818e241a0aac05106c1053615882ab162d04c60228095012e227a022c13111160ac402288970262222c01088930006013c1ee88850a4e0b342574131808a225c44280170262224c2d0920b009e149c37b87050daa112482e84e7111904c600b82b5008a225c44292b10dde3eac47a92c1110e406443f405d8bea049a022c05d008a222c59688932032221c33e814d1111011602e888502620bdc18182b1008a28544438265058a397400d8017112607042178890826322241538885057e0c0c23a801703820ae40bc823903d2000c449842f0d51017600b888500ba06f40e081c5037e222c02788810bfa482c4498163065a055412d813082c70bac17781318d7a222202ec87f00ba21ac44580510262477c00d8051110a222416b8179055a39e40bf8b2e826321ac445805110fe2214098831502aa22240c38e0882ab224c814929a82630ad443581311115017643f8475110a017444482d702f20ab428486630cba19243778155057238646ea8bc5017905564448155009e482c926889282ab2224156888502f2145c0ce405d90fe22142e6886b11160bac02e82dd110e113415b817a82830ca40288326825b1654408411b848a4812010c11b00420e9208dc11b025a4b64443412d8b7e031c2a686f3024d046e232811b212a423415d90711111046e9849095059a2212063c0c7054224ea063c01b0542005c063812702721bbc32e8fab023623dc15c904911d24064455850911b5046e063812700360adc48182350b76285447440c7802e006c06382b7120608d450a88e905921634384867710524c2a063c01b018e224c47b82b923ce23a480c86891155031e00d843d011e031c15b8f6511ee22ac3de90ff11d1031e047843d046a0ae423b80cf025902466c4811b07c20f9c0638091150605040aa914d17b905560648110807f00fc00641339dd604ca0a0c45b01c104ce08183e7080e044408b84bf242e0032098c0511a8d01f6541807c824313048728f3881730a3c1468f3880d302e4034411d80a2045639d801680a3005c08a832300a202ec08e4051863a005c19180510bfa045419286c70f82487c889841c80a30454192832300a2005c0d3818302fe034c77690211736120475f8718823b1b1c5cd86eb01ff2e8c5c3819b1731014602885750c05014e48d89cf00a6280a028c601022a0c8c00b80510176048421c846d01fe3512028c323022a005c02886c6822b005c393811102be2a0c4038323063a1c9c0888a83022a054400b811d0262064c674801703263bac30881ad0c86453474841319506005c19187270b5d04763938bee822b058400b8743002e16bc00b81931ac5044e67d8d3d031e335207fcd03031e3372028c0bb241611e42ff8051002e11c40c186eb092612842c9851717b9039e0ff80ea81b305fc2a940bda0420a440bf40b981e202e40ca818b1506331a05cccef031e2a0c6644039886200e4832408d9a8e35bc0cd8cde80b3023402c40b186be3ecc113406781620c3a024c2f503e1010608e8862804f0acc0734021859e217a007c01b224d002e77c86c9060a44ea001c3d9250a002c010920b120e009c00592852416008448385bf001e02b41ec88a3012a0124093848d000623fc02088d28093482c010800b250a241c2d081d3001d0086010800f0016005c12b85a100920acc3f487ee8093008400583d9004f03ac1d68f110576020c4684021a50a002c00b800f07b2095c159802101d63c440418127205e447434f91430dea28540aa402180164a1400ec02b115d003e00b83d9261a4a14905800f00160f6444b82b3003a03ac7888083136d007643f867314ad003e1ec930d1116002e00b83d91e224a14005920b1462003c00e898b131e00844bc82ad0d92020c075402187b23c44942800b241628c4007801d1316263c55b840f1d820bcc118896a803b04c4007905d07b23c44942800b241628c400d80eb075a0b6c04182bb036e2d1477c8b3e801f445455b84070016006c2388017019e07541598d0b0aea0d8c2d7400b80160f64986911500070f641bd801b00060eac2b685651daa005c7898eeb0bb9000e1ec8049003a0dec00792e1000615b42b28569004e3b540108eeb02e501261ec843f1db60d2c1238bd106e9002e00b83d9261a008488a860100c24a1400d824901b20124005893913ee281c4e9803104ae075402980b88017012403085bf0b4202f40ea82b300160edc6348e1b00ce15d401881ab02be2fe2005c9310016273205ec0550de205044f7404986aa018407f85bf0b42095402a80bd245a012207fc3550c5a03fc4cf83b7017a0acc63440ff969626742f38ada81b309241ec930d00424454030928500360ad407f81d50226295c3168c5f0af60362089c0ff03aa0ad412483d9261a)))) (q (q (q (ReplayFast.packedGroup 6 0x38f2000c0010a1d016e000805a80a30004028401b8002006a096c001025906fe00081f281ff000407f414b8002052a0dec001053503a600080e881b7000406d41b9800215320dbc00103f106ce0008868835b000426841ab80020e6a0d3c00107b50406000810083430004961419d800237f20cdc0011735065e0009084831f0004494418d8002441a0c4c0011f45061e00081e282ff0004739417d800239da0bdc0011a7505de0008e8282e70004710416980023a220b3c0011a85058e0008db482bb00046674151800234e2070c00101c105160008298828300046a2413f8002386a09ac0011a1504960008bf482430004695411d80020a7208bc0011bed044e0008dd482230004712410d832e0322024c0490215036600080d88217000400b82b51a8d042628b80c8820f066409a4105800234f207ec001022501a6000806881eb00043c540f181e203d41ac8c150316307a07ace29031637ea078ce33031637fa077c00119c903b60008d4681bf000419e40dd80921812064c0011a81031e0008179038a37540c08e1e812f025c0e58445058a3f32061c00107ca088c083850703bd02fe4ec897d13f502f60008d3e816f000408b8493030601a2054c00101e1022e000875280c30004045403f800202a4001808d005e07942bd857f0136041c0c1817f20423bb424980d30fb2134c30384752586018424083e7007e0d12054c049011b000404640a18002154a04dc0010d8d00be01780018002037c050408986b63802000c2b901be00046478089000235cc1f08083002e034c04d800101520fc4204812109fd02a68a683e101a60adc2638f1f21ca043479b40a1802e026c00084ff150614d418f809b0002341466f81891a3502262ca80888137022406f914d020a089415c400f801e01ea00dc1fd03e5003e00b800f022e012404d801b0119026e024838b0915010e2838520801f005c00784c9098a124c0c183ce801f003c04d84c1092a0cec02491730036010a007c09b0982003a04dc0490142459400d9173020216542668003013502861c4848a813701248b28ed7002e006c23884f70436050405e86c6811300046b940618522085202dcbb904961baa028cdd70326386a024c04900a2005c00080bb0e4e00ba024c051002e000403440439e0e44a4070400181be000419080431506049488f80ee808700041908051002e010c09280ef0e7645ec2c484dd07ce03d2021d14d0086016c1e740439a6a32341038d26800300045418001002e453439383ce8003005c000804900360ae406980df00c2010c5c48b870112000406f806100862e1c5c482b901a6031c1438f388087037c15c80d30092006c02182090476022630382651fae0bd4375829e808702240c480df0572000413f8285018e010c681408981be0ae40008cc9190208346838d1904fe031c021c3d10085018609280ef223e031a000c01701be000403086ab0ada0ae4021c01b0c0e165420690de800300040448111039d000635585750092000402182650d560ae400d88090c0d022635582b90092006c303880904c9010e06f80c902ce34c41098c8a80031aac2bf856d0aea018402480431dd636240a8815d017e037c0008d6b1a9604bc6748e6b03722572030c2b904fe037c03080890502012404d80010db232b204dc089019208840548960811304448a6815d01920422030c57503d1015603c824d0089014e217835f1ec61abc35986bb08a23f8c36186770b6e0c443c8830a8093006c30380dd00360154303860d0056012411a801703aa014c4ee88510056006c1508891085210cc50490e313f9014e15c80d3046a11d400d8809251601840298c6116fa037c115404980aa022400d86070c1a026c00b80d324ee2024024856503de031c08582a1049e0d7c05b86b0813700ac150824f22c60d7c45086bb0cee1fe44e340898056093c00b814f09ea227a02ac0fd0036181c30680890046165415c801701a6202493b928b00921594142805500c2316c630818d18f1008e05083e1011e303c796843d11b2097c061802306c9022607e801b0c0e183407682b9000a006c06985cd011227cc4eb82410b4a108424780830fce026c03c91b302c502262e680d3002e119c1ef801b054211bc08e883f15f610a412085a523ba0264327813f07661b7436f87e70112146428a86a71f062d1c1a3834904e2176208ec42501a6119c150807908fe4a647b18ee30d5e0cdc333814515ed03b623a801b0572034c2e6811d253203b457c411d81da2d3207ec01b0c0e037682c82b8816f193410b407f882e2b141b58b1c80b70a143284043802e016c02180df171a01fc3dc80b7097203740b48d8481bb01fc10580b680ff2e3406f80dd00b6010c00d907709c201fc15c810d0c0e1834090856924ee16140bb822b04c902de5c680df00b6010c3dc8169171a010c06f87b901ba016c002801b01fa0474289819717762ef40bd86070c1a163c10180b6823b2e3402180df0f72037402d800500360ae408686070c1a163c2b7820317ba02de13184ef041e0a046c240ab81a602aa03fc05b0036358202dcb8d00fe0adc190804300b648540c2811c80873cc405b8321056e112c0be865101be05cc021417d816e01fc02880171e622e346c240b79e62006c00b82b9050a358430685790ad215bc05b8d8482f7) (ReplayFast.packedGroup 6 0xdc03d827b125e44fc09d403780a62394553803715d6016408d802500a623940b689d900f60bdc838815912d900de02c811b004a014c15f8093006e2c0a049c059023600940f0805302da27640dc896d08621aa202cc05302da2764067880300f6009413d80eb12da039c04182570576239434186711ffe44cc04980f3001601640ba407b802e01242a280250566145c06480f700920e2c37d405380f600940298153034901ee029815300f62854595407b804a0a9c029815300f6280456993110cea3f74488812d111e046a096c545030e06c400b407b8092009402981531966071408d807b1331014e012802b004a002c2a28f8b025a24bc029811b036e278c890895713f506ee06981dc80a7012401284790c1a06ec029412d80923e2c012800b0a8a09ec0f58023037604b44f14145828a00920e2c2c1054e17147f28f0d0ac63dfa0d8c51705660e2c06441538092054c2f080250c0a04420d6c00b02db00ac0124109802e0e2c0844153804a000c0d8414583c2072c46a414383922b4209bc16d20c9048e2f38ad0804b0124012811b026e2d1409180cf106a038433f81fe826f0124091802502363e2c94c8af482470124012811b026e048c0a184650b9a034c47e89ed0fce03840a985cd216e293c15d85ad0b523aac0a24143809223f44f6802502360efc97186bb0c46074400b412380922d1447e89ed004a046c55f8123045d04de02489ed162e23f4012811b157e3ef478683e2804b012455f807b130e00944f68143162e04dc00b4143835a050c0dbc0d30b9a07720d6c049004a27b403d898711fa000c5a18095168a0cbc55f41438092054c0018b43004a27b447e8017072a050a012c049004a2d14024807b130e20d44e280e6804b012403d898701d620d47c5802515ea099458b81b7029a06b20d8c147023506ae0d5811b085e06c448888d50b420b3413341b186be1aec33b8017049e3fe20d5c1ab0056046c217800b0a6e3fa41af859d254906ae015811b001606ec94c89d8834b00ac500411b80922d0408d802b13f9046e02481b1164e06940d581ef01c62d0408d899504ae002c56781bb160a169411b890c83770124814928b0c1906960d88b27034a285458241a580922d9c5a082c900922d9c08d81a51681046e02481b1164e2d040e289fd261206e48388b0520b22d8415d811a836301240d881bb13f906c60248b410362195458241b183623e2c5b341b1836224320e2c049037700ac5a041b1809206c45a091a70e0e3d7c0dd89fd1f7a2b3a0ddc049168206e4903846a836301245a089950b8e0b0c0d889fd019e0a8c12683f9036b020c07041b1809232cc5a0418780923e4417c86fa829f01240f440f78c1203b2029c9e3006b0a9c076400b82a6002c01a818713f627f407b8a0106be053c35889d91f061d044f192771396148c158824f00a5061e01a800b13fa03dc500847507c2061c15d81b1011e10f40a789d90b5a06ec2d541b1801600d44fe892f0353095c83286bb0cee0714452418793fa10bc0c3892f04ae41940d886b313c606d40f1418781ee28040a7802313b103de84a80490bc2048a01ac00b006a03dc0c38b67034a0b3456741a5932a095c84187090cee0c3c93e890c830f00d400580f7028e216442e899920ca244435d86770562458c03781c90ef503de0dc9071240e0aec07b9309030e42540368b2a830f2d845b38b27054e069207bd071057606e407b8b0516c2046e08d8b6681ef41c415d81b901ee061c84a8b64830f09143278083032d03de84a8b08806b002c01a81b920e214a482c9207057603dc0b4c169054e2bac2448b2482d305a429e8aea82d309140b48fb5164905a612281b081ef2c9c582823316c100d60058153006a3e2c2f08b0512da2014400846504ae419435886bb1f0619dc92682b11da61dec03781a900a500d60248245043a099415881208017012401a815300f6162c0c38257001627ec07b8a01114a05a44ec87ed139505a60b4912113c505a623382f5031a0ac404381ef043103de00187df0a4a27fa005c25702a603ac04181750016193c5b2800316c603dc093400b8092002c5818003142a18143eb853f164a0a9c0b4400b81d6020c005902f16121a7c50a86f50e822caa0bac0eb01063e2c0e98b03100640bc012869f02ea2baa0e9c04901d6020c12b807b0b16193c42780e7004a0aec59282a70c51061e024807b0b16264c49780eb0106002c81789991dc23e2c36f924712d900d60248439006a01ec49780031f12061c3024035809228bc0c381d3006a078e06980e083a7061c4f187c7054e061c04187fd057e272a01ac08304ae005c01a88a4830f10e41f08471019e3e247888005223217b4073415380922cf4426815316b6074c5af818713f2039c7c582f71602195459141df819210e411641d38092054c5ad807b13222cf40e98df913f1074e02485e1167a054c5ad80030c0a03ac041916500162d620a9c04902a62c8c59e818713f2074c5ac814f16024c247c0899083a701242178b3d1212106c35d8677030e27e40dc8991039f095c0e2cff9002d054e0248b3d085e242420d86bb0cee054c5654187809200ac59e4085856602120c2c185022903ee06780fa82c7034c0c34111856203b2086c095204d041e07a8111020e04340b14107820e489a088c111020e)) (q (ReplayFast.packedGroup 6 0xac010801d0022090c02a870d0046034c01988ad008a009c0c685a503de025c44e4045803a004402a88ab01c2020c01c403380aa000c01988aa80470074008805511424c1c01188aa8043004496c801100aa244c457401d8022015c022805d00aa008400e405780ae011202ec05700220154015805d00c6228202ec03500aa00440159313113d015e02a800f115600d4474809900220b1c158823d24c900d60088035006700440538011005601540a388ae8047000c008825700aa008c47c91b51159008e06381308023005c02a81a9006601e400881ab021206b42e280cd055a04b416b8e0f102a197402286ef00460172008c07900aa06a4019800f0022011421b807f035a063402b81ef03ee0ad40eb8087024e119c10c407f80aa06a4156807f0006069428b80c90c2a06dc019801100f216b40a0800b042211b40be414186aa4914273817e82130bd40d0407f85ae04b202ac10900fe0152084c0a700aa0424022800f037241c409382bb05624b6411e8fb51241042602a82b125b2042449092d90562119440c8ed28213000c0e28109124501560a081b1056201544748465030e23b401088371da5061e0a080a70361050e158814280ab05040d882b10e3a003c07380eb0396011402a82bb0106212c4764143828603b20a0cf8b00663e4415d8a15006a42542328ec511f503a606981b481bf0d2c0054035806a000c05380dd241100d601588ab142a3e2c47b80df0069029e0318005030e050428d802b1f1622aa031c1a101d2061c0c4806305ea4a6448e4063883e407c03182f702d2029c29b81c6831303a40c3818900560ac44558a150365061e0e581870261062606981890b2a02c20a0c2b103ba050404780f50dad05062ca814083bb0ac40d98f8b0056237a0dfc08f087a3c840df41d781c6061e0ee86dd1fc6075c7888003005606941ea83cb0016061c2cd812c83bb3c44007800303ae00ac0d283d50016139c02b85b483af3c440018471115a06a406380d30b9a0e0424041cb804e039a098c00f024e056c02240c7802e10e4098800308e2145c15980c9045a033c450889d029e031a098c00f09aa0112043c083010e14ec09340278022075c0ee800f008a095c15d8003026216b417a81cb024e077c04a802683bf228446382a724ea1d020e5c00f008a095c00192951142231c15383090ce2084436189630b6904c60ee82bb03be003c0988045086e072c01388b1113d009e013801683bf4a5444e41dd8576000c94a88ac83af003c022801104ae000c17c82f70052049c0eb80b31b6223e20ebc0eb05760044007804504ae0be417b80830052075c09341db887e002a014c0eb087245942f7802883af40bc32786a50fe6238433b82a70611004600882f900f1004682e800f008a06a404a812d00060694005807f03620bd40d682e1030e0f2c1bd80110d9d01fe10e80788093012403f405580920152019c049006501e60248078833f01240cf409f8092027a032c04900c9015e024805683a7012495641a38092068a0e8c0490abd071602486fa8383012442241b780921c8a0d8c04911c506b602488ee8357012448141a98092228a0d2c0491209066e0248b48831f012458c4187809223fa0bac049168d05b60248b1a82d301243064159809228ea0a9c04915d105460248978829b012458e41458092206a0a1c0490c1504ee0248ab282670124563412d8092234a091c04913e9048602489e0823701245a740ff80922d5a07dc049164103de0248b1e81eb02fc00b40f38ade03d206fc0490c0d03461f081331e3102fe775838d013603fc0cd86ea816f03840c780d101a63c52058c2b10281024e034807b816e00ba034c0bb00d101b65c6811480b301240f2404b8092278412b892a806f4174005402586f63fcc00540118be217b4008400b80da016455a804900b2012c036897b006e000c08d90650d7619dc0a6805900da009403d800b261e3e2c575406d806e000c8b1811a8017012c0b6892f004a01ec01b800b224a06a408d404b80f609ec08d816d009610bc02c89e300da0092025c07b04f6046c02c8025037241c429482bb085e05a201bc16d00f6016401b8025165227fc04980b3057a02c4027827b03722d8c903804b15a102c60128037121e10dc04980b300b22ca415e81431161024e03d816d006e3e2c4ff407b80f6046c0a9803700062da203dc15300b22cac01282a3009201ec012805901c60bfc7f6815080f7054c4888153140200940a9807b133210c402c8b2b054e106c35d86770f522b4a03dc15300b22cac0dc88a916c9016602c807b0356009203dc07b035a009203dc03701a6054c5b485cd1352012401b8025002e2b440e081da80b300dc0a9802500062da413d8119009e27fc091890e80a717e402680fa806f005c01b805300f609ec08d8059004a06e483882bb05ee2c9423182b30f0623c201bc03700a700940b6805913c6034c03d85cd00a6002c28b82b3093a02fa01bc02503ae016401b807b01be25ec049811b01622ad2049c0cf00f611d42a2802502ea145c15981de80b300dc0498025054e0162049c2450049016602c811b00f6014c090804904f6099202cc02500b200dc15e8465260e0a9c3c1888d0372051409386811d9a4c2a02cc025006e0af40b688a500b2046c23282a70f050166012816d114a) (ReplayFast.packedGroup 6 0xe612b80eb090e020c1d880b50c563ffc30f867100e6132c187402d8006009a007c02d001a000c003800f003100b6008801f000a10c420d86bb0cee073a00fc019003e00b409082d3009a00440078007000600341af86bb0c46005c01c83c10776063c06f90d2807301cc0e1813a805b006400f800f000e000c006835f0d663ffc0168011000a00e429185370402063a01cc00501c2032c22f8de30576113200fc01f001a054c01b8003000e00148578010803f054c53e80048033006400880e3000a00ec00f800d20ca1acc36182b102de04dc418882d039201ba00cc03b003e0064002800d20ca1abc7d5802b00ea271a00fc01f007100ee00f8007000603ec00284370fba0032018c1370019007e0088005003e00c40a2812101f627140b840318a8a0374088401f805600142a280dd01f6007c00686cf006e1f8c0c7401f800a10dc07d846502563ac2007c031001e16b401e801100821dcc3ba8005002e0acc02f8085010227940ed803b003e07f2020c005086e02b4025803f801a03941598016807b00ac018403b818e0fc2018c00f024200c4006803b000a00f478880111232029a01ec08302da40bc3528617010601c4002403b801e0484018800d000a1f1c72a816c8063001421b800f0242151423c846502d211fc3598fff005a0384065845f007e378a016c0f90009003e008800f039a078409d400f802208742f080af05f2039c0068053000b00c4002800f001900160028030803301fc4f54005800a00642ca80b1007600b400b403b828a006401d816c803306fc7ed808f003202da01dc14500223adc35d86230296005c01e803b078225d40ac403180620034008835f0d7619dc0a882b1049e25641884031806200e600180068063054412783b9002d00b615a8022804f4a64006c14d001a2bbc0138981118608f489f8ff4804f00345778011029a0ac448989e703722ae44618b31039225a2006c00d0022053412780270a52279c55c9031247e40ac3384027801a05344c080111572179c7c589e6801b00344c08b3900921a42006cb39001a279c008814d004e072455c402783722cc483882bb029a0ac47c38138801b00440a68b39056204a2003c007004e050c0064007801a001c071802d013a0442016c007009e009c023800d032e3e2c0418038804f009c00380eb0106003400880950576005c12681d5055e008c0168066805300a4073400d8062011c006916301ed00c6003800f0202033c0068477002e18bc00680f7055a0044099814f038605e4089400d800e285400680dd001a03fc05981c1000e00c40209299008d0106073848b0d9e0a4c00b838b0a7e07440a44031800e035c23b8031008e122c5d49118806310bc3628132801b001c06b85cd001a42ec3ff841309b60102006c007023205a2003c007001a011c018835f00221abc7868097001a011c018835f0d5e3c34003801102d201dc814808701ed0036018800d016601dc2d280070132004409982dd001e074c0278bc7208a03dc31a85cd01a63ffc32b810d0452029c0f7801701b604740a780bb00fa016a006c03100ee027c07b85cd001a06ec0cd400d800e0044007804f133e01dc018809f01ee0bd4007804f038216b40c681f502b6046c052800d01463bd204fc031000e0044099813d002d016e05d805a80d701ac05e403f813e00fa005c36f0015031e1a0800a818b13c4005403d807a002a051c34d0015025600281fe80ff00ac07d40318056001e00881230062011c007804f000e031c0594007800e0042018c47902d20342003c007009e028c06280ec800f01dc2d687890062002c003815b0422282a003c03100161e2403b804720ca1ac47708007021e282a018c0a300ee16b403f8a0b00620252051c2b1024500c61aa80ad0ac200c40924095824601dc0b4902901da0a9c4f4407f8062047c091407781d203fc091807f014611e403b800f009e043c066869a80ff028c074811b0872003c0278123012a03fc06e807f091a168450d8083219503a60158a110146003c23c8077009e095c82789d08147011c051843108361abc7d580e901e2284403a89d081e300ac074c047014610c420d86b30d8605bc07f40a381d203c401580a3142103c607480a301fd03a602384651d6e1ac477080f1024603fc371902f01d203da078c04700561e7450840d18222048a066c3fd0265031e3f689d0818715140b440a787aa002a04bc0b3208a04ca043cfbd026501fe12781d280fb1164068838e80f703c40114079832a334a035ccd7032a344a032c0bf20421f62031ce9f185e0d6c749405f855e008a00dc37100350146028819c807300e4059405d822a140c282849b0926030c5c8846080af356c6ae854b1a2101160c18114807f00fc0cf8064807f0ed402f8064804701140a78045007e008c02c403f808a015c05d803f029d015e031805d00ad018e0ae80450192064408b81550192064402280bf022e00042bd814e80bb02fc02285770ae20002011c1610045015e0a78045808a01561c5807a808b0044082812500d604d201ac45700f900ce1eb800a804f003c027402380460e241eb800b024a02f41ad817a804703d400040218042155c2a48172804304fc2a58176803b04140bd8357017900061b880010015006e1ad800a800f001c00d4011806a004402a891d0022))) (q (q (ReplayFast.packedGroup 4 0x9b40c0403b837a000a01cc545035d00ce2a28614806315143e0402f8a8a3f82016c1e7000500ae2bd80068053160c00340278ae2001a010c56f000d006e0698002803301540a785770afe023402a814f017e00cc2be857f0aee02446c4802300c6064c00c801b00420d6c5ec86ea80432dec375401b97b61baa00ccdfb01123052007c1630005003601080c8800b121c00283c303b500262a2814e800b003400280fd002d00160068005002e00244d78ec9071a35645fc801b1aa100166888005002d00365cf8ba10dd50016034800d003202a4789800f000a007e0628006801b003408281990316356c05d8cfa801b003400f80bf004e066400e81650045009e0978d5302ca0d645fd401f801a007c2628007008603542a881670316340200fc00d071a007c00e818b004e02ec67c402786ae02ec67e401f82ca15bc60083591aad0036045802f0a0e0e34006806b003a0d5c03c40198022068c00b400f80ae19ac68b85571ad500360798fe0800b03042c080068007007c0158019005a006400f8011001e000c0e48aa28007000c0068005026e007a00cc01f000a095c21b800f000e009c4ea801103c20064075803e8033001400f800f0ff6095c00c808320122bb40148030804f0044003801f000a009c0f090af03b600e421b85311161) (ReplayFast.packedGroup 3 0x5c0058003003202fc0068021071e0df45c68044801b2e34083400b80060064013802b1d92005c03280a0800f001c00b4003802e000c00c800b007e002415a8f130019002e005806d00b2058404d400b80220f0c1de83c50032004c012800b00b205ac01b8023056605d2005c4b9007200cc016802f070a0e3400883c30032006c007803b00ba134c01a804302ca104400540038032004400b81d900122f2c5e48049034e014408184bf006200cc001403f897200fa024c0170022076400c800917922f2c37540198032005a001c0ab0005011e1368184808702e4001404184da0362003c0f3000d00fe2a28042807b)) (q (ReplayFast.packedGroup 2 0x740498009056a016400c80bf000600040af81570006057405e80ef002a05ea001c10b0006001c00880190009001e06180038006006400580070042005c05f838f06fa2e34023400780160034005801901ea001c00b803d02ca01ec00f8f28801b006401480171e260182005c02700563b2402080168007) (ReplayFast.packedGroup 0 0x2e000c00c80bf056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27966 : (runProg 6 (evenMask 217) (s27966,get4 s27966 0) p27966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h60 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have good : Claims4 f s27966 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4477,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1306,Z5284,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3310,(R Z7626 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z455,(R Z4735 u72 72),Z455,Z455⟩,⟨Z1494,(R Z5468 u86 86),Z1494,Z1494⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7176 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3639,Z7783,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1623 u87 87),Z5673,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2708 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3882⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5007,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R Z6172 u16 16) u80 80),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2889,Z7417,Z2889,Z2889⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1362,(R Z5322 u86 86),Z1362,Z1362⟩,⟨(R u107 Z2241 107),Z6843,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3397,Z7657,Z3397,Z3397⟩⟩,⟨⟨(R u107 Z548 107),(R Z4773 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,(R Z5505 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2515 113),Z7215,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3712,(R Z7846 u58 58),Z3712,Z3712⟩⟩,⟨⟨Z970,(R Z4897 u72 72),Z970,Z970⟩,⟨Z1664,Z5716,Z1664,Z1664⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7345 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(R Z4008 u72 72)⟩,⟨⟨Z1151,Z5043,Z1151,Z1151⟩,⟨Z2029,(R (R Z6272 u16 16) u80 80),Z2029,Z2029⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7444,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩,Z4296⟩⟩,⟨⟨⟨Z187,Z4570,Z187,Z187⟩,⟨(R u60 (R u26 Z1417 26) 60),Z5373,(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨(R u107 Z2275 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4803 u72 72) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1575,(R Z5544 u87 87),Z1575,Z1575⟩,⟨(R u113 Z2553 113),(R Z7288 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3769⟩,⟨⟨Z1000,Z4951,Z1000,Z1000⟩,⟨(R u102 Z1768 102),Z5756,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2838 u87 87),(R (R Z7366 u16 16) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4066 u87 87)⟩,⟨⟨Z1203,(R Z5218 u86 86),Z1203,Z1203⟩,⟨Z2067,Z6404,Z2067,Z2067⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7507,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩,(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),Z4652,(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨Z1456,(R Z5445 u86 86),Z1456,Z1456⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7116 u58 58),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3593,(R Z7740 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4838 u72 72),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1591,(R Z5576 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2617 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩,⟨⟨Z1028,(R Z4973 u87 87),Z1028,Z1028⟩,⟨Z1861,Z5802,Z1861,Z1861⟩,⟨(R Z2866 u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4120⟩,⟨⟨Z1221,Z5258,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6733,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3211,Z7580,Z3211,Z3211⟩,(R Z4382 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1312 26),Z5298,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2227 107),Z6784,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3314 u126 126),Z7639,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4740 u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1500,(R Z5475 u86 86),Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7180 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3656,(R Z7795 u64 64),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4869 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1647 u64 64),Z5679,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2718 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3886⟩,⟨⟨Z1096,Z5014,Z1096,Z1096⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R Z6236 u16 16) u80 80),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u113 Z2928 113),Z7423,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R Z5329 u87 87),Z1383,Z1383⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6873 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3434,(R Z7672 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z557 107),(R Z4778 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1524 26),(R Z5525 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2519 113),Z7238,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩,⟨⟨Z986,Z4925,Z986,Z986⟩,⟨(R Z1674 u80 80),Z5721,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2797,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2797,Z2797⟩,(R Z4026 u72 72)⟩,⟨⟨Z1157,(R Z5193 u86 86),Z1157,Z1157⟩,⟨Z2044,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2044,Z2044⟩,⟨(R u107 Z3037 107),(R Z7452 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4316 u86 86) u87 87)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4586,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u60 Z1423 60),Z5414,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3531,(R Z7696 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4808 u72 72) u86 86),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1579,(R Z5550 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2557 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩,⟨⟨Z1004,(R Z4956 u86 86),Z1004,Z1004⟩,⟨(R u43 Z1801 43),Z5770,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2843,(R (R Z7372 u16 16) u80 80),Z2843,Z2843⟩,Z4078⟩,⟨⟨Z1209,(R Z5225 u87 87),Z1209,Z1209⟩,⟨(R u102 Z2076 102),Z6470,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u109 Z3143 109),Z7526,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4350 u86 86)⟩⟩,⟨⟨⟨Z363,Z4674,Z363,Z363⟩,⟨(R Z1464 u124 124),(R Z5450 u86 86),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7139,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3609,(R Z7761 u58 58),Z3609,Z3609⟩⟩,⟨⟨(R Z748 u16 16),(R Z4844 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1601,Z5653,Z1601,Z1601⟩,⟨(R u60 Z2646 60),(R (R Z7316 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3864⟩,⟨⟨Z1033,Z4991,Z1033,Z1033⟩,⟨Z1875,Z5813,Z1875,Z1875⟩,⟨Z2871,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2871,Z2871⟩,(R Z4196 u86 86)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5264,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2155,Z6739,Z2155,Z2155⟩,⟨(R Z3236 u64 64),(R Z7596 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩,(R Z4388 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1319 26),Z5309,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2232 107),Z6801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z7647,Z3322,Z3322⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4745 u72 72),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1506,(R Z5488 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2506 113),Z7189,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3683,(R Z7828 u58 58),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4875 u72 72),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5697,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2726 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1102,Z5022,Z1102,Z1102⟩,⟨Z1996,(R (R Z6248 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2993 u124 124) u126 126),Z7429,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z159,Z4551,Z159,Z159⟩,⟨Z1407,(R Z5335 u87 87),Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R (R Z6883 u58 58) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3460,(R Z7676 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4784 u72 72) u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5531 u87 87),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u49 Z2526 49),(R Z7247 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩,⟨⟨Z991,Z4930,Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5738,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2816,(R (R Z7358 u16 16) u80 80),Z2816,Z2816⟩,(R Z4034 u72 72)⟩,⟨⟨Z1161,(R (R Z5208 u86 86) u87 87),Z1161,Z1161⟩,⟨Z2049,Z6304,Z2049,Z2049⟩,⟨(R Z3047 u124 124),Z7457,(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R Z4326 u86 86)⟩⟩,⟨⟨⟨Z309,Z4600,Z309,Z309⟩,⟨(R u60 (R u26 Z1428 26) 60),(R (R Z5422 u86 86) u87 87),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u45 Z2309 45),Z7074,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3570,(R Z7704 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4815 u72 72) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1583,(R Z5555 u87 87),Z1583,Z1583⟩,⟨(R u49 Z2579 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3826⟩,⟨⟨Z1016,(R Z4961 u86 86),Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z5778,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2850,(R (R Z7377 u16 16) u80 80),Z2850,Z2850⟩,Z4088⟩,⟨⟨Z1213,(R Z5231 u87 87),Z1213,Z1213⟩,⟨Z2081,(R Z6532 u64 64),Z2081,Z2081⟩,⟨(R u109 Z3151 109),Z7567,(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R Z376 u6 6),Z4692,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1468,(R Z5457 u86 86),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7143 u58 58),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3616,(R (R Z7768 u58 58) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z767,(R Z4850 u72 72),Z767,Z767⟩,⟨Z1608,Z5659,Z1608,Z1608⟩,⟨Z2673,(R (R Z7321 u16 16) u80 80),Z2673,Z2673⟩,Z3874⟩,⟨⟨Z1037,Z4996,Z1037,Z1037⟩,⟨Z1886,Z5849,Z1886,Z1886⟩,⟨Z2879,(R (R (R Z7395 u16 16) u58 58) u80 80),Z2879,Z2879⟩,Z4208⟩,⟨⟨(R u26 Z1255 26),Z5271,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2203 u110 110),(R (R Z6767 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3246,Z7601,Z3246,Z3246⟩,(R Z4402 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u26 Z1330 26) u58 58),(R Z5317 u86 86),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R u107 Z2237 107),Z6820,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,Z7652,Z3359,Z3359⟩⟩,⟨⟨(R u43 Z531 43),(R Z4768 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1515,(R Z5495 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2510 113),Z7193,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3691,Z7837,Z3691,Z3691⟩⟩,⟨⟨Z941,(R Z4889 u72 72),Z941,Z941⟩,⟨Z1656,Z5710,Z1656,Z1656⟩,⟨(R u62 Z2752 62),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,(R (R Z3995 u72 72) u87 87)⟩,⟨⟨Z1110,Z5028,Z1110,Z1110⟩,⟨Z2020,(R (R Z6258 u16 16) u80 80),Z2020,Z2020⟩,⟨(R (R Z2997 u90 90) u126 126),Z7435,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4276⟩⟩,⟨⟨⟨Z165,Z4564,Z165,Z165⟩,⟨Z1412,Z5362,Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3465,Z7682,Z3465,Z3465⟩⟩,⟨⟨(R Z590 u16 16),(R Z4798 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5537 u87 87),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2549 113),(R Z7256 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩,⟨⟨Z995,Z4936,Z995,Z995⟩,⟨Z1745,Z5746,Z1745,Z1745⟩,⟨Z2834,(R (R Z7362 u16 16) u80 80),Z2834,Z2834⟩,Z4054⟩,⟨⟨Z1166,(R Z5213 u86 86),Z1166,Z1166⟩,⟨Z2057,Z6336,Z2057,Z2057⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7485 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4330 u86 86)⟩⟩,⟨⟨⟨Z344,Z4617,Z344,Z344⟩,⟨(R u60 Z1433 60),(R (R Z5427 u86 86) u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),Z7098,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3578,(R Z7729 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4820 u72 72) u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1587,(R Z5568 u87 87),Z1587,Z1587⟩,⟨(R u113 Z2605 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3831⟩,⟨⟨Z1022,(R Z4968 u87 87),Z1022,Z1022⟩,⟨Z1850,Z5796,Z1850,Z1850⟩,⟨Z2859,(R (R Z7383 u16 16) u80 80),Z2859,Z2859⟩,Z4104⟩,⟨⟨Z1217,Z5249,Z1217,Z1217⟩,⟨(R u102 Z2089 102),(R Z6652 u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),Z7573,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,(R Z4377 u87 87)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1488,(R Z5463 u86 86),Z1488,Z1488⟩,⟨Z2435,(R Z7168 u58 58),Z2435,Z2435⟩,⟨Z3620,(R Z7775 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z775 u80 80),(R Z4855 u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1617,Z5666,Z1617,Z1617⟩,⟨(R Z2680 u124 124),(R (R Z7325 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3878⟩,⟨⟨Z1044,Z5002,Z1044,Z1044⟩,⟨Z1890,Z5865,Z1890,Z1890⟩,⟨Z2883,Z7406,Z2883,Z2883⟩,Z4214⟩,⟨⟨(R Z1301 u90 90),Z5278,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2213 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3263,Z7608,Z3263,Z3263⟩,(R Z4420 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4478,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1308 26),Z5293,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2224 43),Z6779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7628 u58 58),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4736 u72 72) u86 86),Z459,Z459⟩,⟨Z1496,(R Z5469 u86 86),Z1496,Z1496⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7177 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3641,Z7784,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5674,Z1625,Z1625⟩,⟨(R u113 Z2712 113),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3883⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),Z5008,(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z6228 u58 58),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨Z2890,Z7418,Z2890,Z2890⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4530,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1371,(R Z5323 u86 86),Z1371,Z1371⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,⟨Z3399,(R Z7658 u58 58),Z3399,Z3399⟩⟩,⟨⟨(R u107 Z551 107),(R Z4774 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1520 26),(R Z5521 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2516 113),Z7223,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3713,(R (R Z7848 u58 58) u64 64),Z3713,Z3713⟩⟩,⟨⟨Z982,(R Z4900 u72 72),Z982,Z982⟩,⟨Z1666,Z5718,Z1666,Z1666⟩,⟨Z2787,(R (R Z7346 u16 16) u80 80),Z2787,Z2787⟩,(R Z4010 u72 72)⟩,⟨⟨Z1152,Z5046,Z1152,Z1152⟩,⟨Z2032,(R (R Z6278 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7448,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩,Z4310⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4572,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1419,Z5378,Z1419,Z1419⟩,⟨(R u107 Z2277 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3500,Z7689,Z3500,Z3500⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4804 u72 72) u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1576,(R Z5545 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2554 113),(R (R Z7292 u58 58) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩,⟨⟨Z1001,(R (R Z4952 u86 86) u87 87),Z1001,Z1001⟩,⟨(R u102 Z1774 102),Z5757,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R Z2839 u87 87),(R (R Z7367 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4068 u87 87)⟩,⟨⟨Z1204,(R Z5221 u86 86),Z1204,Z1204⟩,⟨Z2068,Z6416,Z2068,Z2068⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7513,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩,(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),Z4656,(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5447 u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),Z7120,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3594,(R Z7746 u58 58),Z3594,Z3594⟩⟩,⟨⟨Z724,(R Z4839 u72 72),Z724,Z724⟩,⟨Z1592,(R Z5577 u87 87),Z1592,Z1592⟩,⟨Z2628,(R (R Z7310 u16 16) u80 80),Z2628,Z2628⟩,Z3861⟩,⟨⟨Z1029,(R Z4974 u87 87),Z1029,Z1029⟩,⟨Z1862,Z5803,Z1862,Z1862⟩,⟨Z2867,(R (R Z7388 u16 16) u80 80),Z2867,Z2867⟩,(R Z4193 u86 86)⟩,⟨⟨Z1245,Z5259,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6735,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3232 u64 64),Z7584,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4384 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1313 26),Z5299,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2228 107),Z6786,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3315 u124 124),(R Z7641 u58 58),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4741 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1501,(R Z5476 u86 86),Z1501,Z1501⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7184 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3658,(R (R Z7796 u58 58) u64 64),Z3658,Z3658⟩⟩,⟨⟨Z883,(R Z4870 u72 72),Z883,Z883⟩,⟨(R (R Z1648 u16 16) u64 64),Z5689,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3976 u72 72)⟩,⟨⟨Z1097,Z5015,Z1097,Z1097⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z6242 u16 16) u80 80),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R u113 Z2934 113),Z7424,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z5330 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2246 43),Z6874,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3436,Z7673,Z3436,Z3436⟩⟩,⟨⟨(R u107 Z558 107),(R Z4779 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5526 u87 87),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2521 113),Z7239,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3722⟩,⟨⟨(R Z988 u87 87),Z4926,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1675 u80 80),Z5724,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2807,(R (R Z7353 u16 16) u80 80),Z2807,Z2807⟩,(R Z4028 u72 72)⟩,⟨⟨Z1158,Z5197,Z1158,Z1158⟩,⟨Z2046,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2046,Z2046⟩,⟨(R u107 Z3041 107),Z7453,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4588,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1424 26),(R (R Z5419 u86 86) u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2306 45),Z7070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3563,Z7697,Z3563,Z3563⟩⟩,⟨⟨Z618,(R (R Z4809 u72 72) u86 86),Z618,Z618⟩,⟨Z1580,(R Z5552 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2558 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩,⟨⟨Z1005,(R Z4957 u86 86),Z1005,Z1005⟩,⟨(R u107 Z1815 107),Z5773,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2844,(R (R Z7373 u16 16) u80 80),Z2844,Z2844⟩,Z4080⟩,⟨⟨Z1210,(R Z5226 u87 87),Z1210,Z1210⟩,⟨(R u102 Z2077 102),Z6472,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u109 Z3145 109),(R Z7530 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4352 u86 86)⟩⟩,⟨⟨⟨Z372,Z4676,Z372,Z372⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5453 u86 86),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7140,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3613,Z7763,Z3613,Z3613⟩⟩,⟨⟨(R Z749 u16 16),(R Z4845 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1602,Z5654,Z1602,Z1602⟩,⟨(R u60 Z2648 60),(R (R (R Z7318 u16 16) u58 58) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3866⟩,⟨⟨Z1034,Z4992,Z1034,Z1034⟩,⟨Z1881,Z5839,Z1881,Z1881⟩,⟨Z2874,(R (R Z7392 u16 16) u80 80),Z2874,Z2874⟩,(R Z4198 u87 87)⟩,⟨⟨(R (R Z1252 u72 72) u87 87),Z5267,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2176 u58 58),(R (R Z6764 u16 16) u80 80),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3239,Z7597,Z3239,Z3239⟩,(R Z4396 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1321 26),(R (R Z5313 u86 86) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2233 107),Z6811,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3335,Z7648,Z3335,Z3335⟩⟩,⟨⟨Z512,(R Z4746 u72 72),Z512,Z512⟩,⟨Z1507,(R Z5489 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2507 113),Z7190,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3684,(R Z7829 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4883 u72 72),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1652,Z5698,Z1652,Z1652⟩,⟨Z2734,(R (R Z7338 u16 16) u80 80),Z2734,Z2734⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨Z1104,Z5023,Z1104,Z1104⟩,⟨Z2006,(R (R Z6250 u16 16) u80 80),Z2006,Z2006⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7432 u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨Z160,Z4552,Z160,Z160⟩,⟨Z1408,(R Z5339 u87 87),Z1408,Z1408⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7053 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3462,(R Z7677 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4785 u72 72) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 Z1534 62),(R Z5532 u87 87),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2528 49),Z7248,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩,⟨⟨Z992,Z4931,Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5739,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2818,(R (R Z7359 u16 16) u80 80),Z2818,Z2818⟩,(R Z4036 u72 72)⟩,⟨⟨Z1162,(R Z5210 u86 86),Z1162,Z1162⟩,⟨Z2054,Z6314,Z2054,Z2054⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z7459 u58 58),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,(R Z4327 u86 86)⟩⟩,⟨⟨⟨Z310,Z4604,Z310,Z310⟩,⟨(R u60 (R u26 Z1429 26) 60),(R (R Z5424 u86 86) u87 87),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u45 Z2310 45),Z7086,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4816 u72 72) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R Z5558 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2588 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3828⟩,⟨⟨Z1018,(R Z4962 u86 86),Z1018,Z1018⟩,⟨Z1833,Z5779,Z1833,Z1833⟩,⟨Z2852,(R (R Z7379 u16 16) u80 80),Z2852,Z2852⟩,Z4096⟩,⟨⟨Z1214,(R Z5234 u87 87),Z1214,Z1214⟩,⟨Z2083,(R Z6564 u58 58),Z2083,Z2083⟩,⟨(R Z3153 u126 126),Z7568,(R Z3153 u126 126),(R Z3153 u126 126)⟩,(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z4694,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1471,(R Z5458 u86 86),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7150 u58 58),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3617,Z7771,Z3617,Z3617⟩⟩,⟨⟨(R Z772 u80 80),(R Z4852 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1610,Z5662,Z1610,Z1610⟩,⟨(R Z2675 u124 124),(R (R Z7322 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3875⟩,⟨⟨Z1038,Z4997,Z1038,Z1038⟩,⟨Z1887,Z5853,Z1887,Z1887⟩,⟨Z2880,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z2880,Z2880⟩,Z4209⟩,⟨⟨Z1270,Z5272,Z1270,Z1270⟩,⟨(R Z2204 u110 110),(R (R Z6769 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3260,Z7602,Z3260,Z3260⟩,(R Z4404 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4514,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z5318 u86 86),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u107 Z2238 107),Z6823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4769 u72 72) u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1516,(R Z5498 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2511 113),Z7198,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,Z7843,Z3707,Z3707⟩⟩,⟨⟨Z958,(R Z4890 u72 72),Z958,Z958⟩,⟨Z1658,Z5711,Z1658,Z1658⟩,⟨(R Z2757 u38 38),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨Z1113,Z5038,Z1113,Z1113⟩,⟨Z2021,(R (R Z6260 u16 16) u80 80),Z2021,Z2021⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7440,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,Z4278⟩⟩,⟨⟨⟨Z175,Z4566,Z175,Z175⟩,⟨Z1413,Z5363,Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R Z7058 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3467,(R Z7683 u58 58),Z3467,Z3467⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4799 u72 72) u86 86) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R Z5538 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2550 113),Z7257,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩,⟨⟨Z996,(R Z4937 u86 86),Z996,Z996⟩,⟨(R Z1752 u38 38),Z5749,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨(R Z2835 u87 87),(R (R Z7363 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z4056⟩,⟨⟨Z1167,(R Z5215 u86 86),Z1167,Z1167⟩,⟨Z2058,(R Z6342 u58 58),Z2058,Z2058⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7488 u58 58) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,(R Z4331 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),Z4618,(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨Z1444,(R (R Z5430 u86 86) u87 87),Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z7105 u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3579,(R (R Z7732 u58 58) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4821 u72 72) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1588,(R Z5571 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2612 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3854⟩,⟨⟨Z1023,(R Z4969 u87 87),Z1023,Z1023⟩,⟨Z1853,Z5797,Z1853,Z1853⟩,⟨(R Z2862 u64 64),(R (R Z7384 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4106⟩,⟨⟨Z1218,Z5252,Z1218,Z1218⟩,⟨Z2092,(R Z6688 u64 64),Z2092,Z2092⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7576 u58 58),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩,(R Z4378 u87 87)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4718,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,(R Z5464 u86 86),Z1489,Z1489⟩,⟨(R Z2456 u64 64),(R (R Z7172 u58 58) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3632,Z7776,Z3632,Z3632⟩⟩,⟨⟨Z776,(R Z4858 u72 72),Z776,Z776⟩,⟨(R Z1620 u87 87),Z5667,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2682 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3879⟩,⟨⟨Z1045,Z5003,Z1045,Z1045⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6028 u64 64),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2884,Z7412,Z2884,Z2884⟩,Z4216⟩,⟨⟨(R Z1302 u90 90),Z5279,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2214 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3298,(R Z7617 u64 64),Z3298,Z3298⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1309 26),Z5294,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),Z6781,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7629 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z474,(R (R Z4737 u72 72) u87 87),Z474,Z474⟩,⟨Z1497,(R Z5472 u86 86),Z1497,Z1497⟩,⟨(R Z2482 u110 110),(R (R Z7178 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3652,(R Z7792 u58 58),Z3652,Z3652⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1626,Z5675,Z1626,Z1626⟩,⟨(R u113 Z2713 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3884⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z5011,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R Z6232 u64 64),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u113 Z2921 113),(R Z7421 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,(R Z5326 u86 86),Z1381,Z1381⟩,⟨(R u43 Z2243 43),Z6850,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3432,(R Z7659 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z554 107),(R Z4775 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1521,(R Z5522 u87 87),Z1521,Z1521⟩,⟨(R u113 Z2517 113),Z7234,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3715,(R (R Z7851 u58 58) u64 64),Z3715,Z3715⟩⟩,⟨⟨(R Z983 u87 87),(R Z4922 u86 86),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1669,Z5719,Z1669,Z1669⟩,⟨Z2795,(R (R Z7349 u16 16) u80 80),Z2795,Z2795⟩,(R Z4012 u72 72)⟩,⟨⟨Z1154,Z5047,Z1154,Z1154⟩,⟨Z2035,(R (R Z6280 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7449,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩,(R (R Z4313 u86 86) u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4574,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u60 Z1420 60),Z5381,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3506,Z7693,Z3506,Z3506⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4806 u72 72) u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1577,(R Z5546 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2555 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩,⟨⟨Z1002,(R Z4954 u86 86),Z1002,Z1002⟩,⟨(R Z1781 u66 66),Z5760,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2840,(R (R (R Z7368 u16 16) u58 58) u80 80),Z2840,Z2840⟩,Z4074⟩,⟨⟨Z1205,(R Z5223 u87 87),Z1205,Z1205⟩,⟨Z2069,Z6458,Z2069,Z2069⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7520 u58 58),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩,(R Z4346 u86 86)⟩⟩,⟨⟨⟨Z359,Z4660,Z359,Z359⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5448 u86 86),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7128,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3595,(R Z7747 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z746 u16 16),(R Z4840 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1598,(R Z5580 u87 87),Z1598,Z1598⟩,⟨(R u60 Z2636 60),(R (R Z7311 u16 16) u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3862⟩,⟨⟨Z1031,(R Z4975 u87 87),Z1031,Z1031⟩,⟨Z1867,Z5806,Z1867,Z1867⟩,⟨Z2868,(R (R Z7389 u16 16) u80 80),Z2868,Z2868⟩,(R Z4194 u86 86)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5262,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6736,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3234 u64 64),Z7588,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4385 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4492,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u26 Z1315 26),Z5302,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),Z6788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7643,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4742 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1504,(R Z5477 u86 86),Z1504,Z1504⟩,⟨(R Z2486 u80 80),(R (R (R Z7186 u16 16) u58 58) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3680,(R Z7806 u58 58),Z3680,Z3680⟩⟩,⟨⟨(R u26 Z894 26),(R Z4871 u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5693,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2720 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3982 u72 72)⟩,⟨⟨Z1099,Z5017,Z1099,Z1099⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R Z6244 u16 16) u80 80),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R u113 Z2937 113),Z7425,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4250⟩⟩,⟨⟨⟨Z141,Z4549,Z141,Z141⟩,⟨Z1394,(R Z5331 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2247 43),(R Z6876 u58 58),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩,⟨⟨Z565,(R Z4780 u72 72),Z565,Z565⟩,⟨(R u62 Z1528 62),(R Z5527 u87 87),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2523 49),Z7244,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3756⟩,⟨⟨Z989,Z4927,Z989,Z989⟩,⟨(R Z1676 u80 80),Z5732,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2810,(R (R Z7354 u16 16) u80 80),Z2810,Z2810⟩,(R Z4030 u72 72)⟩,⟨⟨Z1159,Z5198,Z1159,Z1159⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨(R u107 Z3044 107),Z7455,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4324 u86 86)⟩⟩,⟨⟨⟨Z300,Z4594,Z300,Z300⟩,⟨(R u26 Z1425 26),(R (R Z5420 u86 86) u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2307 45),Z7072,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4812 u72 72) u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,(R Z5553 u87 87),Z1581,Z1581⟩,⟨Z2574,(R (R Z7297 u16 16) u80 80),Z2574,Z2574⟩,Z3810⟩,⟨⟨Z1007,(R Z4959 u86 86),Z1007,Z1007⟩,⟨(R u107 Z1819 107),Z5774,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2846,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2846,Z2846⟩,Z4082⟩,⟨⟨Z1211,(R Z5228 u87 87),Z1211,Z1211⟩,⟨(R u102 Z2078 102),Z6478,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u109 Z3147 109),Z7531,(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4354 u86 86)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),Z4680,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1466,(R Z5454 u86 86),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7141,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3614,(R Z7764 u58 58),Z3614,Z3614⟩⟩,⟨⟨Z750,(R Z4848 u72 72),Z750,Z750⟩,⟨Z1604,Z5657,Z1604,Z1604⟩,⟨Z2651,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2651,Z2651⟩,Z3868⟩,⟨⟨Z1035,Z4993,Z1035,Z1035⟩,⟨Z1884,Z5842,Z1884,Z1884⟩,⟨Z2875,(R (R (R Z7393 u16 16) u58 58) u80 80),Z2875,Z2875⟩,(R Z4200 u87 87)⟩,⟨⟨(R (R Z1253 u72 72) u86 86),Z5268,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2178 u58 58),(R (R Z6765 u16 16) u80 80),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3241,Z7599,Z3241,Z3241⟩,(R Z4398 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1324 26),(R Z5315 u86 86),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2234 107),(R Z6817 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3337,(R Z7650 u58 58),Z3337,Z3337⟩⟩,⟨⟨(R u43 Z519 43),(R Z4747 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1513,(R Z5493 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2508 113),Z7191,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3686,Z7833,Z3686,Z3686⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4885 u72 72),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1653,Z5704,Z1653,Z1653⟩,⟨(R u62 Z2743 62),(R (R Z7339 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨Z1106,Z5024,Z1106,Z1106⟩,⟨Z2017,(R (R Z6252 u16 16) u80 80),Z2017,Z2017⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7433 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,Z4266⟩⟩,⟨⟨⟨Z161,Z4554,Z161,Z161⟩,⟨Z1409,Z5352,Z1409,Z1409⟩,⟨(R u43 Z2251 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩,⟨⟨(R Z588 u16 16),(R Z4789 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5533 u87 87),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u49 Z2529 49),Z7253,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩,⟨⟨Z993,Z4932,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2819,(R (R (R Z7360 u16 16) u58 58) u80 80),Z2819,Z2819⟩,(R Z4046 u72 72)⟩,⟨⟨Z1164,(R Z5211 u86 86),Z1164,Z1164⟩,⟨Z2055,Z6316,Z2055,Z2055⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7460 u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,(R Z4328 u86 86)⟩⟩,⟨⟨⟨Z320,Z4606,Z320,Z320⟩,⟨(R u60 Z1431 60),(R (R Z5425 u86 86) u87 87),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2311 45),Z7095,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3574,(R Z7710 u58 58),Z3574,Z3574⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4817 u72 72) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R Z5566 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2603 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3829⟩,⟨⟨Z1020,(R Z4965 u86 86),Z1020,Z1020⟩,⟨Z1837,Z5782,Z1837,Z1837⟩,⟨Z2853,(R (R (R Z7381 u16 16) u58 58) u80 80),Z2853,Z2853⟩,Z4100⟩,⟨⟨Z1215,Z5247,Z1215,Z1215⟩,⟨(R u102 Z2086 102),Z6586,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),Z7569,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4696,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1477,(R Z5459 u86 86),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7161 u58 58),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3618,Z7772,Z3618,Z3618⟩⟩,⟨⟨(R Z773 u80 80),(R Z4853 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1611,Z5663,Z1611,Z1611⟩,⟨(R Z2676 u124 124),(R (R Z7323 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3876⟩,⟨⟨Z1041,Z4998,Z1041,Z1041⟩,⟨Z1888,Z5856,Z1888,Z1888⟩,⟨Z2881,Z7399,Z2881,Z2881⟩,Z4210⟩,⟨⟨Z1292,Z5273,Z1292,Z1292⟩,⟨(R Z2206 u110 110),(R (R Z6770 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3261,(R Z7603 u58 58),Z3261,Z3261⟩,(R Z4408 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4516,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R Z5320 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z6824,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3394,Z7655,Z3394,Z3394⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4770 u72 72) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1517,(R Z5499 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2512 113),(R Z7200 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R Z7844 u58 58),Z3708,Z3708⟩⟩,⟨⟨Z959,(R Z4893 u72 72),Z959,Z959⟩,⟨Z1660,Z5712,Z1660,Z1660⟩,⟨(R u102 Z2763 102),(R (R Z7343 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1119 u6 6),Z5041,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2022,(R (R Z6264 u16 16) u80 80),Z2022,Z2022⟩,⟨Z2999,(R Z7442 u58 58),Z2999,Z2999⟩,Z4288⟩⟩,⟨⟨⟨Z176,Z4568,Z176,Z176⟩,⟨(R u26 Z1414 26),Z5364,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2272 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3495,(R Z7684 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z599,(R (R Z4801 u72 72) u86 86),Z599,Z599⟩,⟨Z1573,(R Z5541 u87 87),Z1573,Z1573⟩,⟨(R u113 Z2551 113),(R Z7263 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩,⟨⟨Z998,Z4942,Z998,Z998⟩,⟨(R Z1754 u38 38),Z5754,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2836 u87 87),(R (R Z7364 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4062 u86 86)⟩,⟨⟨Z1201,(R Z5216 u86 86),Z1201,Z1201⟩,⟨Z2059,(R Z6344 u58 58),Z2059,Z2059⟩,⟨Z3105,Z7492,Z3105,Z3105⟩,(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4619,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1445,(R Z5443 u86 86),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z7108,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4822 u72 72) u87 87),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1589,(R Z5572 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2614 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3858⟩,⟨⟨Z1026,(R Z4970 u87 87),Z1026,Z1026⟩,⟨Z1856,Z5798,Z1856,Z1856⟩,⟨(R Z2864 u64 64),(R (R Z7385 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4108⟩,⟨⟨Z1219,Z5253,Z1219,Z1219⟩,⟨(R Z2100 u72 72),(R Z6694 u58 58),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u62 (R Z3183 u58 58) 62),(R Z7577 u64 64),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩,(R Z4379 u87 87)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5466 u86 86),Z1490,Z1490⟩,⟨(R Z2457 u16 16),(R (R Z7173 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3633,Z7777,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,Z5668,Z1621,Z1621⟩,⟨(R u49 Z2688 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3880⟩,⟨⟨Z1065,Z5005,Z1065,Z1065⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6122,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2885,Z7413,Z2885,Z2885⟩,Z4220⟩,⟨⟨(R Z1304 u90 90),Z5280,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2221 43),(R (R Z6776 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3299,Z7619,Z3299,Z3299⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4480,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1310 26),Z5297,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),Z6783,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7632 u58 58) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4739 u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1499,(R Z5474 u86 86),Z1499,Z1499⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7179 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3654,(R Z7793 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4867 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1646 u16 16),Z5676,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2714 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3885⟩,⟨⟨(R (R Z1094 u69 69) u87 87),Z5012,(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨(R u102 Z1981 102),(R (R Z6234 u16 16) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2924 113),(R Z7422 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4534,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z5328 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2244 43),Z6851,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3433,(R Z7666 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z556 107),(R Z4777 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u62 Z1523 62),(R Z5523 u87 87),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2518 113),(R Z7236 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3716,(R (R Z7852 u58 58) u64 64),Z3716,Z3716⟩⟩,⟨⟨(R Z985 u87 87),(R Z4923 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1672 u80 80),Z5720,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2796,(R (R (R Z7351 u16 16) u58 58) u80 80),Z2796,Z2796⟩,(R Z4016 u72 72)⟩,⟨⟨Z1156,Z5053,Z1156,Z1156⟩,⟨Z2043,(R (R (R Z6286 u16 16) u58 58) u80 80),Z2043,Z2043⟩,⟨(R u43 Z3018 43),(R Z7451 u58 58),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R (R Z4315 u86 86) u87 87)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4576,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u60 Z1422 60),Z5384,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2300 45),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3521,(R Z7695 u58 58),Z3521,Z3521⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4807 u72 72) u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1578,(R Z5547 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2556 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩,⟨⟨Z1003,(R Z4955 u86 86),Z1003,Z1003⟩,⟨(R u43 Z1789 43),Z5769,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2841,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2841,Z2841⟩,Z4076⟩,⟨⟨Z1207,(R Z5224 u87 87),Z1207,Z1207⟩,⟨(R Z2070 u38 38),Z6460,(R Z2070 u38 38),(R Z2070 u38 38)⟩,⟨(R u45 Z3121 45),Z7522,(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z360,Z4672,Z360,Z360⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5449 u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7137,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3596,Z7759,Z3596,Z3596⟩⟩,⟨⟨(R Z747 u16 16),(R Z4843 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1599,(R Z5583 u87 87),Z1599,Z1599⟩,⟨(R u60 Z2645 60),(R (R Z7312 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3863⟩,⟨⟨Z1032,(R Z4978 u87 87),Z1032,Z1032⟩,⟨Z1870,Z5810,Z1870,Z1870⟩,⟨Z2870,(R (R (R Z7390 u16 16) u58 58) u80 80),Z2870,Z2870⟩,(R Z4195 u86 86)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),Z5263,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6738,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3235 u64 64),Z7593,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4387 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4494,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1318 26),Z5303,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2230 107),Z6794,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z498 78),(R Z4744 u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1505,(R Z5480 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2505 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3682,(R (R Z7817 u58 58) u64 64),Z3682,Z3682⟩⟩,⟨⟨Z906,(R Z4872 u72 72),Z906,Z906⟩,⟨(R (R Z1650 u16 16) u64 64),Z5694,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2725 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z3984 u72 72)⟩,⟨⟨Z1100,Z5020,Z1100,Z1100⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z6246 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2942,Z7428,Z2942,Z2942⟩,Z4252⟩⟩,⟨⟨⟨Z158,Z4550,Z158,Z158⟩,⟨Z1395,(R Z5333 u87 87),Z1395,Z1395⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6880 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3439,Z7675,Z3439,Z3439⟩⟩,⟨⟨Z579,(R Z4783 u72 72),Z579,Z579⟩,⟨(R u26 Z1530 26),(R Z5528 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2525 49),(R Z7246 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩,⟨⟨Z990,Z4928,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5734,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2815,(R (R Z7356 u16 16) u80 80),Z2815,Z2815⟩,(R Z4032 u72 72)⟩,⟨⟨Z1160,Z5207,Z1160,Z1160⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨(R u107 Z3045 107),Z7456,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4325 u86 86)⟩⟩,⟨⟨⟨Z308,Z4598,Z308,Z308⟩,⟨(R u60 (R u26 Z1426 26) 60),(R (R Z5421 u86 86) u87 87),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u45 Z2308 45),Z7073,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3569,(R Z7703 u58 58),Z3569,Z3569⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4814 u72 72) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1582,(R Z5554 u87 87),Z1582,Z1582⟩,⟨(R u49 Z2576 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩,⟨⟨Z1008,(R Z4960 u86 86),Z1008,Z1008⟩,⟨(R u107 Z1827 107),Z5775,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2847,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2847,Z2847⟩,Z4084⟩,⟨⟨Z1212,(R Z5230 u87 87),Z1212,Z1212⟩,⟨Z2080,Z6480,Z2080,Z2080⟩,⟨(R u109 Z3150 109),(R Z7538 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4356 u86 86)⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u16 16),Z4690,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1467,(R Z5455 u86 86),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7142,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3615,(R Z7765 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z764,(R Z4849 u72 72),Z764,Z764⟩,⟨Z1605,Z5658,Z1605,Z1605⟩,⟨Z2661,(R (R Z7320 u16 16) u80 80),Z2661,Z2661⟩,Z3873⟩,⟨⟨Z1036,Z4995,Z1036,Z1036⟩,⟨Z1885,Z5846,Z1885,Z1885⟩,⟨Z2877,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2877,Z2877⟩,Z4206⟩,⟨⟨Z1254,Z5270,Z1254,Z1254⟩,⟨(R Z2202 u110 110),(R (R Z6766 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3244,Z7600,Z3244,Z3244⟩,(R Z4400 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u26 Z1329 26) u58 58),(R Z5316 u86 86),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u107 Z2236 107),Z6819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3339,(R Z7651 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u43 Z522 43),(R Z4750 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1514,(R Z5494 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2509 113),Z7192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,Z7834,Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z4888 u72 72),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1655,Z5708,Z1655,Z1655⟩,⟨(R u62 Z2749 62),(R (R Z7340 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R (R Z3993 u72 72) u87 87)⟩,⟨⟨Z1108,Z5025,Z1108,Z1108⟩,⟨Z2018,(R (R Z6255 u16 16) u80 80),Z2018,Z2018⟩,⟨(R (R Z2996 u90 90) u124 124),Z7434,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4270⟩⟩,⟨⟨⟨Z164,Z4556,Z164,Z164⟩,⟨Z1411,Z5358,Z1411,Z1411⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7055 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3464,Z7679,Z3464,Z3464⟩⟩,⟨⟨Z589,(R Z4793 u72 72),Z589,Z589⟩,⟨(R u78 Z1548 78),(R Z5535 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2532 49),(R Z7255 u58 58),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩,⟨⟨Z994,Z4933,Z994,Z994⟩,⟨Z1731,Z5743,Z1731,Z1731⟩,⟨Z2821,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2821,Z2821⟩,(R Z4048 u72 72)⟩,⟨⟨Z1165,(R Z5212 u86 86),Z1165,Z1165⟩,⟨Z2056,Z6334,Z2056,Z2056⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7484 u58 58),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,(R Z4329 u86 86)⟩⟩,⟨⟨⟨Z323,Z4608,Z323,Z323⟩,⟨(R u60 Z1432 60),(R (R Z5426 u86 86) u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z7097,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3575,(R Z7728 u58 58),Z3575,Z3575⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4819 u72 72) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1586,(R Z5567 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2604 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩,⟨⟨Z1021,(R Z4967 u87 87),Z1021,Z1021⟩,⟨Z1849,Z5785,Z1849,Z1849⟩,⟨Z2856,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2856,Z2856⟩,Z4102⟩,⟨⟨Z1216,Z5248,Z1216,Z1216⟩,⟨(R u102 Z2087 102),Z6588,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7572,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),Z4706,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1487,(R Z5460 u86 86),Z1487,Z1487⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7165 u58 58),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3619,(R Z7774 u58 58),Z3619,Z3619⟩⟩,⟨⟨(R Z774 u80 80),(R Z4854 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1614,Z5665,Z1614,Z1614⟩,⟨(R Z2679 u124 124),(R (R Z7324 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3877⟩,⟨⟨Z1042,Z5001,Z1042,Z1042⟩,⟨Z1889,Z5859,Z1889,Z1889⟩,⟨Z2882,Z7401,Z2882,Z2882⟩,Z4212⟩,⟨⟨Z1293,Z5276,Z1293,Z1293⟩,⟨(R u43 Z2212 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3262,(R Z7604 u64 64),Z3262,Z3262⟩,(R Z4418 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1361,(R Z5321 u86 86),Z1361,Z1361⟩,⟨(R u107 Z2240 107),(R Z6828 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3395,Z7656,Z3395,Z3395⟩⟩,⟨⟨(R u107 Z547 107),(R Z4772 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,(R Z5502 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2513 113),(R Z7201 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,(R Z7845 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z960,(R Z4894 u72 72),Z960,Z960⟩,⟨Z1662,Z5713,Z1662,Z1662⟩,⟨(R u102 Z2772 102),(R (R Z7344 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩,(R Z4004 u72 72)⟩,⟨⟨Z1149,Z5042,Z1149,Z1149⟩,⟨Z2026,(R (R Z6270 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7443 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩,Z4294⟩⟩,⟨⟨⟨Z177,Z4569,Z177,Z177⟩,⟨(R u26 Z1416 26),Z5372,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2273 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3496,(R (R Z7687 u58 58) u64 64),Z3496,Z3496⟩⟩,⟨⟨Z605,(R (R Z4802 u72 72) u86 86),Z605,Z605⟩,⟨Z1574,(R Z5542 u87 87),Z1574,Z1574⟩,⟨(R u113 Z2552 113),(R Z7264 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩,⟨⟨Z999,Z4946,Z999,Z999⟩,⟨(R Z1756 u38 38),Z5755,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2837 u87 87),(R (R Z7365 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4064 u86 86)⟩,⟨⟨Z1202,(R Z5217 u86 86),Z1202,Z1202⟩,⟨Z2066,(R Z6348 u64 64),Z2066,Z2066⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7502,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩,(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),Z4620,(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨Z1447,(R Z5444 u86 86),Z1447,Z1447⟩,⟨(R u109 Z2327 109),Z7109,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3591,(R Z7739 u58 58),Z3591,Z3591⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4825 u72 72) u87 87),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1590,(R Z5573 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2616 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3859⟩,⟨⟨Z1027,(R Z4972 u87 87),Z1027,Z1027⟩,⟨Z1858,Z5801,Z1858,Z1858⟩,⟨(R Z2865 u64 64),(R (R (R Z7386 u16 16) u58 58) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4118⟩,⟨⟨Z1220,Z5254,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6732 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z7579,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,(R Z4380 u87 87)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4734 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R Z5467 u86 86),Z1493,Z1493⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7175 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3635,Z7782,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4861 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1622 u87 87),Z5671,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2694 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3881⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),Z5006,(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z6170 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2886,Z7414,Z2886,Z2886⟩,Z4228⟩,⟨⟨(R Z1305 u90 90),Z5281,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2222 43),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3300,(R Z7622 u64 64),Z3300,Z3300⟩,Z4476⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27966 ok27966)
