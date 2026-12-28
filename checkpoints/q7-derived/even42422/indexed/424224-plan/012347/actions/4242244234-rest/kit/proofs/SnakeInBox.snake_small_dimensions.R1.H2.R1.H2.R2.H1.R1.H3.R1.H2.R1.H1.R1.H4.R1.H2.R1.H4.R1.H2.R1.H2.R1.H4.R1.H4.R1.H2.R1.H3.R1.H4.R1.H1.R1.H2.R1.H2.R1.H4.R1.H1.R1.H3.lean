import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25378 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17480559688768) (lf 3589) (lf 3589)) (node (lf 5588619561984091158) (lf 13216708067368) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23368217) (lf 15421648453716) (lf 23368217) (lf 23368217)) (node (lf 220441) (lf 8177090820087850) (lf 220441) (lf 220441))) (node (node (lf 14430743) (lf 7048439709847576) (lf 14430743) (lf 14430743)) (node (lf 8740697655) (lf 14594320924716) (lf 8740697655) (lf 8740697655)) (node (lf 62247653) (lf 32811105900) (lf 62247653) (lf 62247653)) (node (lf 207763) (lf 17623912863812) (lf 207763) (lf 207763))) (node (node (lf 8104935923207842) (lf 15413589088280) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 30654171842) (lf 14591914453038) (lf 30654171842) (lf 30654171842)) (node (lf 122479) (lf 8174475721856014) (lf 122479) (lf 122479)) (lf 16513104905752)) (node (node (lf 14911036943) (lf 7261196016713758) (lf 14911036943) (lf 14911036943)) (node (lf 15187877449) (lf 8952248670928954) (lf 15187877449) (lf 15187877449)) (node (lf 32946899156) (lf 8315765919867940) (lf 32946899156) (lf 32946899156)) (lf 34134096940))) (node (node (node (lf 43851399) (lf 51179596) (lf 43851399) (lf 43851399)) (node (lf 8668436978551958) (lf 16515252394024) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 63003) (lf 28362950676) (lf 63003) (lf 63003)) (node (lf 220469) (lf 17616928272432) (lf 220469) (lf 220469))) (node (node (lf 14955017) (lf 20432574488) (lf 14955017) (lf 14955017)) (node (lf 17062194735) (lf 31496236) (lf 17062194735) (lf 17062194735)) (node (lf 61197991) (lf 8314800089090056) (lf 61197991) (lf 61197991)) (lf 215409)) (node (node (lf 14105727525) (lf 16513107025944) (lf 14105727525) (lf 14105727525)) (node (lf 5912387943877872648) (lf 13218587115574) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8953355324476622) (lf 32792135700) (lf 8953355324476622) (lf 8953355324476622)) (lf 13425303909406)) (node (node (lf 32123997839) (lf 17475986561054) (lf 32123997839) (lf 32123997839)) (node (lf 63283913) (lf 17480549963840) (lf 63283913) (lf 63283913)) (node (lf 13237654827085880) (lf 8176265381054500) (lf 13237654827085880) (lf 13237654827085880)) (lf 17478143769646))) (node (node (node (lf 27022144137) (lf 17483252431956) (lf 27022144137) (lf 27022144137)) (node (lf 31748633) (lf 12530312829996) (lf 31748633) (lf 31748633)) (node (lf 130783) (lf 32807667748) (lf 130783) (lf 130783)) (node (lf 222127) (lf 16793100385330) (lf 222127) (lf 222127))) (node (node (lf 29838093454) (lf 7260508016634904) (lf 29838093454) (lf 29838093454)) (node (lf 25684696735) (lf 6556823522405422) (lf 25684696735) (lf 25684696735)) (node (lf 31332864681) (lf 8315624722817032) (lf 31332864681) (lf 31332864681)) (lf 213919)) (node (node (lf 24874666633) (lf 13215362734110) (lf 24874666633) (lf 24874666633)) (node (lf 20748875) (lf 7473267544726582) (lf 20748875) (lf 20748875)) (node (lf 12955628752379952) (lf 32798964756) (lf 12955628752379952) (lf 12955628752379952)) (lf 22591330344)) (node (node (lf 10703754299202600) (lf 12529507522600) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 32805070020) (lf 14595394672712) (lf 32805070020) (lf 32805070020)) (node (lf 51034773596) (lf 8174891259944998) (lf 51034773596) (lf 51034773596)) (lf 16517144830006))) (node (node (node (lf 90767) (lf 6414433812757528) (lf 90767) (lf 90767)) (node (lf 8471205403) (lf 15417615608876) (lf 8471205403) (lf 8471205403)) (node (lf 120551) (lf 15972897443896) (lf 120551) (lf 120551)) (node (lf 198993) (lf 8177093504442430) (lf 198993) (lf 198993))) (node (node (lf 91811) (lf 13214560583704) (lf 91811) (lf 91811)) (node (lf 25954185905) (lf 13217524908078) (lf 25954185905) (lf 25954185905)) (node (lf 62772907) (lf 8389841758244872) (lf 62772907) (lf 62772907)) (lf 21917358104)) (node (node (lf 16105367754402) (lf 7049402587835422) (lf 16105367754402) (lf 16105367754402)) (node (lf 6020685853485730830) (lf 7472855764734010) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34557239985) (lf 6485628801799204) (lf 34557239985) (lf 34557239985)) (lf 24470383660)) (node (node (lf 12806297306258) (lf 6556822717099048) (lf 12806297306258) (lf 12806297306258)) (node (lf 108183) (lf 17482429013068) (lf 108183) (lf 108183)) (node (lf 34560926433) (lf 34423786534) (lf 34560926433) (lf 34560926433)) (lf 16518895689786)))) (node (node (node (node (lf 83591) (lf 14595423774792) (lf 83591) (lf 83591)) (node (lf 24878343831) (lf 8457466018824232) (lf 24878343831) (lf 24878343831)) (node (lf 56994457) (lf 17483234340948) (lf 56994457) (lf 56994457)) (node (lf 218399) (lf 16799272327210) (lf 218399) (lf 218399))) (node (node (lf 40185479) (lf 8455814603886616) (lf 40185479) (lf 40185479)) (node (lf 8740695599) (lf 17480549957676) (lf 8740695599) (lf 8740695599)) (node (lf 64346853) (lf 67234015) (lf 64346853) (lf 64346853)) (node (lf 217441) (lf 16799282288720) (lf 217441) (lf 217441))) (node (node (lf 86569) (lf 7473263518194712) (lf 86569) (lf 86569)) (node (lf 54366919) (lf 16516059815982) (lf 54366919) (lf 54366919)) (node (lf 17074789935) (lf 16793090948110) (lf 17074789935) (lf 17074789935)) (lf 20432586264)) (node (node (lf 8468059663) (lf 13215377424414) (lf 8468059663) (lf 8468059663)) (node (lf 15192072781) (lf 13769685110848) (lf 15192072781) (lf 15192072781)) (node (lf 31780407) (lf 7331015810904100) (lf 31780407) (lf 31780407)) (lf 12805219316782))) (node (node (node (lf 6977933276680327) (lf 15420862808142) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14970409) (lf 8458428091505704) (lf 14970409) (lf 14970409)) (node (lf 25475669) (lf 64077332) (lf 25475669) (lf 25475669)) (node (lf 220471) (lf 16795515789360) (lf 220471) (lf 220471))) (node (node (lf 24736246920) (lf 6767377047903256) (lf 24736246920) (lf 24736246920)) (node (lf 25954186927) (lf 16520352668716) (lf 25954186927) (lf 25954186927)) (node (lf 60657319) (lf 6203875186985992) (lf 60657319) (lf 60657319)) (lf 203659)) (node (node (lf 7663276553) (lf 6133646834028574) (lf 7663276553) (lf 7663276553)) (node (lf 31327621829) (lf 8950049110786102) (lf 31327621829) (lf 31327621829)) (node (lf 8953355323415726) (lf 16240641856532) (lf 8953355323415726) (lf 8953355323415726)) (lf 26213914654)) (node (node (lf 8386960926004366) (lf 8951007962242078) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 58963) (lf 14182013508672) (lf 58963) (lf 58963)) (node (lf 65147) (lf 16795512643620) (lf 65147) (lf 65147)) (lf 13218609922102))) (node (node (node (lf 73231) (lf 30115950688) (lf 73231) (lf 73231)) (node (lf 25952612009) (lf 14179586563116) (lf 25952612009) (lf 25952612009)) (node (lf 34553049809) (lf 34403296806) (lf 34553049809) (lf 34553049809)) (node (lf 214345) (lf 34423792690) (lf 214345) (lf 214345))) (node (node (lf 17055257) (lf 12527377345560) (lf 17055257) (lf 17055257)) (node (lf 34275684015) (lf 7893829671742510) (lf 34275684015) (lf 34275684015)) (node (lf 16042568028328) (lf 7331012052807688) (lf 16042568028328) (lf 16042568028328)) (lf 221565)) (node (node (lf 8175442375036068) (lf 14589757511710) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 14649955909) (lf 8458842287417398) (lf 14649955909) (lf 14649955909)) (node (lf 34557255401) (lf 32811046932) (lf 34557255401) (lf 34557255401)) (lf 13424769657896)) (node (node (lf 32397157039) (lf 22568523816) (lf 32397157039) (lf 32397157039)) (node (lf 42567) (lf 7895482428857416) (lf 42567) (lf 42567)) (node (lf 13449173917031518) (lf 17616120341542) (lf 13449173917031518) (lf 13449173917031518)) (lf 13219146793018))) (node (node (node (lf 90761) (lf 10878098357272) (lf 90761) (lf 90761)) (node (lf 11056284949042202) (lf 13219120837676) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 124651) (lf 34418290744) (lf 124651) (lf 124651)) (node (lf 212309) (lf 16798740697150) (lf 212309) (lf 212309))) (node (node (lf 44124834) (lf 8457463871340568) (lf 44124834) (lf 44124834)) (node (lf 67470001) (lf 7472854154121262) (lf 67470001) (lf 67470001)) (node (lf 28628557) (lf 34423771144) (lf 28628557) (lf 28628557)) (lf 13424765463576)) (node (node (lf 14642600485) (lf 7893827524258846) (lf 14642600485) (lf 14642600485)) (node (lf 32132404879) (lf 14593515624506) (lf 32132404879) (lf 32132404879)) (node (lf 9023792653377712) (lf 8385584908751908) (lf 9023792653377712) (lf 9023792653377712)) (lf 25812566060)) (node (node (lf 8527424342803602) (lf 7893828866436136) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 102039) (lf 17483234322508) (lf 102039) (lf 102039)) (node (lf 34560663776) (lf 16791219232810) (lf 34560663776) (lf 34560663776)) (lf 17480968371258)))) (node (node (node (node (lf 26080781446) (lf 26894725192) (lf 26080781446) (lf 26080781446)) (node (lf 24878337687) (lf 7261747114709032) (lf 24878337687) (lf 24878337687)) (node (lf 15422343712920) (lf 17486992437360) (lf 15422343712920) (lf 15422343712920)) (node (lf 202021) (lf 6697286402335792) (lf 202021) (lf 202021))) (node (node (lf 41758343) (lf 12802238994456) (lf 41758343) (lf 41758343)) (node (lf 17062723119) (lf 15420031537196) (lf 17062723119) (lf 17062723119)) (node (lf 64342693) (lf 11700575676424) (lf 64342693) (lf 64342693)) (node (lf 202083) (lf 16799288580200) (lf 202083) (lf 202083))) (node (node (lf 14103629349) (lf 8951007156935704) (lf 14103629349) (lf 14103629349)) (node (lf 102985) (lf 12806270252086) (lf 102985) (lf 102985)) (node (lf 34288819943) (lf 8319473818849294) (lf 34288819943) (lf 34288819943)) (lf 11566791020574)) (node (node (lf 25682075307) (lf 7895064474849310) (lf 25682075307) (lf 25682075307)) (node (lf 30253883081) (lf 8458018995867712) (lf 30253883081) (lf 30253883081)) (node (lf 66973427) (lf 16792291405860) (lf 66973427) (lf 66973427)) (lf 26218108974))) (node (node (node (lf 9293627408781828) (lf 17482438736974) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 7664849433) (lf 14591109146664) (lf 7664849433) (lf 7664849433)) (node (lf 47701) (lf 15348108648484) (lf 47701) (lf 47701)) (node (lf 219451) (lf 17623907620912) (lf 219451) (lf 219451))) (node (node (lf 29039342216) (lf 7893276963134488) (lf 29039342216) (lf 29039342216)) (node (lf 25954184863) (lf 28485658668) (lf 25954184863) (lf 25954184863)) (node (lf 16270021161) (lf 17614501858312) (lf 16270021161) (lf 16270021161)) (lf 215971)) (node (node (lf 22726658697) (lf 7470652983365662) (lf 22726658697) (lf 22726658697)) (node (lf 31327621769) (lf 7895067696074806) (lf 31327621769) (lf 31327621769)) (node (lf 15195757137) (lf 32795287572) (lf 15195757137) (lf 15195757137)) (lf 15415081746462)) (node (node (lf 8737021485) (lf 8951420279105566) (lf 8737021485) (lf 8737021485)) (node (lf 108179) (lf 14594330372160) (lf 108179) (lf 108179)) (node (lf 66975467) (lf 16799270754340) (lf 66975467) (lf 66975467)) (lf 24470394934))) (node (node (node (lf 45948551) (lf 32263434352) (lf 45948551) (lf 45948551)) (node (lf 13219017609368) (lf 23385365548) (lf 13219017609368) (lf 13219017609368)) (node (lf 17622443339984) (lf 32795305520) (lf 17622443339984) (lf 17622443339984)) (node (lf 215373) (lf 8319479455993912) (lf 215373) (lf 215373))) (node (node (lf 38679904286) (lf 12802243720216) (lf 38679904286) (lf 38679904286)) (node (lf 8950050333482142) (lf 12805196510254) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 28628523) (lf 17616917786632) (lf 28628523) (lf 28628523)) (lf 215423)) (node (node (lf 7931189803) (lf 17475986544670) (lf 7931189803) (lf 7931189803)) (node (lf 11688645606021706) (lf 15417621921846) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32409232049) (lf 6485353923890212) (lf 32409232049) (lf 32409232049)) (lf 13770111881256)) (node (node (lf 63275697) (lf 16515252377640) (lf 63275697) (lf 63275697)) (node (lf 60951) (lf 14595404113992) (lf 60951) (lf 60951)) (node (lf 6885977045520137278) (lf 16792291930150) (lf 6885977045520137278) (lf 6885977045520137278)) (lf 26221254714))) (node (node (node (lf 27963497608) (lf 8455127409114136) (lf 27963497608) (lf 27963497608)) (node (lf 49112747) (lf 14593515615276) (lf 49112747) (lf 49112747)) (node (lf 124579) (lf 34415148094) (lf 124579) (lf 124579)) (node (lf 221525) (lf 16799546006590) (lf 221525) (lf 221525))) (node (node (lf 7394316839) (lf 7261744967225368) (lf 7394316839) (lf 7394316839)) (node (lf 101059) (lf 14591905011758) (lf 101059) (lf 101059)) (node (lf 28625485) (lf 6696319766251534) (lf 28625485) (lf 28625485)) (lf 13426107645976)) (node (node (lf 8468586027) (lf 7049677465744414) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252632206) (lf 17479744657466) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64349875) (lf 6486041118662692) (lf 64349875) (lf 64349875)) (lf 28496930860)) (node (node (lf 14961173) (lf 7049678807921704) (lf 14961173) (lf 14961173)) (node (lf 25473621) (lf 32243769420) (lf 25473621) (lf 25473621)) (node (lf 34556985536) (lf 16791487669290) (lf 34556985536) (lf 34556985536)) (lf 14594341644352)))) (node (node (node (node (lf 3936775) (lf 28505319500) (lf 3936775) (lf 3936775)) (node (lf 6697699689188502) (lf 8950596987555880) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47643) (lf 15349175054344) (lf 47643) (lf 47643)) (node (lf 212269) (lf 6697698719199280) (lf 212269) (lf 212269))) (node (node (lf 6565397) (lf 14176633772056) (lf 6565397) (lf 6565397)) (node (lf 17062196791) (lf 27669338156) (lf 17062196791) (lf 17062196791)) (node (lf 27577895) (lf 6203737748031496) (lf 27577895) (lf 27577895)) (node (lf 205711) (lf 34423822444) (lf 205711) (lf 205711))) (node (node (lf 14107824679) (lf 8951419473799192) (lf 14107824679) (lf 14107824679)) (node (lf 14112033289) (lf 8457055581008950) (lf 14112033289) (lf 14112033289)) (node (lf 32409231023) (lf 34423774222) (lf 32409231023) (lf 32409231023)) (lf 13423693290526)) (node (node (lf 32124526223) (lf 14589757528094) (lf 32124526223) (lf 32124526223)) (node (lf 59089615) (lf 14594320930880) (lf 59089615) (lf 59089615)) (node (lf 17487962426550) (lf 8386959298296868) (lf 17487962426550) (lf 17487962426550)) (lf 16516071088174))) (node (node (node (lf 27017941639) (lf 16521179750484) (lf 27017941639) (lf 27017941639)) (node (lf 17068569) (lf 8952246255009832) (lf 17068569) (lf 17068569)) (node (lf 65119) (lf 15972892200996) (lf 65119) (lf 65119)) (node (lf 215361) (lf 8316180115779634) (lf 215361) (lf 215361))) (node (node (lf 16530971) (lf 6556820569615384) (lf 16530971) (lf 16530971)) (node (lf 34276212383) (lf 17484844941356) (lf 34276212383) (lf 34276212383)) (node (lf 32407670441) (lf 8174474916549640) (lf 32407670441) (lf 32407670441)) (lf 199555)) (node (node (lf 31321313959) (lf 8948396622106654) (lf 31321313959) (lf 31321313959)) (node (lf 8177644761352328) (lf 15417615620150) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15194169905) (lf 34406425620) (lf 15194169905) (lf 15194169905)) (lf 21918969886)) (node (node (lf 8737020457) (lf 16513912332318) (lf 8737020457) (lf 8737020457)) (node (lf 11969020535546900) (lf 8952249476235328) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 17488499299514) (lf 6274522836128806) (lf 17488499299514) (lf 17488499299514)) (lf 14592999467062))) (node (node (node (lf 54353551) (lf 34142485624) (lf 54353551) (lf 54353551)) (node (lf 13219017609368) (lf 13768341875756) (lf 13219017609368) (lf 13219017609368)) (node (lf 120549) (lf 14525357653042) (lf 120549) (lf 120549)) (node (lf 213327) (lf 16799275997240) (lf 213327) (lf 213327))) (node (node (lf 22051) (lf 8457051554477080) (lf 22051) (lf 22051)) (node (lf 21998972989488) (lf 8949635720180782) (lf 21998972989488) (lf 21998972989488)) (node (lf 62248651) (lf 8317823746088968) (lf 62248651) (lf 62248651)) (lf 11222520970264)) (node (node (lf 25010198178) (lf 7259959066123294) (lf 25010198178) (lf 25010198178)) (node (lf 14918915655) (lf 13219123986490) (lf 14918915655) (lf 14918915655)) (node (lf 34557254321) (lf 8385310030842916) (lf 34557254321) (lf 34557254321)) (lf 26216558632)) (node (node (lf 25146779283) (lf 6767379195386920) (lf 25146779283) (lf 25146779283)) (node (lf 111303) (lf 16519549476936) (lf 111303) (lf 111303)) (node (lf 9024756340341950) (lf 17617730960422) (lf 9024756340341950) (lf 9024756340341950)) (lf 14594750326842))) (node (node (node (lf 22295061) (lf 6133646028722200) (lf 22295061) (lf 22295061)) (node (lf 17205419664554) (lf 17479744648236) (lf 17205419664554) (lf 17205419664554)) (node (lf 27576901) (lf 32810051176) (lf 27576901) (lf 27576901)) (node (lf 218455) (lf 16795521032260) (lf 218455) (lf 218455))) (node (node (lf 24607806119) (lf 13764327936024) (lf 24607806119) (lf 24607806119)) (node (lf 11428729413) (lf 17478134044718) (lf 11428729413) (lf 11428729413)) (node (lf 32274502884) (lf 8385169639098382) (lf 32274502884) (lf 32274502884)) (lf 14594741413912)) (node (node (lf 6589009423) (lf 12803060560926) (lf 6589009423) (lf 6589009423)) (node (lf 10892384841) (lf 14593525065786) (lf 10892384841) (lf 10892384841)) (node (lf 32946899156) (lf 8315628480913444) (lf 32946899156) (lf 32946899156)) (lf 32255041580)) (node (node (lf 93751) (lf 8457053701960744) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 14596209420366) (lf 25473609) (lf 25473609)) (node (lf 222127) (lf 16793098288170) (lf 222127) (lf 222127)) (lf 16518487007296))))) (node (node (node (node (node (lf 5639) (lf 17480969944128) (lf 5639) (lf 5639)) (node (lf 5588619561984085014) (lf 7261197358891048) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765017) (lf 8952252160589908) (lf 31765017) (lf 31765017)) (node (lf 210207) (lf 16795514216490) (lf 210207) (lf 210207))) (node (node (lf 14433815) (lf 11565293129752) (lf 14433815) (lf 14433815)) (node (lf 8740697647) (lf 15418957791276) (lf 8740697647) (lf 8740697647)) (node (lf 64344805) (lf 34421659731) (lf 64344805) (lf 64344805)) (node (lf 211297) (lf 34423801924) (lf 211297) (lf 211297))) (node (node (lf 8104385361822854) (lf 16513104910360) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 30657317570) (lf 8459665847402542) (lf 30657317570) (lf 30657317570)) (node (lf 17075330639) (lf 17615040304142) (lf 17075330639) (lf 17075330639)) (lf 16518886776856)) (node (node (lf 8468059687) (lf 7472302250819614) (lf 8468059687) (lf 8468059687)) (node (lf 15192072783) (lf 16517670428730) (lf 15192072783) (lf 15192072783)) (node (lf 64342228) (lf 16791486096420) (lf 64342228) (lf 64342228)) (lf 34142485548))) (node (node (node (lf 52240007) (lf 34134096972) (lf 52240007) (lf 52240007)) (node (lf 8668436843023510) (lf 22580074536) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6237280849675981850) (lf 29973563412) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 210231) (lf 8316592164207664) (lf 210231) (lf 210231))) (node (node (lf 23343625) (lf 17475181238296) (lf 23343625) (lf 23343625)) (node (lf 17062194719) (lf 34124372012) (lf 17062194719) (lf 17062194719)) (node (lf 62770887) (lf 8385168833792008) (lf 62770887) (lf 62770887)) (lf 216433)) (node (node (lf 7661177353) (lf 8953343619162136) (lf 7661177353) (lf 7661177353)) (node (lf 5912387943877871624) (lf 7894517940256822) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8953355324476590) (lf 34402748436) (lf 8953355324476590) (lf 8953355324476590)) (lf 13216058474526)) (node (node (lf 6697148857535630) (lf 7473264323501086) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 63292113) (lf 7473268886903872) (lf 63292113) (lf 63292113)) (node (lf 13237654827085880) (lf 8177090014781476) (lf 13237654827085880) (lf 13237654827085880)) (lf 17480965225518))) (node (node (node (lf 13766483841670) (lf 16522781974624) (lf 13766483841670) (lf 13766483841670)) (node (lf 16257413673) (lf 12805191785516) (lf 16257413673) (lf 16257413673)) (node (lf 114335) (lf 34418280484) (lf 114335) (lf 114335)) (node (lf 200005) (lf 16799274424370) (lf 200005) (lf 200005))) (node (node (lf 29846224534) (lf 7471614250740760) (lf 29846224534) (lf 29846224534)) (node (lf 34275686063) (lf 7049404735319086) (lf 34275686063) (lf 34275686063)) (node (lf 32407655081) (lf 16791210319880) (lf 32407655081) (lf 32407655081)) (lf 215421)) (node (node (lf 31321313957) (lf 13765120645150) (lf 31321313957) (lf 31321313957)) (node (lf 61710027) (lf 7895480012938294) (lf 61710027) (lf 61710027)) (node (lf 32409246441) (lf 32800540692) (lf 32409246441) (lf 32409246441)) (lf 26216519720)) (node (node (lf 25950510761) (lf 12804386478120) (lf 25950510761) (lf 25950510761)) (node (lf 45639) (lf 15420031539272) (lf 45639) (lf 45639)) (node (lf 51034773596) (lf 17615851905062) (lf 51034773596) (lf 51034773596)) (lf 16518894641206))) (node (node (node (lf 107151) (lf 6555171302161432) (lf 107151) (lf 107151)) (node (lf 11052161375425562) (lf 16517131430956) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 124647) (lf 16247775352888) (lf 124647) (lf 124647)) (node (lf 203089) (lf 8317830993846334) (lf 203089) (lf 203089))) (node (node (lf 84517) (lf 7261195211407384) (lf 84517) (lf 84517)) (node (lf 34544647865) (lf 8950048037044270) (lf 34544647865) (lf 34544647865)) (node (lf 65918635) (lf 17623360262152) (lf 65918635) (lf 65918635)) (lf 26212325400)) (node (node (lf 6588487205) (lf 12528171117598) (lf 6588487205) (lf 6588487205)) (node (lf 6020685853350202382) (lf 7895068232945722) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 9023792654438576) (lf 6696735035905060) (lf 9023792654438576) (lf 9023792654438576)) (lf 26220194860)) (node (node (lf 16655125669538) (lf 7049403930012712) (lf 16655125669538) (lf 16655125669538)) (node (lf 126687) (lf 15421642156108) (lf 126687) (lf 126687)) (node (lf 34560926401) (lf 6274935689863210) (lf 34560926401) (lf 34560926401)) (lf 25007288378)))) (node (node (node (node (lf 99975) (lf 15420057501768) (lf 99975) (lf 99975)) (node (lf 33200369331) (lf 13216719601704) (lf 33200369331) (lf 33200369331)) (node (lf 59093705) (lf 16522770702432) (lf 59093705) (lf 59093705)) (node (lf 203041) (lf 17623906048042) (lf 203041) (lf 203041))) (node (node (lf 48050839) (lf 11565304664088) (lf 48050839) (lf 48050839)) (node (lf 8740695583) (lf 26863505452) (lf 8740695583) (lf 8740695583)) (node (lf 62245573) (lf 7328125834763272) (lf 62245573) (lf 62245573)) (node (lf 218465) (lf 17623916009552) (lf 218465) (lf 218465))) (node (node (lf 6587436581) (lf 7895475986406424) (lf 6587436581) (lf 6587436581)) (node (lf 52792967) (lf 8953346571952174) (lf 52792967) (lf 52792967)) (node (lf 6597218146260130862) (lf 8176262428264462) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 26212364312)) (node (node (lf 14914706987) (lf 8950045889560606) (lf 14914706987) (lf 14914706987)) (node (lf 15192072777) (lf 7261750335934528) (lf 15192072777) (lf 15192072777)) (node (lf 31254071) (lf 8175440747327524) (lf 31254071) (lf 31254071)) (lf 13425308103726))) (node (node (node (lf 70153) (lf 16520374444110) (lf 70153) (lf 70153)) (node (lf 14970393) (lf 14178792283176) (lf 14970393) (lf 14970393)) (node (lf 25475661) (lf 67216916) (lf 25475661) (lf 25475661)) (node (lf 210235) (lf 16798737027120) (lf 210235) (lf 210235))) (node (node (lf 29031214216) (lf 7048852026711064) (lf 29031214216) (lf 29031214216)) (node (lf 25954186911) (lf 27680349228) (lf 25954186911) (lf 25954186911)) (node (lf 119401) (lf 7329775102217224) (lf 119401) (lf 119401)) (lf 211321)) (node (node (lf 14107828777) (lf 6555859302240286) (lf 14107828777) (lf 14107828777)) (node (lf 28104297097) (lf 13768342933558) (lf 28104297097) (lf 28104297097)) (node (lf 8953285932850350) (lf 32793711636) (lf 8953285932850350) (lf 8953285932850350)) (lf 14182426123294)) (node (node (lf 8386960926002318) (lf 7895889108576286) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 109267) (lf 8951012525644864) (lf 109267) (lf 109267)) (node (lf 63035) (lf 8319476771639332) (lf 63035) (lf 63035)) (lf 13426115510326))) (node (node (node (lf 10615537167) (lf 17484854656096) (lf 10615537167) (lf 10615537167)) (node (lf 25952611993) (lf 14591904996396) (lf 25952611993) (lf 25952611993)) (node (lf 30257295568) (lf 32807670826) (lf 30257295568) (lf 30257295568)) (node (lf 216393) (lf 8316593237949496) (lf 216393) (lf 216393))) (node (node (lf 25443865) (lf 8949357889481752) (lf 25443865) (lf 25443865)) (node (lf 34275683999) (lf 8456779629358126) (lf 34275683999) (lf 34275683999)) (node (lf 16524007542952) (lf 8316174478635016) (lf 16524007542952) (lf 16524007542952)) (lf 210303)) (node (node (lf 8174891678910600) (lf 15414394378270) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14651005509) (lf 14592988194870) (lf 14651005509) (lf 14651005509)) (node (lf 32409244337) (lf 34421659668) (lf 32409244337) (lf 32409244337)) (lf 13425306530856)) (node (node (lf 63267503) (lf 14178781255720) (lf 63267503) (lf 63267503)) (node (lf 61011) (lf 8458432386473032) (lf 61011) (lf 61011)) (node (lf 13449173917023294) (lf 6697697377021990) (lf 13449173917023294) (lf 13449173917023294)) (lf 13426116558906))) (node (node (node (lf 107145) (lf 7258858749180952) (lf 107145) (lf 107145)) (node (lf 50165427) (lf 13768878748716) (lf 50165427) (lf 50165427)) (node (lf 120515) (lf 16243326232126) (lf 120515) (lf 120515)) (node (lf 214357) (lf 17623374417982) (lf 214357) (lf 214357))) (node (node (lf 30645766818) (lf 13214572118040) (lf 30645766818) (lf 30645766818)) (node (lf 34544644785) (lf 7895066622332974) (lf 34544644785) (lf 34544644785)) (node (lf 29678157) (lf 5851894829828110) (lf 29678157) (lf 29678157)) (lf 12803740038168)) (node (node (lf 20622297289764) (lf 8456777481874462) (lf 20622297289764) (lf 20622297289764)) (node (lf 32132402831) (lf 15418152491066) (lf 32132402831) (lf 32132402831)) (node (lf 9023792384942256) (lf 16790412350500) (lf 9023792384942256) (lf 9023792384942256)) (lf 26222821420)) (node (node (lf 14968357) (lf 8456778824051752) (lf 14968357) (lf 14968357)) (node (lf 126615) (lf 16522768597068) (lf 126615) (lf 126615)) (node (lf 34560663744) (lf 17615852953642) (lf 34560663744) (lf 34560663744)) (lf 13770118172736)))) (node (node (node (node (lf 18092549) (lf 17481633430600) (lf 18092549) (lf 18092549)) (node (lf 33200369319) (lf 7472853348814888) (lf 33200369319) (lf 33200369319)) (node (lf 47699) (lf 29966215176) (lf 47699) (lf 47699)) (node (lf 197927) (lf 8315767530480688) (lf 197927) (lf 197927))) (node (node (lf 48053911) (lf 13214557427736) (lf 48053911) (lf 48053911)) (node (lf 17062723103) (lf 16519547359276) (lf 17062723103) (lf 17062723103)) (node (lf 60132005) (lf 14311925753864) (lf 60132005) (lf 60132005)) (node (lf 207203) (lf 16799557016680) (lf 207203) (lf 207203))) (node (node (lf 7663276583) (lf 7895888303269912) (lf 7663276583) (lf 7663276583)) (node (lf 10890808901) (lf 7260786921075766) (lf 10890808901) (lf 10890808901)) (node (lf 32409243311) (lf 16798728114190) (lf 32409243311) (lf 32409243311)) (lf 21918930974)) (node (node (lf 23802500751) (lf 8458014432464926) (lf 23802500751) (lf 23802500751)) (node (lf 32401366729) (lf 13769696645184) (lf 32401366729) (lf 32401366729)) (node (lf 64874167) (lf 17616925126692) (lf 64874167) (lf 64874167)) (lf 14182430317614))) (node (node (node (lf 40178311) (lf 17482447125582) (lf 40178311) (lf 40178311)) (node (lf 16255315497) (lf 8951421621282856) (lf 16255315497) (lf 16255315497)) (node (lf 47693) (lf 14524548673572) (lf 47693) (lf 47693)) (node (lf 220475) (lf 16799542336560) (lf 220475) (lf 220475))) (node (node (lf 15482395) (lf 8456226920750104) (lf 15482395) (lf 15482395)) (node (lf 34276212407) (lf 17483234322476) (lf 34276212407) (lf 34276212407)) (node (lf 15194165801) (lf 6204150064894984) (lf 15194165801) (lf 15194165801)) (lf 217465)) (node (node (lf 24876765863) (lf 7892865451577374) (lf 24876765863) (lf 24876765863)) (node (lf 8177645701663940) (lf 8458017653690422) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 15195757105) (lf 34405900308) (lf 15195757105) (lf 15195757105)) (lf 15419376713758)) (node (node (lf 15179472429) (lf 8459663699918878) (lf 15179472429) (lf 15179472429)) (node (lf 109141) (lf 8951424842508352) (lf 109141) (lf 109141)) (node (lf 66975419) (lf 17623904475172) (lf 66975419) (lf 66975419)) (lf 26220206134))) (node (node (node (lf 54337159) (lf 17487002139760) (lf 54337159) (lf 54337159)) (node (lf 25818393768) (lf 17478134029356) (lf 25818393768) (lf 25818393768)) (node (lf 54887) (lf 32795311664) (lf 54887) (lf 54887)) (node (lf 216397) (lf 8389848200695864) (lf 216397) (lf 216397))) (node (node (lf 38679904280) (lf 7260782894543896) (lf 38679904280) (lf 38679904280)) (node (lf 98881) (lf 7260785847333934) (lf 98881) (lf 98881)) (node (lf 29152811) (lf 7331424369671176) (lf 29152811) (lf 29152811)) (lf 217471)) (node (node (lf 5370334616419582986) (lf 6767377853209630) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11688645605233732) (lf 8952248134058038) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 34557254377) (lf 7329778860313636) (lf 34557254377) (lf 34557254377)) (lf 26216536104)) (node (node (lf 16518490709160) (lf 22580058152) (lf 16518490709160) (lf 16518490709160)) (node (lf 6165082517612825622) (lf 8951425916250184) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560931519) (lf 17616925650982) (lf 34560931519) (lf 34560931519)) (lf 14181219474490))) (node (node (node (lf 47001235) (lf 10878109891608) (lf 47001235) (lf 47001235)) (node (lf 65894067) (lf 15418152481836) (lf 65894067) (lf 65894067)) (node (lf 100003) (lf 32807684164) (lf 100003) (lf 100003)) (node (lf 210263) (lf 17624179727422) (lf 210263) (lf 210263))) (node (node (lf 5298136284355380230) (lf 7472851201331224) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 102083) (lf 15416541878318) (lf 102083) (lf 102083)) (node (lf 28613165) (lf 7329638468569102) (lf 28613165) (lf 28613165)) (lf 13770107686936)) (node (node (lf 6589011471) (lf 7260783699850270) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252630158) (lf 7473268081597498) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874163) (lf 6697147352768548) (lf 64874163) (lf 64874163)) (lf 28505319468)) (node (node (lf 41353765924) (lf 12804391203880) (lf 41353765924) (lf 41353765924)) (node (lf 23374409) (lf 17486992433228) (lf 23374409) (lf 23374409)) (node (lf 203659) (lf 8316179042037802) (lf 203659) (lf 203659)) (lf 14594751899712)))) (node (node (node (node (lf 10231303) (lf 30107549772) (lf 10231303) (lf 10231303)) (node (lf 8668436978558118) (lf 14178781272104) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42571) (lf 14527762571272) (lf 42571) (lf 42571)) (node (lf 198961) (lf 8175442357940272) (lf 198961) (lf 198961))) (node (node (lf 6565385) (lf 14588952205336) (lf 6565385) (lf 6565385)) (node (lf 8471207455) (lf 28476217388) (lf 8471207455) (lf 8471207455)) (node (lf 29150759) (lf 6485212726839304) (lf 29150759) (lf 29150759)) (node (lf 207215) (lf 34423823470) (lf 207215) (lf 207215))) (node (node (lf 14103629321) (lf 8459662894612504) (lf 14103629321) (lf 14103629321)) (node (lf 14114132489) (lf 12806281786422) (lf 14114132489) (lf 14114132489)) (node (lf 34288293551) (lf 11704333781012) (lf 34288293551) (lf 34288293551)) (lf 12528863702046)) (node (node (lf 23533014671) (lf 15414394394654) (lf 23533014671) (lf 23533014671)) (node (lf 63283919) (lf 15418957797440) (lf 63283919) (lf 63283919)) (node (lf 25854794584152) (lf 16793096715300) (lf 25854794584152) (lf 25854794584152)) (lf 16518892544046))) (node (node (node (lf 44380809) (lf 28496949332) (lf 44380809) (lf 44380809)) (node (lf 31752761) (lf 16515254509608) (lf 31752761) (lf 31752761)) (node (lf 48671) (lf 16247770109988) (lf 48671) (lf 48671)) (node (lf 217409) (lf 16792295075890) (lf 217409) (lf 217409))) (node (node (lf 16530967) (lf 6767926803721240) (lf 16530967) (lf 16530967)) (node (lf 25684700847) (lf 32243769388) (lf 25684700847) (lf 25684700847)) (node (lf 31333388969) (lf 16790405010440) (lf 31333388969) (lf 31333388969)) (lf 201607)) (node (node (lf 31317118601) (lf 11978407434270) (lf 31317118601) (lf 31317118601)) (node (lf 8177645701663880) (lf 16517131442230) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12955629021876304) (lf 16242520911892) (lf 12955629021876304) (lf 12955629021876304)) (lf 26213937182)) (node (node (lf 15179471401) (lf 8953344424468510) (lf 15179471401) (lf 15179471401)) (node (lf 16796599297220) (lf 16518475735104) (lf 16796599297220) (lf 16796599297220)) (node (lf 51034773596) (lf 8174478943081510) (lf 51034773596) (lf 51034773596)) (lf 14594749278262))) (node (node (node (lf 27829018247) (lf 5921852599843864) (lf 27829018247) (lf 27829018247)) (node (lf 25818386584) (lf 24447577132) (lf 25818386584) (lf 25818386584)) (node (lf 124645) (lf 15349991373874) (lf 124645) (lf 124645)) (node (lf 215375) (lf 17623909718072) (lf 215375) (lf 215375))) (node (node (lf 84643) (lf 12802255254552) (lf 84643) (lf 84643)) (node (lf 50691769) (lf 7050091930091566) (lf 50691769) (lf 50691769)) (node (lf 62248619) (lf 8388192490790920) (lf 62248619) (lf 62248619)) (lf 13421544225816)) (node (node (lf 16105367754402) (lf 7893277768440862) (lf 16105367754402) (lf 16105367754402)) (node (lf 6020685853485732934) (lf 8457468434743354) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32408707761) (lf 16789875477540) (lf 32408707761) (lf 32408707761)) (lf 17480963652648)) (node (node (lf 32664022707) (lf 7048854174194728) (lf 32664022707) (lf 32664022707)) (node (lf 126681) (lf 17481623728200) (lf 126681) (lf 126681)) (node (lf 9024756338244798) (lf 8177090283216934) (lf 9024756338244798) (lf 9024756338244798)) (lf 15418170064954))) (node (node (node (lf 22292997) (lf 6415121007530008) (lf 22292997) (lf 22292997)) (node (lf 99003) (lf 13769684058156) (lf 99003) (lf 99003)) (node (lf 27576869) (lf 32811046995) (lf 27576869) (lf 27576869)) (node (lf 210267) (lf 8319481066606660) (lf 210267) (lf 210267))) (node (node (lf 23532490375) (lf 8950594840072216) (lf 23532490375) (lf 23532490375)) (node (lf 5840188786643076100) (lf 14179597589550) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 63036138) (lf 16789601273870) (lf 63036138) (lf 63036138)) (lf 15415080173592)) (node (node (lf 14911036967) (lf 8949633572697118) (lf 14911036967) (lf 14911036967)) (node (lf 13040393805) (lf 8951424037201978) (lf 13040393805) (lf 13040393805)) (node (lf 64349412) (lf 16791217659940) (lf 64349412) (lf 64349412)) (lf 32263430188)) (node (node (lf 8470160919) (lf 12804402738216) (lf 8470160919) (lf 8470160919)) (node (lf 31769177) (lf 8459670142369870) (lf 31769177) (lf 31769177)) (node (lf 201993) (lf 17617732009002) (lf 201993) (lf 201993)) (lf 16518897262656))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26894702664) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25684176563) (lf 7472303592996904) (lf 25684176563) (lf 25684176563)) (node (lf 59093717) (lf 16521160089684) (lf 59093717) (lf 59093717)) (node (lf 213279) (lf 8319477576945706) (lf 213279) (lf 213279))) (node (node (lf 40185491) (lf 7470652178059288) (lf 40185491) (lf 40185491)) (node (lf 8740697631) (lf 16518473613356) (lf 8740697631) (lf 8740697631)) (node (lf 61196997) (lf 67233875) (lf 61196997) (lf 61196997)) (node (lf 213345) (lf 8319482677219408) (lf 213345) (lf 213345))) (node (node (lf 8104935117636742) (lf 20432590872) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 101959) (lf 15416548180014) (lf 101959) (lf 101959)) (node (lf 17075330607) (lf 8316175283941390) (lf 17075330607) (lf 17075330607)) (lf 20432569880)) (node (node (lf 6319525391) (lf 7894514719031326) (lf 6319525391) (lf 6319525391)) (node (lf 13040392777) (lf 8953348182564922) (lf 13040392777) (lf 13040392777)) (node (lf 126583) (lf 17616119817252) (lf 126583) (lf 126583)) (lf 12530341407790))) (node (node (node (lf 43855495) (lf 34142485580) (lf 43855495) (lf 43855495)) (node (lf 94777) (lf 17477328738344) (lf 94777) (lf 94777)) (node (lf 128715) (lf 29976715284) (lf 128715) (lf 128715)) (node (lf 213303) (lf 16793099861040) (lf 213303) (lf 213303))) (node (node (lf 5047131659050690568) (lf 6415533324393496) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062190623) (lf 14596199980076) (lf 17062190623) (lf 17062190623)) (node (lf 62770855) (lf 16789599701000) (lf 62770855) (lf 62770855)) (lf 218023)) (node (node (lf 14107824677) (lf 17475181277208) (lf 14107824677) (lf 14107824677)) (node (lf 31325523653) (lf 8457467897872438) (lf 31325523653) (lf 31325523653)) (node (lf 8460704723606702) (lf 12117457523732) (lf 8460704723606702) (lf 8460704723606702)) (lf 13426109218846)) (node (node (lf 8386960926004390) (lf 7895476791712798) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 108115) (lf 7895481355115584) (lf 108115) (lf 108115)) (node (lf 25854790905912) (lf 8317827504185380) (lf 25854790905912) (lf 25854790905912)) (lf 12806293058614))) (node (node (node (lf 11279883) (lf 16522790363232) (lf 11279883) (lf 11279883)) (node (lf 16257413657) (lf 13767268129836) (lf 16257413657) (lf 16257413657)) (node (lf 115297) (lf 15348109172774) (lf 115297) (lf 115297)) (node (lf 202053) (lf 17623908145202) (lf 202053) (lf 202053))) (node (node (lf 29846224526) (lf 7893826718952472) (lf 29846224526) (lf 29846224526)) (node (lf 34275686047) (lf 12530318601262) (lf 34275686047) (lf 34275686047)) (node (lf 16524007557320) (lf 17615844040712) (lf 16524007557320) (lf 16524007557320)) (lf 217469)) (node (node (lf 31321318057) (lf 21226346526) (lf 31321318057) (lf 31321318057)) (node (lf 31461054146) (lf 8458429970553910) (lf 31461054146) (lf 31461054146)) (node (lf 34557255405) (lf 15970863194132) (lf 34557255405) (lf 34557255405)) (lf 11979780283432)) (node (node (lf 46489257) (lf 13216704911400) (lf 46489257) (lf 46489257)) (node (lf 61017) (lf 16519547361352) (lf 61017) (lf 61017)) (node (lf 99670108) (lf 6697285060158502) (lf 99670108) (lf 99670108)) (lf 26220228662))) (node (node (node (lf 54861449) (lf 6766277536267288) (lf 54861449) (lf 54861449)) (node (lf 11056284949046314) (lf 24459111468) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 118467) (lf 32804532280) (lf 118467) (lf 118467)) (node (lf 204113) (lf 16795519459390) (lf 204113) (lf 204113))) (node (node (lf 11817509) (lf 7472301445513240) (lf 11817509) (lf 11817509)) (node (lf 50688689) (lf 13767269191726) (lf 50688689) (lf 50688689)) (node (lf 61707947) (lf 16799263414280) (lf 61707947) (lf 61707947)) (lf 13423691717656)) (node (node (lf 14642600491) (lf 7260508821941278) (lf 14642600491) (lf 14642600491)) (node (lf 32132931275) (lf 8458018190561338) (lf 32132931275) (lf 32132931275)) (node (lf 8495820645179568) (lf 7330053738222628) (lf 8495820645179568) (lf 8495820645179568)) (lf 25007256620)) (node (node (lf 16654588003474) (lf 12529513294888) (lf 16654588003474) (lf 16654588003474)) (node (lf 114327) (lf 16521157978188) (lf 114327) (lf 114327)) (node (lf 34560918209) (lf 6486041923969066) (lf 34560918209) (lf 34560918209)) (lf 26221277242)))) (node (node (node (node (lf 83603) (lf 16519569137736) (lf 83603) (lf 83603)) (node (lf 25684176551) (lf 8950047231737896) (lf 25684176551) (lf 25684176551)) (node (lf 59093657) (lf 8953353282838624) (lf 59093657) (lf 59093657)) (node (lf 205089) (lf 16799540763690) (lf 205089) (lf 205089))) (node (node (lf 41758355) (lf 11977602127896) (lf 41758355) (lf 41758355)) (node (lf 17062723127) (lf 14183076237356) (lf 17062723127) (lf 17062723127)) (node (lf 62245541) (lf 8172550771186696) (lf 62245541) (lf 62245541)) (node (lf 220075) (lf 34423808080) (lf 220075) (lf 220075))) (node (node (lf 7661178405) (lf 8458425944022040) (lf 7661178405) (lf 7661178405)) (node (lf 54365831) (lf 17478134067246) (lf 54365831) (lf 54365831)) (node (lf 34288819947) (lf 8177087061991438) (lf 34288819947) (lf 34288819947)) (lf 17476664491032)) (node (node (lf 14910510607) (lf 13765121708062) (lf 14910510607) (lf 14910510607)) (node (lf 11829656495364168) (lf 7472856570040384) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 33353271) (lf 8316178236731428) (lf 33353271) (lf 33353271)) (lf 13426113413166))) (node (node (node (lf 9808654857) (lf 27691642958) (lf 9808654857) (lf 9808654857)) (node (lf 31748663) (lf 7895890450753576) (lf 31748663) (lf 31748663)) (node (lf 49757) (lf 67223060) (lf 49757) (lf 49757)) (node (lf 212283) (lf 17623370747952) (lf 212283) (lf 212283))) (node (node (lf 29039342230) (lf 11977609993240) (lf 29039342230) (lf 29039342230)) (node (lf 34276212411) (lf 15421642156076) (lf 34276212411) (lf 34276212411)) (node (lf 16267923017) (lf 8174200038640648) (lf 16267923017) (lf 16267923017)) (lf 213369)) (node (node (lf 14105727497) (lf 6766965536346142) (lf 14105727497) (lf 14105727497)) (node (lf 31329718981) (lf 7261748993757238) (lf 31329718981) (lf 31329718981)) (node (lf 123505) (lf 34404324372) (lf 123505) (lf 123505)) (lf 14590448019486)) (node (node (lf 90673) (lf 8458839066191902) (lf 90673) (lf 90673)) (node (lf 108227) (lf 7895893671979072) (lf 108227) (lf 108227)) (node (lf 33355323) (lf 8389845516341284) (lf 33355323) (lf 33355323)) (lf 13768365740086))) (node (node (node (lf 9505146761122822) (lf 17484863044704) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 24878338713) (lf 15416541862956) (lf 24878338713) (lf 24878338713)) (node (lf 34418834648) (lf 15349185540144) (lf 34418834648) (lf 34418834648)) (node (lf 211277) (lf 16793101958200) (lf 211277) (lf 211277))) (node (node (lf 25461279) (lf 6768201681630232) (lf 25461279) (lf 25461279)) (node (lf 34275679903) (lf 12530330135598) (lf 34275679903) (lf 34275679903)) (node (lf 16524007018664) (lf 8386543223336968) (lf 16524007018664) (lf 16524007018664)) (lf 211867)) (node (node (lf 8175442375035016) (lf 16513910200350) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5984586550283113540) (lf 8951423500331062) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34557255377) (lf 67233812) (lf 34557255377) (lf 34557255377)) (lf 13216730873896)) (node (node (lf 50684585) (lf 14591099689000) (lf 50684585) (lf 50684585)) (node (lf 42519) (lf 7895894745720904) (lf 42519) (lf 42519)) (node (lf 13449173914926142) (lf 7331016079339558) (lf 13449173914926142) (lf 13449173914926142)) (lf 13768902611002))) (node (node (node (lf 107185) (lf 7469964983286808) (lf 107185) (lf 107185)) (node (lf 50165419) (lf 24984450092) (lf 50165419) (lf 50165419)) (node (lf 120483) (lf 32804535358) (lf 120483) (lf 120483)) (node (lf 217429) (lf 16799277570110) (lf 217429) (lf 217429))) (node (node (lf 30645766818) (lf 8950045084254232) (lf 30645766818) (lf 30645766818)) (node (lf 17618139967664) (lf 13767280726062) (lf 17618139967664) (lf 17618139967664)) (node (lf 29678125) (lf 5992632319232014) (lf 29678125) (lf 29678125)) (lf 13425302336536)) (node (node (lf 89647) (lf 12528182651934) (lf 89647) (lf 89647)) (node (lf 8389164252632262) (lf 16517668313146) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64875251) (lf 17615046071332) (lf 64875251) (lf 64875251)) (lf 51157036)) (node (node (lf 14968341) (lf 12529524829224) (lf 14968341) (lf 14968341)) (node (lf 8670640303869078) (lf 30096277580) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34560655552) (lf 6697285597029418) (lf 34560655552) (lf 34560655552)) (lf 26222827584)))) (node (node (node (node (lf 9710085) (lf 17481641819208) (lf 9710085) (lf 9710085)) (node (lf 25683650215) (lf 7895065817026600) (lf 25683650215) (lf 25683650215)) (node (lf 47691) (lf 15346490689544) (lf 47691) (lf 47691)) (node (lf 197931) (lf 16791489242160) (lf 197931) (lf 197931))) (node (node (lf 48049799) (lf 13764315338776) (lf 48049799) (lf 48049799)) (node (lf 8471211567) (lf 26875039788) (lf 8471211567) (lf 8471211567)) (node (lf 8601235784829092) (lf 16236078442504) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 201065) (lf 34423820392) (lf 201065) (lf 201065))) (node (node (lf 6587436553) (lf 8458838260885528) (lf 6587436553) (lf 6587436553)) (node (lf 14114132549) (lf 7471893155181622) (lf 14114132549) (lf 14114132549)) (node (lf 34288819919) (lf 16799264987150) (lf 34288819919) (lf 34288819919)) (lf 26213898270)) (node (node (lf 32124526247) (lf 13765133242398) (lf 32124526247) (lf 32124526247)) (node (lf 54894281) (lf 8950600208781376) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 7331428127767588) (lf 66973415) (lf 66973415)) (lf 14594747181102))) (node (node (node (lf 44372615) (lf 15421659725908) (lf 44372615) (lf 44372615)) (node (lf 16255315481) (lf 8459665042096168) (lf 16255315481) (lf 16255315481)) (node (lf 49759) (lf 15349182394404) (lf 49759) (lf 49759)) (node (lf 211265) (lf 34423791664) (lf 211265) (lf 211265))) (node (node (lf 81439) (lf 11977621527576) (lf 81439) (lf 81439)) (node (lf 25954180767) (lf 16522768597036) (lf 25954180767) (lf 25954180767)) (node (lf 16267907625) (lf 6485625043702792) (lf 16267907625) (lf 16267907625)) (lf 219513)) (node (node (lf 23800925833) (lf 8455815409192990) (lf 23800925833) (lf 23800925833)) (node (lf 7614145052117128) (lf 8950598866604086) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195755089) (lf 16241715602452) (lf 15195755089) (lf 15195755089)) (lf 16514593382430)) (node (node (lf 8737021481) (lf 15414400696350) (lf 8737021481) (lf 8737021481)) (node (lf 11969020535546948) (lf 8459668263321664) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 65922747) (lf 16799539190820) (lf 65922747) (lf 65922747)) (lf 14180682603574))) (node (node (node (lf 45956751) (lf 17487010528368) (lf 45956751) (lf 45956751)) (node (lf 25818393752) (lf 12806265531436) (lf 25818393752) (lf 25818393752)) (node (lf 6381115388755739682) (lf 32807673904) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 218445) (lf 16798739124280) (lf 218445) (lf 218445))) (node (node (lf 18979) (lf 7471889128649752) (lf 18979) (lf 18979)) (node (lf 17071665) (lf 7894104549651502) (lf 17071665) (lf 17071665)) (node (lf 62773995) (lf 8176261622958088) (lf 62773995) (lf 62773995)) (lf 219519)) (node (node (lf 5372024291182269986) (lf 7048852832017438) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 11688645606021700) (lf 16517133557814) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408720049) (lf 8174203796737060) (lf 32408720049) (lf 32408720049)) (lf 14182428744744)) (node (node (lf 91699) (lf 17477328721960) (lf 91699) (lf 91699)) (node (lf 111315) (lf 8459669337063496) (lf 111315) (lf 111315)) (node (lf 34560925375) (lf 8175853332626470) (lf 34560925375) (lf 34560925375)) (lf 14182433463354))) (node (node (node (lf 28232461459) (lf 8947708622027800) (lf 28232461459) (lf 28232461459)) (node (lf 65894059) (lf 16517668303916) (lf 65894059) (lf 65894059)) (node (lf 8530729332999330) (lf 16386402865235) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 214359) (lf 34423798846) (lf 214359) (lf 214359))) (node (node (lf 5299825684777029154) (lf 7895063669542936) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 104131) (lf 16516057700398) (lf 104131) (lf 104131)) (node (lf 32274502884) (lf 8174063404992526) (lf 32274502884) (lf 32274502884)) (lf 26212341784)) (node (node (lf 14911036971) (lf 7471889933956126) (lf 14911036971) (lf 14911036971)) (node (lf 8389164117101710) (lf 7895892866672698) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65922739) (lf 7330466055086116) (lf 65922739) (lf 65922739)) (lf 30107549740)) (node (node (lf 41353765908) (lf 7471891276133416) (lf 41353765908) (lf 41353765908)) (node (lf 31765077) (lf 34124394572) (lf 31765077) (lf 31765077)) (node (lf 206083) (lf 16792292978730) (lf 206083) (lf 206083)) (lf 15418975371328)))) (node (node (node (node (lf 37556871) (lf 30115938380) (lf 37556871) (lf 37556871)) (node (lf 8668436978558102) (lf 14591099705384) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 63059) (lf 15352396292104) (lf 63059) (lf 63059)) (node (lf 214325) (lf 8316179847344176) (lf 214325) (lf 214325))) (node (node (lf 6564361) (lf 15413589071896) (lf 6564361) (lf 6564361)) (node (lf 17062196783) (lf 30089975852) (lf 17062196783) (lf 17062196783)) (node (lf 62771943) (lf 7329637663262728) (lf 62771943) (lf 62771943)) (lf 211313)) (node (node (lf 7663276581) (lf 15413595389976) (lf 7663276581) (lf 7663276581)) (node (lf 5912387943877872708) (lf 8949636793922614) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34288291503) (lf 12116652214292) (lf 34288291503) (lf 34288291503)) (lf 13424767036446)) (node (node (lf 32123999911) (lf 16513910216734) (lf 32123999911) (lf 32123999911)) (node (lf 32405562057) (lf 16518473619520) (lf 32405562057) (lf 32405562057)) (node (lf 25854794584120) (lf 17617730436132) (lf 25854794584120) (lf 25854794584120)) (lf 23396675630))) (node (node (node (lf 52769417) (lf 28505337940) (lf 52769417) (lf 52769417)) (node (lf 14963225) (lf 8953345766645800) (lf 14963225) (lf 14963225)) (node (lf 115423) (lf 16383598451748) (lf 115423) (lf 115423)) (node (lf 219457) (lf 17616928796722) (lf 219457) (lf 219457))) (node (node (lf 16530959) (lf 7049401782529048) (lf 16530959) (lf 16530959)) (node (lf 25684700831) (lf 17486992433196) (lf 25684700831) (lf 25684700831)) (node (lf 32407669449) (lf 7330462296989704) (lf 32407669449) (lf 32407669449)) (lf 211325)) (node (node (lf 24876765861) (lf 12528165345310) (lf 24876765861) (lf 24876765861)) (node (lf 8177645701662856) (lf 24459122742) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12955629021863984) (lf 32797388820) (lf 12955629021863984) (lf 12955629021863984)) (lf 17476666063902)) (node (node (lf 15183667757) (lf 17475986583582) (lf 15183667757) (lf 15183667757)) (node (lf 29046973636) (lf 8953348987871296) (lf 29046973636) (lf 29046973636)) (node (lf 99677292) (lf 6274935152992294) (lf 99677292) (lf 99677292)) (lf 15417633194038))) (node (node (node (lf 14179607584390) (lf 10878089968664) (lf 14179607584390) (lf 14179607584390)) (node (lf 95803) (lf 14180660309036) (lf 95803) (lf 95803)) (node (lf 117443) (lf 34418287666) (lf 117443) (lf 117443)) (node (lf 216399) (lf 34423795768) (lf 216399) (lf 216399))) (node (node (lf 85667) (lf 8949632767390744) (lf 85667) (lf 85667)) (node (lf 50691761) (lf 7472304398303278) (lf 50691761) (lf 50691761)) (node (lf 65920747) (lf 16795505303560) (lf 65920747) (lf 65920747)) (lf 11566789447704)) (node (node (lf 31452649122) (lf 6556821374921758) (lf 31452649122) (lf 31452649122)) (node (lf 6020121941324106766) (lf 8950049647657018) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34557252305) (lf 17614509198372) (lf 34557252305) (lf 34557252305)) (lf 23396637740)) (node (node (lf 32662972051) (lf 11979769011240) (lf 32662972051) (lf 32662972051)) (node (lf 111255) (lf 14596199980108) (lf 111255) (lf 111255)) (node (lf 9024755801373886) (lf 8389845784776742) (lf 9024755801373886) (lf 9024755801373886)) (lf 15419384053818))) (node (node (node (lf 77335) (lf 6555858496933912) (lf 77335) (lf 77335)) (node (lf 98490) (lf 25789759532) (lf 98490) (lf 98490)) (node (lf 28625477) (lf 32811099756) (lf 28625477) (lf 28625477)) (node (lf 212315) (lf 8390124689217604) (lf 212315) (lf 212315))) (node (node (lf 24606232199) (lf 14176633788440) (lf 24606232199) (lf 24606232199)) (node (lf 30791799493) (lf 8951010109725742) (lf 30791799493) (lf 30791799493)) (node (lf 62248164) (lf 17614234994702) (lf 62248164) (lf 62248164)) (lf 15419375140888)) (node (node (lf 8468585999) (lf 7050089782607902) (lf 8468585999) (lf 8468585999)) (node (lf 15187877453) (lf 8459667458015290) (lf 15187877453) (lf 15187877453)) (node (lf 64349396) (lf 17615851380772) (lf 64349396) (lf 64349396)) (lf 42790956)) (node (node (lf 5586648824694721558) (lf 8949634914874408) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25473561) (lf 8952251355283534) (lf 25473561) (lf 25473561)) (node (lf 206095) (lf 7331841249937450) (lf 206095) (lf 206095)) (lf 25812594752))))) (node (node (node (node (node (lf 75399) (lf 14183106911304) (lf 75399) (lf 75399)) (node (lf 24878343847) (lf 7894516061208616) (lf 24878343847) (lf 24878343847)) (node (lf 56994505) (lf 8953351672225876) (lf 56994505) (lf 56994505)) (node (lf 217375) (lf 8389846321647658) (lf 217375) (lf 217375))) (node (node (lf 41759383) (lf 7892864646271000) (lf 41759383) (lf 41759383)) (node (lf 17062723131) (lf 25801293868) (lf 17062723131) (lf 17062723131)) (node (lf 61196965) (lf 67234003) (lf 61196965) (lf 61196965)) (node (lf 215393) (lf 8389851421921360) (lf 215393) (lf 215393))) (node (node (lf 8104935922943110) (lf 17475181254680) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 20746823) (lf 8952247060316206) (lf 20746823) (lf 20746823)) (node (lf 15195741743) (lf 16792285638670) (lf 15195741743) (lf 15195741743)) (lf 21917397016)) (node (node (lf 14910510631) (lf 8457464676646942) (lf 14910510631) (lf 14910510631)) (node (lf 15187876425) (lf 17479744679994) (lf 15187876425) (lf 15187876425)) (node (lf 33354359) (lf 6697697108586532) (lf 33354359) (lf 33354359)) (lf 13424771230766))) (node (node (node (lf 52252295) (lf 14596229081166) (lf 52252295) (lf 52252295)) (node (lf 17068599) (lf 7895478133890088) (lf 17068599) (lf 17068599)) (node (lf 33612735690) (lf 31733897236) (lf 33612735690) (lf 33612735690)) (node (lf 214327) (lf 17617733581872) (lf 214327) (lf 214327))) (node (node (lf 29173822089) (lf 6556270813797400) (lf 29173822089) (lf 29173822089)) (node (lf 25954186935) (lf 15420836846636) (lf 25954186935) (lf 25954186935)) (node (lf 64868007) (lf 17614233421832) (lf 64868007) (lf 64868007)) (lf 219505)) (node (node (lf 14103628297) (lf 11566090047518) (lf 14103628297) (lf 14103628297)) (node (lf 31325523593) (lf 13218598649910) (lf 31325523593) (lf 31325523593)) (node (lf 8953355324464302) (lf 12667215434772) (lf 8953355324464302) (lf 8953355324464302)) (lf 13770109259806)) (node (node (lf 8385998717799566) (lf 8458426749328414) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 43603) (lf 8458431312731200) (lf 43603) (lf 43603)) (node (lf 128635) (lf 8388196248887332) (lf 128635) (lf 128635)) (lf 13425310200886))) (node (node (node (lf 19668491) (lf 30107562080) (lf 19668491) (lf 19668491)) (node (lf 16255308313) (lf 23373831212) (lf 16255308313) (lf 16255308313)) (node (lf 12391577405141072) (lf 15349182918694) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 213321) (lf 16799542860850) (lf 213321) (lf 213321))) (node (node (lf 15281266961550) (lf 8456776676568088) (lf 15281266961550) (lf 15281266961550)) (node (lf 25683648159) (lf 7260510969424942) (lf 25683648159) (lf 25683648159)) (node (lf 16524007557288) (lf 6908799584595976) (lf 16524007557288) (lf 16524007557288)) (lf 219517)) (node (node (lf 6486041818646664) (lf 14177439078430) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 10891859525) (lf 7895892329801782) (lf 10891859525) (lf 10891859525)) (node (lf 32409246417) (lf 16245742149652) (lf 32409246417) (lf 32409246417)) (lf 13423695911976)) (node (node (lf 50684591) (lf 13766462822440) (lf 50684591) (lf 50684591)) (node (lf 45591) (lf 17481623705672) (lf 45591) (lf 45591)) (node (lf 130687) (lf 16791486620710) (lf 130687) (lf 130687)) (lf 17479217511478))) (node (node (node (lf 54878863) (lf 7047752515075096) (lf 54878863) (lf 54878863)) (node (lf 11056284949046298) (lf 17479207775276) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 118435) (lf 32807678008) (lf 118435) (lf 118435)) (node (lf 211285) (lf 8389849006002238) (lf 211285) (lf 211285))) (node (node (lf 5263725831013024772) (lf 7894513913724952) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 67470009) (lf 7261747920015406) (lf 67470009) (lf 67470009)) (node (lf 121453) (lf 17623897135112) (lf 121453) (lf 121453)) (lf 12528862129176)) (node (node (lf 14641550885) (lf 7471615056047134) (lf 14641550885) (lf 14641550885)) (node (lf 32132931215) (lf 8950599403475002) (lf 32132931215) (lf 32132931215)) (node (lf 9023792654426288) (lf 8315216164049956) (lf 9023792654426288) (lf 9023792654426288)) (lf 26221245484)) (node (node (lf 16655124874386) (lf 7471616398224424) (lf 16655124874386) (lf 16655124874386)) (node (lf 126663) (lf 28485658700) (lf 126663) (lf 126663)) (node (lf 34557248193) (lf 6697148158074922) (lf 34557248193) (lf 34557248193)) (lf 17479754382394)))) (node (node (node (node (lf 99987) (lf 26886336584) (lf 99987) (lf 99987)) (node (lf 33201943223) (lf 13766463885352) (lf 33201943223) (lf 33201943223)) (node (lf 56988313) (lf 17484844953696) (lf 56988313) (lf 56988313)) (node (lf 198949) (lf 34423788586) (lf 198949) (lf 198949))) (node (node (lf 48049811) (lf 12527360038936) (lf 48049811) (lf 48049811)) (node (lf 8740691487) (lf 14595394670636) (lf 8740691487) (lf 8740691487)) (node (lf 64342725) (lf 11288257243144) (lf 64342725) (lf 64342725)) (node (lf 221537) (lf 8390129521055848) (lf 221537) (lf 221537))) (node (node (lf 5513169417) (lf 14176644799512) (lf 5513169417) (lf 5513169417)) (node (lf 8106588688450694) (lf 7049680686969910) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32409245359) (lf 16795506876430) (lf 32409245359) (lf 32409245359)) (lf 17480959458328)) (node (node (lf 14914706959) (lf 7472852006637598) (lf 14914706959) (lf 14914706959)) (node (lf 11829658509417544) (lf 7895069038252096) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 31247927) (lf 8386546981433380) (lf 31247927) (lf 31247927)) (lf 13770113454126))) (node (node (node (lf 9293627408781830) (lf 27700031566) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 16257413687) (lf 8458840408369192) (lf 16257413687) (lf 16257413687)) (node (lf 24422989) (lf 15346766466084) (lf 24422989) (lf 24422989)) (node (lf 215355) (lf 16799273900080) (lf 215355) (lf 215355))) (node (node (lf 14868143221896) (lf 7471064494922776) (lf 14868143221896) (lf 14868143221896)) (node (lf 25954184879) (lf 16521157978156) (lf 25954184879) (lf 25954184879)) (node (lf 16270021193) (lf 8385306272746504) (lf 16270021193) (lf 16270021193)) (lf 214393)) (node (node (lf 14107824649) (lf 7048440515153950) (lf 14107824649) (lf 14107824649)) (node (lf 31329723081) (lf 7472855227863094) (lf 31329723081) (lf 31329723081)) (node (lf 15195757161) (lf 16241447165972) (lf 15195757161) (lf 15195757161)) (lf 14594742986782)) (node (node (lf 6589012521) (lf 14589766969374) (lf 6589012521) (lf 6589012521)) (node (lf 124627) (lf 8458843629594688) (lf 124627) (lf 124627)) (node (lf 66975475) (lf 16798733881380) (lf 66975475) (lf 66975475)) (lf 13770115551286))) (node (node (node (lf 41754247) (lf 32255045744) (lf 41754247) (lf 41754247)) (node (lf 25952604825) (lf 16516057685036) (lf 25952604825) (lf 25952604825)) (node (lf 34418834640) (lf 15972895346736) (lf 34418834640) (lf 34418834640)) (node (lf 212301) (lf 8317830188539960) (lf 212301) (lf 212301))) (node (node (lf 25461273) (lf 7049676660438040) (lf 25461273) (lf 25461273)) (node (lf 8950050334534830) (lf 8949360842271790) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 28628555) (lf 16792284065800) (lf 28628555) (lf 28628555)) (lf 213375)) (node (node (lf 87595) (lf 21237880862) (lf 87595) (lf 87595)) (node (lf 11687544482993220) (lf 8459666921144374) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34557255345) (lf 6203878945082404) (lf 34557255345) (lf 34557255345)) (lf 13426111840296)) (node (node (lf 63267497) (lf 15415736555560) (lf 63267497) (lf 63267497)) (node (lf 60999) (lf 8458844703336520) (lf 60999) (lf 60999)) (node (lf 13449173378055230) (lf 8175441015762982) (lf 13449173378055230) (lf 13449173378055230)) (lf 13770116599866))) (node (node (node (lf 54878857) (lf 7892177451498520) (lf 54878857) (lf 54878857)) (node (lf 65896123) (lf 14181197181996) (lf 65896123) (lf 65896123)) (node (lf 124611) (lf 34409588286) (lf 124611) (lf 124611)) (node (lf 218453) (lf 17623911290942) (lf 218453) (lf 218453))) (node (node (lf 59853474) (lf 13764316401688) (lf 59853474) (lf 59853474)) (node (lf 35395) (lf 8950597792862254) (lf 35395) (lf 35395)) (node (lf 15195216429) (lf 6485213532145678) (lf 15195216429) (lf 15195216429)) (lf 13216056901656)) (node (node (lf 6589011495) (lf 8949358694788126) (lf 6589011495) (lf 6589011495)) (node (lf 7825252091006094) (lf 24995993658) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65923827) (lf 6274934884556836) (lf 65923827) (lf 65923827)) (lf 27700010028)) (node (node (lf 13388309) (lf 8949360036965416) (lf 13388309) (lf 13388309)) (node (lf 111193) (lf 17484844941388) (lf 111193) (lf 111193)) (node (lf 17695059853504) (lf 8315766725174314) (lf 17695059853504) (lf 17695059853504)) (lf 14182435036224)))) (node (node (node (node (lf 18106885) (lf 27700010060) (lf 18106885) (lf 18106885)) (node (lf 33199842983) (lf 13766475419688) (lf 33199842983) (lf 33199842983)) (node (lf 63069) (lf 15348101308424) (lf 63069) (lf 63069)) (node (lf 203051) (lf 17616122962992) (lf 203051) (lf 203051))) (node (node (lf 78361) (lf 20421040152) (lf 78361) (lf 78361)) (node (lf 8471211551) (lf 17481623703596) (lf 8471211551) (lf 8471211551)) (node (lf 29151847) (lf 5851894024521736) (lf 29151847) (lf 29151847)) (node (lf 197999) (lf 16799558065260) (lf 197999) (lf 197999))) (node (node (lf 14105727527) (lf 14588961663000) (lf 14105727527) (lf 14105727527)) (node (lf 10890807817) (lf 7894105623393334) (lf 10890807817) (lf 10890807817)) (node (lf 34288819887) (lf 17623898707982) (lf 34288819887) (lf 34288819887)) (lf 11979107884062)) (node (node (lf 32128197295) (lf 8950595645378590) (lf 32128197295) (lf 32128197295)) (node (lf 32405562063) (lf 14182002497600) (lf 32405562063) (lf 32405562063)) (node (lf 66973367) (lf 8316590553594916) (lf 66973367) (lf 66973367)) (lf 15419380908078))) (node (node (node (lf 22722974343) (lf 15421668114516) (lf 22722974343) (lf 22722974343)) (node (lf 17068585) (lf 15415742873640) (lf 17068585) (lf 17068585)) (node (lf 48719) (lf 14527769911332) (lf 48719) (lf 48719)) (node (lf 213313) (lf 6697698987634738) (lf 213313) (lf 213313))) (node (node (lf 8140303) (lf 8948808133663768) (lf 8140303) (lf 8140303)) (node (lf 34276212399) (lf 30096277548) (lf 34276212399) (lf 34276212399)) (node (lf 6489413298765219912) (lf 7330049980126216) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 221561)) (node (node (lf 24874667657) (lf 11566109970462) (lf 24874667657) (lf 24874667657)) (node (lf 8177095005538440) (lf 14592978753590) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15195755057) (lf 32795812884) (lf 15195755057) (lf 15195755057)) (lf 16518888349726)) (node (node (lf 15183667759) (lf 8952244912832542) (lf 15183667759) (lf 15183667759)) (node (lf 6128138514200037396) (lf 15418964099136) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65918651) (lf 34423785508) (lf 65918651) (lf 65918651)) (lf 14182432414774))) (node (node (node (lf 54345359) (lf 34134097016) (lf 54345359) (lf 54345359)) (node (lf 24878076056) (lf 13218583964716) (lf 24878076056) (lf 24878076056)) (node (lf 118501) (lf 34418286640) (lf 118501) (lf 118501)) (node (lf 210255) (lf 17623372845112) (lf 210255) (lf 210255))) (node (node (lf 20003) (lf 7894101596861464) (lf 20003) (lf 20003)) (node (lf 17068593) (lf 12805208044590) (lf 17068593) (lf 17068593)) (node (lf 65919723) (lf 8177086256685064) (lf 65919723) (lf 65919723)) (lf 221567)) (node (node (lf 5372023466279846922) (lf 11978415299614) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14919441935) (lf 8953347645694006) (lf 14919441935) (lf 14919441935)) (node (lf 34557254353) (lf 8314941286140964) (lf 34557254353) (lf 34557254353)) (lf 22591369256)) (node (node (lf 15494707) (lf 6556272961281064) (lf 15494707) (lf 15494707)) (node (lf 114393) (lf 8952250549977160) (lf 114393) (lf 114393)) (node (lf 9024756340350174) (lf 16793097239590) (lf 9024756340350174) (lf 9024756340350174)) (lf 14593536337978))) (node (node (node (lf 22293011) (lf 11565284741144) (lf 22293011) (lf 22293011)) (node (lf 25684698795) (lf 24995984428) (lf 25684698795) (lf 25684698795)) (node (lf 117349) (lf 32809996371) (lf 117349) (lf 117349)) (node (lf 217431) (lf 8317831799152708) (lf 217431) (lf 217431))) (node (node (lf 5299825134215644166) (lf 8458013627158552) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 100933) (lf 23385380910) (lf 100933) (lf 100933)) (node (lf 32274502884) (lf 8314800894396430) (lf 32274502884) (lf 32274502884)) (lf 14182424550424)) (node (node (lf 8468586023) (lf 7894102402167838) (lf 8468586023) (lf 8468586023)) (node (lf 107089) (lf 8458842824288314) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 8174890991509540) (lf 8813030826419378) (lf 8813030826419378)) (lf 30115938348)) (node (node (lf 41353758740) (lf 7894103744345128) (lf 41353758740) (lf 41353758740)) (node (lf 23374361) (lf 8458845508642894) (lf 23374361) (lf 23374361)) (node (lf 220075) (lf 8316591358901290) (lf 220075) (lf 220075)) (lf 15419385626688)))) (node (node (node (node (lf 43848327) (lf 32263430220) (lf 43848327) (lf 43848327)) (node (lf 8668024526163094) (lf 15415736571944) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 63051) (lf 14521858541582) (lf 63051) (lf 63051)) (node (lf 219445) (lf 16792294551600) (lf 219445) (lf 219445))) (node (node (lf 14955029) (lf 16513104893976) (lf 14955029) (lf 14955029)) (node (lf 17062196767) (lf 32241653804) (lf 17062196767) (lf 17062196767)) (node (lf 61198023) (lf 8174062599686152) (lf 61198023) (lf 61198023)) (lf 213361)) (node (node (lf 6587435529) (lf 8952244107526168) (lf 6587435529) (lf 6587435529)) (node (lf 5911824443228325896) (lf 7050093003833398) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34288279215) (lf 16239836547092) (lf 34288279215) (lf 34288279215)) (lf 12803741611038)) (node (node (lf 32123999887) (lf 21237897246) (lf 32123999887) (lf 32123999887)) (node (lf 59089609) (lf 25801300032) (lf 59089609) (lf 59089609)) (node (lf 25854794575928) (lf 7331840444631076) (lf 25854794575928) (lf 25854794575928)) (lf 26218131502))) (node (node (node (lf 52777609) (lf 17483244043348) (lf 52777609) (lf 52777609)) (node (lf 31748649) (lf 17477328760872) (lf 31748649) (lf 31748649)) (node (lf 114383) (lf 32804522020) (lf 114383) (lf 114383)) (node (lf 220481) (lf 8316592432643122) (lf 220481) (lf 220481))) (node (node (lf 5155429569463331854) (lf 12527365811224) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34275686071) (lf 34124394540) (lf 34275686071) (lf 34275686071)) (node (lf 32407669417) (lf 8174887233413128) (lf 32407669417) (lf 32407669417)) (lf 212349)) (node (node (lf 23800924809) (lf 12803044300830) (lf 23800924809) (lf 23800924809)) (node (lf 104011) (lf 17479207786550) (lf 104011) (lf 104011)) (node (lf 12955629020815408) (lf 34408001556) (lf 12955629020815408) (lf 12955629020815408)) (lf 17480961031198)) (node (node (lf 15183667753) (lf 11979749611560) (lf 15183667753) (lf 15183667753)) (node (lf 32805858002) (lf 17480549986368) (lf 32805858002) (lf 32805858002)) (node (lf 99677276) (lf 6486041387098150) (lf 99677276) (lf 99677276)) (lf 15419383005238))) (node (node (node (lf 73353) (lf 6132958833949720) (lf 73353) (lf 73353)) (node (lf 8471209515) (lf 14592978742316) (lf 8471209515) (lf 8471209515)) (node (lf 117411) (lf 15967641970232) (lf 117411) (lf 117411)) (node (lf 218447) (lf 16793908840510) (lf 218447) (lf 218447))) (node (node (lf 87715) (lf 7050088977301528) (lf 87715) (lf 87715)) (node (lf 67470015) (lf 7894516866514990) (lf 67470015) (lf 67470015)) (node (lf 62772939) (lf 8319473013542920) (lf 62772939) (lf 62772939)) (lf 13422886408216)) (node (node (lf 31455794850) (lf 6767927609027614) (lf 31455794850) (lf 31455794850)) (node (lf 6020685853485732878) (lf 13768879804474) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34557252273) (lf 6274522567693348) (lf 34557252273) (lf 34557252273)) (lf 26218093612)) (node (node (lf 32664020627) (lf 8948810281147432) (lf 32664020627) (lf 32664020627)) (node (lf 108231) (lf 16520352668748) (lf 108231) (lf 108231)) (node (lf 8989227831901374) (lf 17623368126502) (lf 8989227831901374) (lf 8989227831901374)) (lf 16517681700922))) (node (node (node (lf 8139287) (lf 6766964731039768) (lf 8139287) (lf 8139287)) (node (lf 97855) (lf 14182002491436) (lf 97855) (lf 97855)) (node (lf 28625445) (lf 32811047007) (lf 28625445) (lf 28625445)) (node (lf 218459) (lf 16799279142980) (lf 218459) (lf 218459))) (node (node (lf 6415535501558918) (lf 14588952221720) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 28506688194) (lf 7895891256059950) (lf 28506688194) (lf 28506688194)) (node (lf 63036132) (lf 16789869710350) (lf 63036132) (lf 63036132)) (lf 16513104889368)) (node (node (lf 14914708015) (lf 13215365890078) (lf 14914708015) (lf 14914708015)) (node (lf 13040393801) (lf 15418158792762) (lf 13040393801) (lf 13040393801)) (node (lf 32946899156) (lf 6486178557617188) (lf 32946899156) (lf 32946899156)) (lf 51179564)) (node (node (lf 5588619561984091174) (lf 7050091124785192) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 31765065) (lf 8459670947676244) (lf 31765065) (lf 31765065)) (node (lf 213273) (lf 8176266186360874) (lf 213273) (lf 213273)) (lf 26222850112))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d187324e893964e4895e21b860e1a08b463558d9a32b86ba1ad80922838a060629e0a4df4d1722193824e9938a1178b1221a87f606790ee043818202b93967838812207939a4e388521bf888e3458d1a35a8b3d783c4a60565e0b16693a9752cb121169d49781d3a61bb873e1cc93924e39396275895e2818a75780c7462275dff221858a0615dfb1ff895e2d15d8721c854a7615df71fc87162235df31cd86e577bc79e1905deb2219de91f1c7c61f59deb1558185779c57a0615de3032815d777c4fe150818a02a937d776c402313cd6231349a32688d95774ca2a1b65dcb22085720615da72d88b5e23a4aef1d78b5e2bb5da32208b661628bbd2a1c0ae1b7477f1d5877d1ddc7561dd49ab3468d1513bc9aa2a184ed28eca3628e88e9767cb562df4a232868a2223a5d872828b9975bc4561005837221856260d409f048809d314cc8231459bb042811200859b734199b33668d95669c8722c6851a2e5597b21c8b1a1518b9565bcb1a1468c29655cd8235f4cd73358b7e3588d8564ec646649ccd23608c8d645cd62335583b15e9837049818530ac8722d48c272548b96308cd7e307cd823674c1304381592bfdd6e35f4aab3468c11269cd163468d69268cd9a31a443b0458b2e10e49532d48b7d24dc10e06148f721e89fd23bc80e1de433b0ce9d9d229c95225387d9192cb662cb8bb110bc1ba2549dd906ac1ba12984261f6895206a441724089f90f0c9c20afc1be0af43b72318af50d0c91227b82f72348af50b0c91227e4007769993a00199920f899250abcaaa27d42730708ae610b82f6082426716984f9079c9a60c6808a0ab41cf07083c106ac04e081402b2478af5001c266103995610299a607983b6105841212e8006769993a06a88ee13885ca65b83060d082c266c89a230b8d523089da664e81aa60d983a649802a07399ba08899ae24182710d0c26607984e265b83b6769834264e426709999ba0708ae20f244ef24089e90efc8b623489f9099c1e6769993a0ef8266138996e0d0c2ce66c82c30aa99b9099dda664e992600a81e60ef800e12e800607081aa23b84e213585ca65b99a609999ba0aa99b22688c2e3548c22073821212942ab2448af5099c2da0c1995609981fd09cc28a09c42a72418af509ccafe12d88121928779079dda2001d97a769993a0018216655821210381c209099ae250820a012804e003983660e83ca22d8ae61f684ae2078991001d97a00182c212e82720aa996e23b9da664e82c60b681aa079992666d802a0d081ce6458c1e0228d7230a82a50aac4e20b0427312e840e0709da664e9dde13b81fe083827225299ae66d88f677481e7769993a06a82c60ba89a60aa8c2e3548c2207944ef10381c200383c90bdc00e0f442c3001840e77941eb07083c623482bd001d97a070995600182da76182f60bb99b666989c213b82c1001d97a769993a06a800635c8c1e07a88ee079c1e607341eb0709da664e82c60b4996e77299b1079c02a6494007655997a7788c2a30981c2769993a06a83f207a81e62298936001803666d991677b82ae77a5def0709da664e82c677ad96e138833e0ac5de330a997a0709dea7789da664e9dee0b19dd177bc4ba769993a06a82aa7745deb769993a30a8c26655997a06a88a607b800677984ba77481aa0b182a5779c1c2778c3c6777cae266e41eb769993a06a83f2103995608581e9192c64a1f6893e2645dc72419dc123bc8ee7715ddb0138209775c91a0775d9b24381dd34ccd9a3554c3726d89ed300c9c6213438330d83812fccbf23004c1b24681d5181c5e218141d706d81d5251c1b676641db06d892207646d734c8c19011c5e601186d6251861d774c4e265b49a326882a926bc9ae26c884d30dcc2635c8c35773c12a1105dcb1389db9771d9ba770cae22bd5dbf24881df06d81dd249c5e2249860176ec9b60af5db706d890e0755da706d9da576cc80e1df4c8b3548c8976bcae20f341d306d81d176ac9ca0af5da766e89220775da317284f9348c9b627e4be72f98d2222a5d9f27082b9766c3c622d81dd27fc80a22549f727d88b227f4c073668c05297ca5e74a5d974e9896654a4a5f74c8a5e74d5d933578d6231c5d8f3599d8b3528c95761d95665e82de65b5d6721e88161cf88952dbd0ce438895e439409f0278181266caba265c99a22b89952dac22e085993d196c87e759464b196864a1f6467b2db8b6a23a466f19e87b219b5d8306d89260775d7f26f89ba2135d7b207815d75dcd0a75ccd823345d6f3608d0975ac6821a74cbf1ad8bef2fb8cbd759c6121b95d632d98bb5757cb662ba83cd294c9c20b04a4f29488c22935d5b3048d1a36a5d570ae89c6058c9ca213415305887ba0544a1724b89a62855d532418989753c44e1409d4b0eb84010fac3ae0fa5d47201846a2cf5d43055815a01d84a574fdd3e4c4976e06591d574fdd3e4da819248e564f7508472115964d750d1d6113919174fc19e06690e574ec8da22c81dd) (ReplayFast.packedGroup 6 0x21b86c51b0c86e1b046b721b86b51afc86e1af4c673208c65310cc823104847346884533ccd1a33c4bf73548bf5321cd763214ca73528ca533acd6233a4cff3588d5d30ecd6230e4cef3608ced327cd823274c333608c3133dcd9a33d4c573668c552fecd022fe4cfb35c8d2d22acd2622a484733f884533dccf62114cef33e88451e9ccee1e94ceb33a87a533cccf21e95df721a9df5751cae203984120f24b9f21c8b9d253cb1275148ef2079e5909cc75623b41e7253827106cc1b2079433b06f8339027c8860275daf0709dad758c8827585d5f0709d5d294c1be29440eb1d880e9082c1ba082420f06e820d0acc1be0ac489f21e889d225c87a225420706e8205080c1ba08041ff06e81fd1e0c7561e0477b1d587791a2c5ea1a245ff17885fd180c5e218046df21f86dd228c87a228461f179861d0adc1be0ad42bb06f82b91b8c87e1b846db21f86d91b9c87e1b946eb21f86e92efc8822ef4baf2208bad2edc8822ed43cf07083cd0f4c1c20f443cb07083c90f1c1c20f1418322181812ecc8822ec4bbb2208bb92bbcb222bb5dbb06f9db976ac1be76a4c97008810a05549ff27f8c95226c87a205889927fd1261d2950e27f9e9d4e3c87a205873a22549ff201848e21e9d661d194f627f896a540874e2188b4a4e38d597a7d1261d29d66265950e542896212394fa27d89d612d9ca1063c8860635e9b13f93a17a5c88602780be008811a0605e931c489d67455e8f184872a19d5e8b06592817a1c0aa160818b2218189325c4b632554af7848b3d061c8820614c971d29126543848e5418c962f6885a22081964a0809e52b94d33b48ed62d594d277f98d30468021325d50e1d2848e21698d206592827a0951232594af52b9e65325cb4e2d594d277f858a32554af2c494ae061c12616581857a0c85a2d48b0e7995e7f1f5815979ec87e18487d979dc5ee19a4cab3468ca9334ccde3634bff33487a23608bfe0525e731d0807a05587d219d5e671fd9e6579bc4362df5e6b2448ad5799cd7e2df5e633568b35764dd9216c5e5f31f85b1268c9a216c4c933588c91796c10e01e8155795c6f254e5e532d18d56365cd9a21c8d962e54c5b2d6887214c8b1a2e54c1f3078c59780c87a7804a8722186121ca8a85793c4662c48b451dbc74e1db5e4b21e8899791c96225a9525790c60e1904d432a08d5e3588d412fac71253e400b0028d022fa5e3f01e8742038464b2208649781cb0a2c487da04594ad77bc156779c1161295dd31849dd1657c66a651c7d20554cdf3468cdd60ec87a20688994ead9c265182226574caf3668cad4e7c5424e74d473528d4524dc58a22089354e9c88624d53a322181854e7c1e21014d7f2cf843710d8d7d4e6dd9e4e5d95631b53933a18b3d4e2ca2e2f844373608d5910cc4321f584354e1ddee2cd524f045881205647731d3877143bc88660e464b15f864932fc07a75e474b4e99386493874a43b8196201939e32f880a4e6874e218938a4e3cd8233480f21dc538b4e99386493874a43b81964e79d664e381924e28e824e8895e21e88063568c8e2cd8b4a1e78b0e05093aa1908bca1bb889d3a0c87a2f39e0132fd386493874a43b81964e79d664e3887a064938a21d889a2258bca2f386ee1cc93aa4e893924e59e061a0860e2818cbe353474b3a0939e21e881a225874a04580d60554e8775c8d593a0c74a04593864938e823a1819a4e2849677987aa204881e4e6938e054806603580224e485fe03a83ba17c870a2be9cf178ec0660085de74e1924e066938a1d2849676cc11605653871d293a6221983604981864e29de613f85964e193aa21c8b0e2d68b963658d9a3559db243b88061228b3d76cddb24e788861d281262069e322255e3711d8b3d78cc88606080ca0555db3221874a049818660d938a0608e823a1819e43b809e02f8022054876210280e94e0cb0e30a4c271d59db11d2c74a4e993822c48c26493810613d938611683ae14b81662d59e2f1009e2b1338c4a789cd823165e231d385f21da5e0b2d4997971bc74e1fa88621dc4c473668c45309c74a30993aa772811a0488e823a1802134cc3ae71b4c271d293a64e08b12309939e77790ee04084f64e185327528d327515ddf221810e206818616f8899309cb5221c93a64e08b1230990ee7778b967828d95777c8867774c2721693a62d4887222193822c4810e06184fe3095e1f3658d9a35e8b7d786ca364df5e172cf8d3334c8c45784d9b23554ce73668ce61e9537f2c88b2a23a4d172209dca15c8c971f58bb131fcc8231f474b4e093a64e2845e2c48d164938876041819206690ee4e7881a21e889675986ee1d187324e393a24e587fe257860e2d18d563598d9a3528ce632587a618e874e1d285ee1de9399345d3824e9938a1178d164df939d783cda632ecd4a32e537f22193a64e08b12759938e1ff937e23d88964e687ba206874e06090ee02b81024e5886e18387a63399e0b3668d56751537f4e987fe22186ee)) (q (ReplayFast.packedGroup 6 0x1fe98017f8d24606593757f7d29e7f6c1964505fd75a683ae5bd4d97365888d7bcc8527bc5fd32179ef17f3c5f21db5fcb33489517f1c86221997cd7f0c7ea7bc5fbf48b9802065935d7eedfba06594ae48c5fbb4d894af2d494ae2e55fb746181964b35fb32c38b125a65faf26a888d7eacb3e7e9c9a62235fa32c38b124654c432c38b125a943ef1fa88621dc8ce26458c4236183ee0b48b857e7cd862e15f7b1cb889d4bcdf7a2189eda333991666c8d86767970e58d9e0a4bc5f9b1739e49314cc5236b5f971fa88627bc5f933619d9d30fccde30f5f8f14c9d497b8c5f27b85f8b6028e826005f8779285b61ee93a1776d6f2776922d7e0c5ce16d9c9273a84be0af9c1d7dfcd7e7675f7b5bc9ddb5a59812316853204083ae2c69dda3685f776558b7d7dcc6121c986757dbc082126811675e5f6b18186657d9ca2e2ee4d973658d057acc7e67ac5f6330386c17d7cb5a14e8b957d6c3da1335f5717a884d7baca2a1b65eaf28a8bb975acb0e2cf43870e1898307c829125dc97626088e9710c5667698bb1542c23e71055032458601352cb121168b412fac95e1ff8b0e21c86821838a061ad8cb632e9f36369883a2e440070018bea35294ff20694fb1de877e2479d667ba54f735e8b75352d50235287e67d594f5352c0062fa881a22586ee54094fa2178d4a53f87221cb94f654285f227586ab1da9eae1aa4d4b0018bea20688961bb950253e9d6a17c8d4975ac85e75a9eae1da5f577598be93a1c76a3a18b357d4cb5633d5f3733f8c9233a8b4619080fa1129f357d3ccf235a5f4b0419e0a2c68cea36843b724183b67545f471338c673198d913b4cade2bd4beb3b48bea0018ed72049dd13b4c00601e8bea00188123b48ed67d0df020555f3f1168b3d7cecb662ef5f37015815d7ccc6121b65f2f045815d7cac96211f8b497c9ccfe3248d817c8c07a0544baf28a8bad7c7c68233d5f1b1ed87d60555e4f1838d75541c96a7934beb2fa94f6541950221487e253e9d771c285f275d888d7c5c0760545f132c69e717c3c5f273b49ff3248cfe27f550f04381812fac0065418bea01e950d7c2ccba3445e07043815d543d5021d088521f8950e001881e054815611287c21f287d2781866a2cf9f0717b9dcd2fad5022fa95057c0c1123255eff66c8cae2d48a062e4879e1b04beb5428006207807a2fa9efe5435e330439e317bfc8521f880062238d0e33f815605487c21f287d21129e062cf5efb1208b3d7bdccba3698b9d64ec5f2217993a1db5ef34e487717bbc13e2cf5eeb18087797b9ccd22dd5ee332786a9783c8720408b1a33c8daa2e4499f1ad9e0e2e4400b26780097b7cd721a85edb21880f21dc5ec32d48b0e7b05ed71629ed32d98bb1303ccba3035df31fe80f277c5ecf2828b997b2cb522e45ec71e88b3d7b0ca062e44ca720f8b911e9dd6a32987a57a2cb0e2d48cea33c8da23618d6a7a25ebf2d49ebb2c38b9175fd97a784894d649c646544d9261da538779d87694a0d37e2eb46d375f86d21a2512718486dd2c1c60e1ae49ff2579385001d4fa4a080061bb88f6540885e27f91267ae839e23d950254387ee7809d662f094f62c195117aed28200194fa542870e352dd6653d412b04a8d492c1cb062c38b523339d7264599b23568d867a2cb922cd8b7628089562738ac92c1c8622c187694a0c0061bb89fe44995067a2839e53e870a1bd94f653f807e4a080e17adcb522dd5d7775d87697a2d5060018bea542528302b9e89001c0064a08746542873e53d950e53e873253f912612088021a08866275895e2d28d5a32786a17acc5f21db869a7abcca63365eab3119d494a0d12654181964a080063b48ed67a9c09e7a94d4f1ad8a762fbcbee3535ea70319ea363481817a7cb0e79ccb522e55e671ee8181796cd862df5dd31de8d9b1df8afb2478601001d1260018482543400744980065438afa001912623d8d99773ce861da4b0717c94f92bec8f654087ee218877275c8d5a759889e53d8b4a2cf895e2c3950a2f0951122acb0622d8af9001c8aa44995063b48ed606580064a04d9b03c950122ad12654187fa27f80567749502773928254194fa215809e2238d063428cae65588aa0e780e202480ae36694fe53d860e1a086b9774d50644987fa7749df3214888e75d8771774c13a4495dcf0659125001c09e7a5802200194d304680e922ad4fa541885a54289f62759d162e094d22f7400b00288a9761cb5a2e55d5724286014e7c1f211041fb07e9dcd360cd822cd4d9b3428c9e20389867a3866e53f94fa17b9d69360c79e18e4d771a086b535cc83e2e04d6328285422e74d5f28186b5354cb527614d4b047802134bc6fa275869a1ad8cae3264d272049d41346c85a7994d0306f9d55320c81e79c4b6b2c6939d21fc72677445f721f9df107bc22a2da41af06b81ed177c5de17d46bb21b86b91dac74e1da488f21a888d2e5c8722e5417f21d817d2e6c8722e64b9321c8b912e8c8722e846c7) (ReplayFast.packedGroup 6 0x658e05814d1120659269813dfaa39d5fa73b083ae3b25c2f00284ad709c3ae53b5c236b59b620b29af54f5c3de0729a924f589de4f25bf776a884d6e2dbf671382c60b29b3a7759cdd6dedfa62d15adf08d9a9d09fc27e0745abf70b9b0a0b49c890c1c3066af9c260b19b016afc2ca0b39add0c1dbde6f182d26af42df0b782e20c19b790b7dc220b79b89812c45a12091496bfc4526bf5a6f71d9b060f89a6d811c80a79260430358ad5761cb0e761603b215888d80ddd4a80cc8be2388af580bc8ba2378af580ac8561c4888d808c70a223601b25583ed805c8ca2358a492b4ca2a1cd8ad17f5c8667f5600f20f86b5802c73223d5fd72d489d67b09fbf36799562dd5fbb2b882a97edc3c62ba8ae62ec5fb32bd891e1de5fa32d48b3e7848b917e5ca2e2ee8bb61ed8b2a1de877e2479da526cc9b21a25967659813a692412330f8122063537f4df8bb9028c0a20084c0330082bd786cbb27868bb57e3c72628a8ad1634c09e6345f8322d83c57a5c0ae7a580e16b1c07e19d4d1701f80e126ecb5a36543ef1ee87d219c408f0b49ac5002cd1600288aa80e400b173849212783ee002808e7fc8d1613d88aa16d9cea7e08b0a2c49fa22ee91722ec89ba2d783c60afa0167245f83214844a2cf8d5a75c876a1128b3e35a89aa223849e7df844a7d886964685e1701fa00d5bdcb127858b85345c49e023800a0fb84923459ff211296f615685727e056f71129fb27e584fe2169f7e7e396f57e5dfb213f844a52b5f8f1559fb97e2cc5a3149f8d7e0dfb62c4885a7fca02a065918646a9ddb2c49f7d345c3ee216800a127808e7fc849211284f6345a0362c49f7e80ca029345c4f622a800a0fb85ce6a6844a7a0849e1248c3e0739c920f79fd66db8d160a08b626749f8204e91a9752cc3e41ac09e008400b0028492127907641e844a41a9d4a02798d27765d4b41d907a7e2506b002849e0239fbd30fc11a4e8400b13d849e12488aa80e844a464800a16d91b646483ae062a01a14a80aa45a43ef023849e124844a0fb96a248e980213d87ee03c9eda30fa0090fbc08e12784927fc83ee41a906e7529f8a5a38b1211296ea80f97c5634d8d27725d4b02384920fb968e4d584f64e496e90fbdd4a03c849202383ee13da02e58b43ef22a80f211285ca6989f962d583ee5305f8b77a9f8a048c1220085d4b127808e124918a13d91ae752a04243785b680893a202a811a45881ce14a88aa720604346b918a4e4c1662d59391808c5b6062601b4e89c8204681cd7fdc5560625f8b0469de97e1c9e67d8cb3e10d8b89752d18a0eb91ad71fcb661f18bb168cccae1bd990b1a086bd5a5c1226344d5f1c386821838d5d59ec0aa062563717c9a854e4c3ae14b9e2a2e152f327d9d314bac73222751e71fa87fe4794e0b2f28e09384c56a02a818d382de4a2c7c7ba7724b17205873e19d473b2d589d62e043eb205873a228408f127963602383ea2c78b15352c5f2318d3921da4b870419d492c7c7ea2c4844a2189f7d2c5c7ea2c484f61129d662cf8d5a75c88627b6876a46785f246843eb58d808e2c49f8613d849e1249d663a088aa0fa92ea46a96ee5b0887604188062578d4a3558d6a66c9e0a5bd8bca227990a1cc8cf218396e50fac8aa7e184f621e85ce16d889e79287321ea83ea0f188d22ba8aab1a2884d0fac3ae808852e720408f023844a1279f8658d84f65bc8aaa60484920fa9e4a1ed935e14b83ae2228e827e297ce16d8bb227d8b5e27583c671f4aab4d7852e05983ae7fd8b5a2c69e2d23fde2613343eb2f29dd9023c49e58d849202340ef7d8817d023df8613d844a22a800a1fb808e11284f67e1800a03c9a99023cbca4bc400b1d39ff63848e0a46d90e60eb816614b88762188b561338c5e3188c5630e8c4e2aa884635e83ea0f983fa100817e2e180f603b8b162c7808e00d88fe00256371249a325a5849e46487ee7e184f658d967a2188b567b99ed968cc5ce124849e7e19a3216d88aa13d962a7e192ce806969a79287b64618806112a0422d78b620f19f81810cbb27ec966e80fc8667df5f871739f8568cc4f668c601b14f9ce91aac85e17c86a968cc49e12488aa80687ea12784921129a3245c9eda75c8d5a7598e8258796322578b4968cc8621faa03a127849211285ce16d889e2269e4a45e87b61bb9d9e7df9cea35e8d861e79fa214d817a32b8cfe2ee914a68c8b4a28086ce28b895e1b0968980ec0f21739a99806c44a4ae90c22d580f2172a01a6985f932189f927b660377ed968d80cc19646a602f1129f95752c52e752602b4d592ea809c85a7df60234ba83ae724601f2118d8d7e4d9167e4601b0fb92797e5cb127e5601712f9c1d59ed1924b681965a88e825aa89d659e60132798b81803c9861d0866d802c3ea5bf42977608295801c07e19b5ff31fd9ff1800c0b20384b433398d562d05fff3138da23165ffb66d888d7fdc10604090e57fcc7ea20192257fbc85e1dc5feb21487717f9d22e))) (q (q (ReplayFast.packedGroup 6 0x2178c29835c7ea7d860d3205872222560cf27589e64a64d4b2198d497f4c80603c9fd116bc7fe1c38d863628cfe35185ad328c7fe21985f27c98ca21a645af275895e2d285ae2a060cb0af835182cc86617c9d9e829ccd21da60431cc9fce7f9c7b22255fcf02c8a3e1b95d8f74385ee2d29d8e18e458f049858e4e84d171d08d15799c73279988957e8c85e7f35f4b23381ba06f88da29083497b7c96225791010a5c98601f82967855edb2c39fa11cec8661ce593b1f99939358cb1a3585c7f1629c7d77adff27f94b8b2148b89669cb5266951e720191e5769c7ee7b6487f220887d2b9cae623488c62928aea2ef5d2f0439de9743c80a1de5c732d6850e2ed5bdf125811671c5927281a00e2e64bb72c38b952cacb2a2c89da62888bb54f5c6fe3a9c60e1ad46d31b4884d35fcb0e35f895134bc6822198d2d3a5c5e223788ba82c44337c588ca0058ea60e38206237801e13d85ba0f384323a54ea73a988de00788ca00585da13d83ce3a58116157815a08187b610f4e973a985e282688de22e8b024f58e953a9df1622e81de23589fa178a09a2378b022638ea63bf90423ac81ca2799b613a9c8ba2378b0217488ba07788d627e88de00799261d28ea62799cb27179b6213d83d60b182be0f39bdd649c8ba077847e0ff498f23288ba264992e26353d722e9f1664b88ca264815223589fa0e8a0413a5c8ba07788de00783ce3a58fca74b8f893a5c8ba0779ede05480567c59f22237801e0f385e28269a6e4f583ae3ec8fa23e78e9674388621c385f225a99254f5c8d622e89fa3b193d663a9b617b7c8de00783ce3f08f8674bc3ae69b5d0f1f887ea1f99092408938e82e5cfb1f89cbf2188cd733587716acc8667b758eb63a89d62798ef563ad03e2768ed942ae09a40bc8de22e8b01406cd9e224d956254417714f9e9d04dc9f217888de22e88766ac8bca82e9d2e04d9056428903e40690aa1bc86821838b0e21987fe2d4899e2848f368308af241c874e17c9f4a1da8f86333855e339817672f413723288d674b8a4222ea0ba262887673e9042402904a40b895e2c387fe1c08a061839ec263a9d0e36888923249f3633a9e4204d8de973ec8ca2358a4222e898a17889d673ea02e831907a4049082413895e82960c72028775829ca067475cfb23788ba1d98af273e5d2f17a88d617988ca1cca0a61b75cfb27588ba232898a17888d62909d2e17c9cf673e895e42c8a064175d2f40a900e2819d2d830c5e282fc8de22e880a82c60bb17885e623288ba205873e199866a01f898d6acc8de23288ba811889a2bc898a6aca0ba410900a2579d2982ec9d674c5ab322e88de2bc85e240f901a41c997f17c9d054ead97e4ea82360939ab182dc5e223788ba204a0b32bd877582bcb7221360ab2c389b9829c0b229186d9815da6e69e83d66905bbb29186e927cc8d622e89f1208c8221f6597f6709bba0879b59656c856815592f1d0a09507bd92e65f81ee6aa823e65660a317885e62078671381ce064225be770e9be60b49bc970ec2c60b39c39822c8821d685e62cba089827e09e1bd870a403609f40b86fe402609b2048779825c5e2179807a2078669824c736823605f207a05d823c5ea1799ee965fd92e65f9aee0879b81822c1161f660870658e156bfc3ae6bf60833f685f23f95ee7412902a17c90812e2c7e22234b7b2189ee61dc44cb1619ed1131c4ca21084c5270cb7a20b8b890cfc9c20cf607f151853e52a4a272458605287ca2628788e9609c13e050982581ec19643f47cb1f287ae055607723082b981cc19e42d606f06790b9738c41a168588f250820109dc276738588b23089f1252c94a082403b00f803a0d358634c185f24be585f617989a618821a622585f81b985e08e988d81bc2260859869738c942630c03e0825833252820160bc04207f4a171ab8a1560ac42a60a9832626821a091982d60ac42a084986261a8226094985e630982960cc212085823a08f988e630983160bc21210a988a630982d719c03e0815c1b00f81fd630c03e2508205627c94a08158734eb93be14f925110ac42a630989a090986910ac42a627824a618442b08e825661c42eb0ba9c4a6f4831671943ff6c89caa0909c3d0bfc4d610a83c50bac2fe73882ea6fc42ff0b882fe70643fb0ff87a20fe433f0cf82b981ac56a59e60672848b99818c60e1bf86b9727c19606691c971cc81a0565b0371c83e20f69b0171cdb1a0f79c716a3da8e6d283e2727605f01e8c82055897a1f4860619a46ab1f986a97f8c7f21bf888d7d0c7f2791c85a2235bdb049856206347873698daa32e89aa1ad87862235bc72818d5e2c69ef56dcc8121de877e247860201e9f416b7c9622579429654dfe2606593307885426e54d13344923a11596a1344c45a12091890bbcd4634442df06f81ba07082de6f69b720bb9bc564bd932090822e096992d64cd932093822265459336b79931765c74a7919d9655d605b03080da1b760571fd87127ea4e07) (ReplayFast.packedGroup 6 0x48ca1ae86e61b71598bc62cb8bba1768a1a28a84920af81d26db9d1a71a9c1e1bd82c644c518386d8c2609c84f617e819645c87f62159d9e2bd8ed235e8d8e2b699b226aa03a1bd91822eb81764654baf2f18bad86dc7f6215886a13d8196461a1b645c61bb76791b9710cb2623888c62f19c4186ddd9e86bc1662d5874e35e8d8e33d89aa337a03a1a38769833cbc61925f5f3089f5d832d74e49f4c6775882a231960ab31584d1758cb56804455b2208bc61568b66758884e2868a2a1a24c6731984d17bbdeee1dc577b25e8ace1a189f95d3c9e67ad476f024876d421c9e64494ff31569ed1211c8463fc974e5da87f621593a6043977a2238d0e33f90865928b12846845a845a1ad421c57a421577b1c288ee5c8574f5d38b120439dca74b93a613f977a5be981a1169f8a1e394ad5dec10e7728bd21fd88ee3b588aa832574f0439dca74b98364e984fe5a796325ab88561fd8b0e2d68d961c288ee599508782a96b53fcc846421976a1fd88564748ff63fc974e5928b1211a9d4a13f9f7e52b96b616297795d3c846421976a049885643b93a206096b602ba0aa1bd974d82ac7f613f859682a97795fdcb0e5ab508760da0ce48d969e201846a421908a752857221997f586cc0ae06060cf60da17e1fda0ce60d8f823e19e8275285725ab619b15ca19302b8189833cb122cf8d5a655a1913a1d7222c48e85211e0ce211976a1fd8856866964a86a972275da1af3b5975d86adf6e77b619b211976a86687f621597221c2888e868cd0e33f9511866e0ce2078b12211976a1fd88563fd8ff21168b3e35a89aa80e86ee01e9b72017975d833c8465da930e06591d15ffcd765d3484721988465ff93661fda0ce65492d61258116493935a75d8cbe4c960cf1fd8e6e39a8d6a26aa03a1c2a0f64c959532c487f67cf57ff21999521258116493a19a5ff87ea32f97aa17c876a6458d86767a0cd866c7f66548496493811621d886613da19235e8d8e26a8cde80e870a32f96ca5e781662d5874e1da868e33d60cb21989f674c89e663a955e3bca0f68325953654969e4e4a0cf13d96f9654c7f68648d8e26aa03a1bd86ee3618cfe337995279de09a204877e82d891e2bd88e26dc59531fd88665449692654968a1da881e01e861279d60cb75d9525654d69275d9665544cb127cf46936559d7221987ea1da8692544484721190e24d999524b584828329e824dd60cb438880639b8e6a2cba19236389aa337a03a769870a1bd935a4c9934e7f3c7562039e7b04a9e79248c9222bd5953438846a2c48806219a0ce7d84847219995248d880612088465fdcd7e606484748d9fce5a78482201887621984f686496fa55a8d7a36381662d59f7e315879621197f686696055fdc6825fd8b2e1598a3e0e380b22ef8b628325fcf12088062198b127e19569654c1967f3a1a265461a76559d9d868c4f686491b2867cd7a14f99b27a75fcf1fd84f686491b244f8d7a36381662d58c5626aa03a1bb870a1bd91ee48686127f39166866c53686061972799d31864c4f62dd94ea863c9e62704b772199d9d1a4c6922dd618b249878183dc07a207a0f632556f711696f5861c8121df46171858909860c2a2134617f120845a46349bb14f89b985ee16e31dc4362ce4a7f0db850628385b229f8d4631d6177478915627580962fb539716c93962704bef283990a2fb8a79642ca0e64261730df837a1d2616f27589c13a1e0f23a1845a25796493a1c7fe21785f23a1616b2c388662d489d6859cb36858c4362dd615f1cb8a32856c8961ec86e5855dd3a0af6153179875a1f6614f1d88aa9773c7ea773588b2409889852d80606693617c0c7ba7c0614752b9805850c7b61f58b2e750613f76796c584ec7aa1f08155708dc2284de1360b482c6704613771782ce6f4613322c88c2264612f04280e984ac7aa1f0815979fc7b679f6127044805177bc81e01e9dee7c861230e58736800611f50a94722c3a0f1651c7b2651538b1858051263c07a263a0a1242c67619a890a18144cb16184ca4e29f39846c81e055815a02084a5845c7ea2cf48ff23f8d9d544c74e2178ced4e1c7fe21985f25448639017c7ea2cf8d5a0559d721f49385000c05e00080612cecb3a1e28b4964ec70e2579939844cb0e2198c29843d9b271c610321787ea840610b2c4845e83560fb21d96ca059a0f9841d65e4e496c1840c95e17c9dcf7738b497d4c1667d460fb217874e5e58b5683e9d9d83fc11601d849a057601b1fa876a2d285ee806539f1648b2e045849a4e74e3b38d8e3a00860fb1a0a01d83dc11201c8155366cd9a82660f31ff8d4983bc81a83ac0d622560db143a0d9160c5824e846471c38645839cb0e1498c29838c526836512721987f62238d0a6558c9e6ac476f1ca9125196c70a43386ee1c486f643890d602c8a32196464721785f22019dfa2578d5a3599d72762876e04e8645837c682275895e32845af27585ae2704d4f275895e1c386821838d4d836cb0e)) (q (ReplayFast.packedGroup 6 0x5a1cb564d194f558bdfbe7a755ab1eb884d248cae224854fb24489161e054af69d813a6654d8b36291af20294f9362d44e27d84f6169816a05289d63629a9627594ae72d85ca16d9c62737817a68b80be673813a44e91ae0dd9392443849246254af0f89d3276f9b65362c5ce3628c2609c85fa2bd8ae23b481de5138bd222085a605a814a27589f613d875617485be6fd94ae44e9b020c19a760f59a3d362c4f61738a75351dd9e2578c7529dd44e2f485a605a814a27589f6219962e47a925e44e91ae1ff895e1c38d86362939233f8d464629f2a29d8a82159910e280835a0d995aa458562f27585be52bc48252b55ab2cb8bbe2d881f20af834952bda76725813a05e999602f9a09513c5a605a8a5a3a081494d1c8767d4522321988760598b568678cf61a09221294d34629453531fa87fe5e6534779d88aa2c488664d1844a17385b673a852e53996ea279a0d54d1c8aa7c581d24d18bc61169cb94d1c8aa4e4845a4d196ea151917b1fa8259294de7622a8a52156c86621d962e45e968e0598b56767874e1fa8d7a3638cf6337855a1da85f25984a530e8886612581167c5815a1f781d2294934635f918211f93ed4d1d57251c81ca11f9b214bdc6821bd8a121e18b9d4b9d95686352e32c4845a7df52df26d82b54b2c6f680e52bb151845a09646872f186854a0e1622cf525f767a18e44852170e88bc61765183219a19d45ed62e86796a525ec97a14f854a56a497b5c08536583425b2c394ad052c14a096897a43784f64bb846a2018b1280f497b096814a13d89791b8c7361b850c3309a1892b4c8aa72e468728a868525ec97a4e491ad25ec46a2018b1221993927e194e5096c14a211897a4b490de09684f64bb425b12088062199d9e7df8d7e35e8d8e2c2879e4db8cae33785662f19da62ee93562808a2a096934a4c886f235d497b052897a462886621d88462b4923e1598bc62cba0ce2ee8bb27d991ae28a8b4e4588166767921614d8d7a1a098de33d4ad3219a19e13d91ad25ec14a211880621d88662b483a213d8a521208d7e5c081662d59d9e7df8d7a1e58cf619f86825fe873625e8b2728c80b21b8497b059960e14d897900ac7562038c2609c8b2600a4a5313d886621d85662f18b2e2ee8bb21769f6628a8a522d3844a12481d2430825a2df8d7a3618cfe2cf8b3a1e590d60598cf61a0944e25a9791435d6c625a93ed430c8aa73a9c6a6db9c1e0b882c65264ff37ec877d096c80e309827217e8e960964ad3219880621d84820e894c22798d7e7d889c25a98b0a1e58d7a3618bc633f8ff22ce962e25581662d58cf61a08ad25a14c6725a885e17c9dcd25ecb562199572319960d156c67e1a0887e5a1414b211814a2c4897a156845a1fd88567e190b9156c55a11a8b121fd88567df894e35a89aa80e870a13d92e1156c7420e884f6156497b0528846065897a2c487f621590c280e870a44a845a7e150c32c487f63438cfe7cf497b1d083a22c487f6215a1a280e86f65448d5666c9e0a4e4845a25e9f86451497b43084f6469468721f9f8e212868625e9281156c7f6215894e3558d5a35a99b265589aa80e86f615690c24358c5a83250d74bd9d624a850c32f18a2a21f977a7e3455b4b99d624a3414b1fd8856211814a430855a433870a2238d0a65584f642e9d62431455b430884605287f6215855a13d83a2435917a1c2888e3429956767a0ca4bd517b4cb848235f50d71fd88561598bc62cb9f662ec85da2d38b6212482be435870a22391737dd8d09435d2e24aa928649782a20d79bd5156c7f621592c2120870a338888e4b38d0a34387566558cfe7678b3e4ae8b0e15692dd430c846052819643087f621583a213d90d61c2888e3428c9e6559ab276789e644850d71fd8856379919e767a19e36391f626a8bc6435a03a09686ee2419e69435c5662f18b2e8339cea7d9919e14d9155430c7f6215917a1c2888e342995613d9d9e45c4ce31fd8baf2159d75196cbc67e5414b460814a4308bae43a8b0e2158ce219690be13d89527d790c5338c7f622388923424baf1fd88561598bc62cba0ce2ee90c628a9d9e7eb90d5052d1822eb814a1d5880e309827217885fa09684f61fd88562bd8b261208d7e21592f64d48bf37eb9d9d096dc422bd414b1d083a21fd885622a92ca120814a35f9361052c4827f480f276987a22c39a7a6988ce275c84922fc8d5a49c814a0968b394b2c8aa1598bc62cb8bba28a9d1a6a686f603c934546accfe75a4baf12091aa309827213d85fa4ae87f62159f7e7678ed22c28b0e36392de26a8bae80e86f64b251ab1209c2e4b380f222a9a79460d18206591aa1d5880e309827213d85e217e87f6215886a2bd9c422c9a1ae2c38b5286791a61a086f62238d96341817a05c8cae33d87921ae61af215a1ba4889faf36386f67eb4b272c988e279e51ab13d87420e887f621588aa86da1ae86791aa2548d7e363847e33790fa1da85ee785619f8679d9d86bc85621a91ba) (ReplayFast.packedGroup 6 0x278c76a3369d727628d5a36049d32588b39256c9ca1a241b375981b11d4c6fa27586822198a8276745af33f9ec506cc3665ff974e06c89d62be85ae1d491e21be89f644a837a85d88aa11d9c5e85e838a7b7475347989d6219895e1c3875217c8ca27c9883e796475327588667b8921116bc1b25d383665ff92ea2f5a04216b9156147912a11d9d5506cd74e21983665ff91ee1ff977a48a9d6223d86ee1cc921a18381b246c913e27984768639f6235e8b0a2c48cae4638d7615f8a027ce41b31a087fe3808dfe7d789e627489e22d5850a059860e1a087fe21988767678d7a3618c5632b93467438cfe13486ba1e5875206c8b3630b895a2f95f5f2d588662e08d7a4d1879611d9f7d5dec7fe21985f21da9916361a18e44f574f0d997fe5de96a65d389e644da0e2451577b7d79d615d3c8665d38526469574f47988665de923282989c10d9d7fe2199d6646f974e47489d62579f7a0d9915281091c67b8e16e642c6821c38a833638caa1a843675ff9d6646f974e474870e25789d621980060d98a8234e8d3e32b990a471873223d9ee24725f7b75991be1ff91da2c38b52859574f5ff9d6646f87fe21996a64769d6247285f21da9916361974e00157ff06497fd7d7cbc281157ff75984827d797fe13e80062778b66201886685b9f6235e8d8e3618b0a1e78b1232b8cde33f9da62d2895e5c6963e23d857e1bb87322ef97162808d755ffdd6613e97fe7d75f6b2f086495ffcb6600188065a9886627984828639f6235e8d8e2c2879e2c48cae337964a769857e5d78bbe23d8a021bb87325ff5f5f0019d6212088065408cd286347231c886122059f697d4c28a12d5f472cb85922ef5f3f02ca15d7bfcbc27d95e7b257a17979acbc27de55032198d7e5d99e225ca43430d095021dd5d6b03c8cd5758e04623d9ac71d18bd55aecb522d596b95a9cbc278055bf2c4845e2cf523f240898948dc86675851eb14985165a95163458836e0de9499458d6060d89569344c526147960d1b1c6c656f918a01891ce1458b123449bba219a11248f913a86389e67558d867d893964588cfe1f787fe0dc837a1328b3a47a910e48d87ce25587426b15d572799c970d8939556fc6c6344819256f5647147851656455bf20180625918b122cf8d5a6558a1b86380051b1dbba01886c64738866839923e220857e2cb864a2d99f3a1328be22868a2a2a291621479d6a22a9cda27991391b1c1921b152232cb84c91b1c06272588066ee86c62118be221989d619292225dc46c70189c966ee880601886c60969772220857e2cb8b667ce84ca2868a2a56f974a0259d6a22a9a1263686d11b1c06213f9d562cb9f3a1328a022868a2a56f974a1a0809679a975a7f49da61e78cce32b86c579acb662209d6b1d58aa9755c8662018d7e5dc5d5307c838a0d1590b1be80966424c0f1be809605f8c0e6425d0f1a08cae33d879235d46e328a86e1737db6e6a683de7245cb7203827230985fa3a582f62bd8ed22388ada20387562139e7a1a25c9711d84824735bbb01884f9294df4676740630189bba2945c432759d216fdc3ee0555bbb60e9b03173881a83a81516b7c8ca2378b328545ab323788d617aa0ad69dc8ba232898969ac81a83f5a2723285e623585ea6ee56c35b091825e952f322a92f1683c116110593b21d81662d586915a3d6ea4e4968d294d93a22a9a0e1698a526895a2f17c85fe7415a2721192f327592f1683c5ce64e88aa01885a6294884627d89d67c89f166b789967484a5301884f6294593b79d806162ee0b66dc5887621985a0f798b958bc13e0509939198c66226554fb1caa001194c80a1df460322c88b62dc41ff1e08c2653e8601012c1fe080804a22943b719483b6831557b05e86b9195c6561804afb202877e2be9d0d513dcd205e9a2525dc29a25d944d52bca7652b544f0a6828e2509d51508c96250946531949d554a0dd661cc9421465dc9a05e9a0d362c48211691952b7ccfe2d24927279955d0bdc8b20bd46072b78b7222c8ed1018cd8a01886062499579488cb0e2d49281469cb5258b492727584f651389f624985ce74c492727589262f29d31249c9d672c9d3227098f66a485be35e9a0a736817a0f89b622498816834889648886ee46e9efe469492727591e62499cfe5de918285a895e467577b48c85f247d557b1818062362957a513800a7e685ce27d881674c89962799d9674a557b181806213d944e27d957a2f29d326a69cba279813e44f557b27d88665de957a682da9264ac13e72c58df2c48b0e4f757f72c497f55fecb562d493f9489dca26c6824e6654a7704f814264a40635138d8a169816a05289d622a89f674c85ce018460736288a903dc91e1814063169816a05289d6362944e27d806222a9d31018c4f65138d8a169816a05289d622a89f629d9cb26a4862204f81a64898c1603d847e2fd910e018807e672570b2d58b525c2577b46ca19e491557b279957a46094e95c0db0269d9a3e0f59a69)))) (q (q (q (ReplayFast.packedGroup 6 0x22a8926759847606481aa0338bc260e40cf064847606a80ce56895e257a95ca2d588622578c762df40cf20685924e789960339cd20c2ce025e2896a51040cf14285aa5b696be257889651380ce71541ab2cb915a47f91de46885927bf88623519205011c8aa2cb819222089262d9857e7da8bbe0e9851e7269d6663682da16989d2206811612681aa1f684466eb80461389a120c29bf1274c5a648191de12d836e2579c4a0a29cd10e9c8aa2499d6606489d27da857e0e99c9a6368a3645695ca126895e2659cd128dc57e2cb8b662ef888228d8a3e2aa43a706489d215f8b2e2d98bbe7da85a616a8ade2068dfe572a0fe25789960e99c5537fd39e2658dfe380c962257941d37fd44e0cc9c552b7ca0245691de28f895e37f91f9274c57e2cb8b662ef9f6a0fc888257a92064e79d6651089962b7896a51398f21b4465711d8192249a0462f0865638089d236189c22768ed644b50d7147836e16c49d32748ed6477465720286564814e031cf88f50a0c2820744dff2ce87021838d563568cae65586b6366c83e20a8b7d360c85a350c7f67ea4a9b1928a9a2f84adf5e295ca59589e328b9f45277c28a26545af1e385ad274c95e1ff8add249c19a249499b1c389e106cca2a302406306c800253f8061195e09a225877e2478656178881a37f81551d4c47e274406301889261d481b2000881a22588661cf87321d1971a5d1975e00189d6642a18d249c47600081b22068d423668d4226687522498d820de89de85e895e4e585165974d8379e951d249cd422668d821d496925e788662c487fe2499f6137fcaf62389f01266c47600081b2206a0fe00081b220688961cc8d4206c800260e881a225899a0188d822f58ed61d486ee37f8e0285e8e872579421380c8aa5bb945e5fb979e2dd896a219868235e98ee4d14dff2cb857e7ce8a0237fa1722758a7a34f995685b4dff27d88aa517979e249896a7484d8306c8002352c81a328c7462254c6711f93fd1d4c75206c8002206889660e80626b14c2f17c8c411d4c75200081b260e8bc220688961bb806230b8c6632889e21cf845a58f4c671129db130bc06200081b260e87522f0885e20688961bb8c2e1cf8c66278963e2758d132c4a0d5319ce865924c2f018876600081b260e875222a8bc220688961bb873e83f899a30b89e24ff896227d9c4130bd72231994111d4c4761d9800206c983a22a881a22586ee35287522f08d421cc87ea2758c2e278885e84289f652c93c6596837a7178d120e28a0e5614d4b11d800206c881a225983a2f087521cf885e1fa8d822c4a10a35289e65494d8359994c617ca18e3348c411d4c00206c81162068752336c44a056475306c800220688961bb8cda27889d61fa8c2e3508d8283f81b2000881a22593e21d49281360ccda06c80021d988aa2cb881a225887a2d9857e7ce8a02360849a63286d24654d831bb89d61fa8c2e2788d124a04c2f0df896230b4cdb11d8d4206c800260e8bc21fa881a2258cda3608c6682ca0fe4fc4d831cca0f9336cb2e045983a2f087ea20688961bb857e7ce8a023608c6617c8d4a310879e3338cda32b9d8a35d863e015815e12687325144d831bb87325e595262798d11350dd660004d13217a0d6270879e35e8cae35d49e321785f225789e1328c45a5924c431fa885e1da4c2f3508b492a6cbda2a68c0b2cb8bf715f9f392a0c36a7124a1b2209cb5278c7fe27843ef3118a81000c0020fb8a191b8cb127d8455b192857e1268be2726839e16a9c3d0fbc47606c8062850855a207807a7c89e7677ba1aa2619d4222a8be213e84ca59191622fd8c0a71a87ea2178b120a28b3e7c183ed156c06206ca14211d8ed64d4855a1328bf630b8be631095d61b89521310c85e17c876a773991625a8d86863874930bc4765918c0a2c4a0f25759d565484c0b5309d565644bf757f955a1b8c51e755455b4d484762fd885e1b896c6840a0f217c96fa2c49dce1568be643546e3217874e11d8876059850a4e48c2e2f9a0b284f942a2d59f7e64e8d7a33d87a23028d5a19f868205f9f2a5e480921b897a930be0b25984bf74d484765e6968e5ba8be62dd945a361896a2b74a1b01881b23fb8fea83d88665c787fe3b5975a17c876a6458d86286498777b89863204be71269f15000c00206c8be630b8bf679d8476219a0e66069806275a17a1fa89627d894727db8c4130bc0020188bda06c884679d92f1305c86680440030188bda06c816a2f9800211d8bf601e874279d881e22a8d1230b885e017a1aa3104bf75eb852684440032f980622f681b204b8fea3fb97725c788662c3881e01e87426dc975a22a805e674847e06980022fd8c152f9c0622f681b218887fe2f9847632891ea310a0f23b5a145328c4761ff86223b588aa72e849a3608ca26014d83188885e17ca11e25a9dcd344cd1216a839671a4ca32198d7d30be1128524be718880622f681b23b5975a22a9a2d2a0cd5684546c719f8ced06cc06206c86c5) (ReplayFast.packedGroup 6 0x21687f6112849612780a64e49d9e8679f7e4f38d7a361969a1e5934633f867e1a09f2a2999681029c49e2638496112807a2078fae58a8b126568d4221186f60e89e3e5b980a6325414b1e6885a00a8dfe1d988aa0d0814a0ed871631996227c58c75319c74e21687f621d8c651c5c74e21687f60458716767a19e35e8d8e361934626a8cfe7c5815a19f888e7f89df60c287b21bb94425129eea50d471721687f61c5888e3438cfe7c5830a4f947171c596da421847e7c593e5421dcba2f19e825b843b75af9086767a19e361978e30e85667c5843a545941e0ea81ca11f83e5052c85a1128496127908631d96220ed814931dd3927678c764f243b71d3885a1fd887658893e62c4810625a83b5421d6be4e496550d0c85a1fd9d7631090865359f160d093e1421c496421961d310c74e21687f631050874e49512356995686394d537fc79a216802a37f90863b597825b49392767a19e59b8d8e5f489aa1599df648597c9421c49679d8ea759b93925b44dff1e6885a1fd802a37f8ed63a9888e3429956767a18e5384ea7011870a1c4a1065b08846380c5664854dff21687f6112849679da1061c2888e3508d0a2c499567679629351c7428174b0b3688cfe2cd49871bf97b90c2c47e0c2479b00a80460019e7622a8b0a1e689862f8973a27d8bf72769d312c2c04600a87f613e8d461d39e7621688762c297122fd9642319cb1211681065448d423188d561898ce52fdc85a2f9940211f896a7a08b3a5d08d6a2d9a142192857e26a8be22ef9fe228a972d2c2c00621687f68639d7642189e63638d861c486f63378cfe2119716544963e2f98c667d895022c28a2a2fd4d4779d88aa001885a5cca18e1e68d463634c7725a847e31d4c43767993a35e8d8e3429346337888e1a38c41351c9aa80897191e6c9860018be227da195052cb12350402b05284f6011802a196c0025cd402b05284f60658046378885a1fd8006470a18e3638d8626a8cde33f888e1c4870a1bd884646f91c6544917600a88aa4728c4217b9e1612d90fe0d0c47e07281d26c8414b196834205292010d0c79a196814a0d04a1b26a9fe10d0c85a1fd91a2767a19e0d08d8e361920e26a8cde33f85662cb888e35191de37f8a1a22a91fe1da85ee44b8e0248189f67ca87062769cda44191fa14d807e53e9159380cbc67859f6671a91060d7915937fc3a20e692067ca9105351ddf67f8920647e8bc67ab465b196819605288063514d6f2578b39351d6d67e497c5196c1961e6814a12088061964cdb14f8259196d6d64e4967254e865a5f589da2708d8633f8b3a2cf895e2c3978628697dd196d53a5b5939259c83a2196825a5f785662cb8bc67d99cea6e282f60ad465b40e903613f853614f95e619697dd1e6c14a011879a470484b2189d691e6c04605281965cd414b1e69bba1fd8866011816a05287122238d0a6558196497479b6ee87f621980461e68cda46692e245d479b6ee87f62198046336919a059918276791da35e8d8e2cb8c0626a888e1c4870a1bd884646f91c6184887e28a867e2128bbe17d934613f80921e6817d336c1966ee4ccf1bd91c52b7c2a214da0aa3334a832af8be1299c87e21149d31ff9505249c9e627594c5195c9da270455b1bc9e4d0e9c1f22cb8592110430b25a8b39011c30a156892606680460e987ea79d97c5011c19a011855a24997dd0c2c55a0c243a711d83a5156c5a6011855a206983a6b18895156c5a60119d6211d892675991e6064920e0e9c52609641ab06a8cda2ce41ab1ff8d667629e420158155011c1aa011819a24983a659c93925b543a70e981aa0118476064819a24985a659c92025f18b12145a11635ba14231f84ca54e85b20d895e50e9c1aa064819a249903662e920106ac04611d85a606a8bc281188aa72e983a12a41ab011892606a83a620688961bb8476759873215686562c485162749dfa3558d5a35b8cae6558c7e36689c216c89da2998ea654c49d35e0951621889da842465759594b625789da2ce8436270455b21d96765e297be5f28b1204187fe183874e7d3a1150e9d4fe06ac04611d892606a83a50d0c34245f43a706483a50edcc621898b410e9d17e48191fe2c487ea2189f62276912d06ac5a612a8476064892606a43434e491a106ac80a23d92067598342477912e25789da0ed9ca1011c476066892601181aa0e9865622a855a2744a377648b39274c47616996d65f18b562188b7e3618cfe86a8be62ce978625a943d156cb2e15f864a7ce8a9e2cb85a6132857e579855a1478a8250f46570e9804624986551d4c07a19b4657066903662e43a7011830b064819a249920106ac04624985a62f8864a1698be211d819206690365b592025f598ba22a97c672e88621269d9e50f8d8633f8751033c862767404711d8926195804603396a6759847606481aa20683a64358c7233f8b3a83f83090e9d6da5f2a0fe218830a31d9d9d06ac47647f91a248188624e690d5033c4761958046)) (q (ReplayFast.packedGroup 5 0x45dd0ee13e50872678836421512770b84a933ac7e233a50ff1fd9351435c7e67e850871ff9f352fac8727a24b9f1be8be927fc7e627f48431fa9ef103bcb9a2e788421e8879e03b4faf2e7879e6494b6b1188b693e9c7f67fa4ea7120845a45d4dff2169d9d351c75a7d54d2b2168951345ca2a2f84b832bf8b8133ac8521da41f707da125199c80e1994c873218d29339cb2e1598bb9269c61206a430b2e289a60c24c777c29fe1319d9ae6d1821e6ed4c6325a847e2d14c432819ef635d4b97756817d2e1c8564bd4b4b0729b25191d62e191483b1c38d5e28186821838cb6267883a33a4b2b2ca8bb1299c48211f90fd242c45e12291891e6c06244b473f018943d1c5cb0e79446b307081ba11143ef2c483ee2e146931fa96f5196c062477437f0df896228d43670e78d1506ac0b228c85f5000c3660118876000869219691c25cc881a1d387ea7599712352973a25781aa59081062c48b363558ce6183972e1cc889506ad73a257881a045889620686ee1cc81aa5cb46930008366011865a53f91c1196c0022228061010c042082460b622923d0d9c0460658366182800275980625c4895e1968716201869235684822d2469375c9da5196c00223d87321cf86ee01181960d9860a20180625c4972e257860e1209d8d182c0625ce43b7201846a2c48b410d9c19600080460d996a60ed8b5275f86590d9c04606580021d188f61c5880603f88760d99f6a0ed8b522c3879a7a78b9205c9efa28088621d38d563568ce633d8692182867e1ac86da5cb479b21888061e643670118196000874623d8716218880604b83662d596a60ed8b0e14f8b961e6cd9e3689d7233f9eed1c5c0625cc465b01896410edd7fe5d043670d996b1052c54a56d405f2cb857e2889f3900ac1964704003017800200a814a40d903a83d414b052805e000802a5e183b63b597c60d088627678d8633f9f160c2943d0edc14a017800200a849659c93920d0c4f65b5414b011805e19640a73e686fe3e9405f01784f61e6405f1e6802a011814a01e9e76029805e7c8881e216844a12583422c496227678d8e3618cde33fa01a0554343207885a1fd8c6235085ee1bb995d017c0a601e881e2168c420d086ee0178cbe1f489090d0d1262758d46211405f127898e125844a01e881e1bb87121bd805e2118b122c383a23d296261a19639029c34212580a63a9434301e881e21687f632f87d2045890a1bb888e3428d0e6558cfe767951258a40a7) (ReplayFast.packedGroup 2 0x2f29181465d48e2669195335ccd65298bc22274cd723d94963358e820014cd71fa8046836927652190ee47a948130accd61e28c29272c9ca0ae51ef1fda025210c45a21051eb56f919b78499a5460d48e46094822c4800611789d6219995a5269f621ff91977599489460c0060119276))) (q (ReplayFast.packedGroup 1 0x3f94921cc88f6191949503fc7fe1c38b0e21c860e20e8c4203e80fe13f93a249d4b9f759948a2068b9e225873252451835279196525a046) (ReplayFast.packedGroup 0 0x3fd49e46094a62c3948e759948a2e7911a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,50393631),(1,50364460),(2,28504847017),(10,6765857840594975),(14,8385998717784711),(16,15829951401615),(17,31752735),(18,4006810749039628455),(23,2356327848965063929506),(24,16265550367),(35,1755508912484799240746),(39,81543),(40,13355109131407),(41,3718015771096687162),(51,99658299),(58,46738579),(59,3525619822478335950350),(61,64334021),(63,8459734569212972),(72,13357122403982),(74,26086294679),(77,16522924622367),(82,1848139302702573190687),(84,48312968),(88,17211468653739),(93,26267917514271),(95,10066995192540174),(96,41757838),(97,66940575),(98,49888910),(99,25543126158),(106,32400837807),(107,10351220965264902),(108,17555867399863),(115,25012299410),(116,86181),(117,59855013),(118,64311461),(119,116901),(121,16998722261159),(122,25012299435),(123,8174891275718697),(125,3573019804157153415),(126,8668436978553479),(127,64084693),(128,15829952975015),(129,15828877659782),(130,15829951401606),(131,15829952974470),(150,8743636991032),(153,95297),(156,55939780),(157,31320526473),(159,46484105),(160,48581257),(165,16588417880742),(169,64349417),(170,64349421),(171,62247601),(172,48848043),(173,31455796395),(174,61430955),(175,61437099),(176,64346858),(183,13080365655087),(186,8601367572730927),(187,189281),(189,125675),(191,32530851495),(193,4257672983957496877),(194,4263986241507881),(206,62740135),(207,62740111),(208,15419092015162),(217,32399250062),(223,4265083064053801),(224,10387094950403112),(225,4186143707004490404),(233,8984683874177686),(237,1117904826879797113366),(239,124653),(240,62747819),(241,32529542323),(242,32528492178),(243,32529540754),(244,16655125669522),(250,34423030473),(251,4263158111825439),(254,10911423485731878),(255,4403688678687273001),(261,62248169),(266,8178123510204457),(267,26757124263),(268,26223145113),(269,195449),(270,8985096327357593),(305,21586252686378),(306,8988949989127855),(315,62773993),(342,22967089928777),(352,25144671894),(355,48062111),(363,56537411607),(375,11406618723912196),(381,16593392077966),(383,55677125),(384,34157218490),(385,34157226682),(386,32274502344),(389,7614420870303879),(391,15833181032070),(402,34426681015),(404,64078549),(405,99672621),(406,3608236054414376472),(408,16524002021513),(409,8177439543233732),(411,15970888681608),(414,8847113526539938),(417,2356308636442479124642),(418,61447371),(420,8326480686623),(426,7433133005385),(428,16930540701334),(429,11759150178276422),(430,11757088458443790),(431,11759150178276366),(432,11759150178274318),(433,7519155002404807706),(436,17212005524623),(437,204577),(438,16383207118022),(439,14321487285390),(440,4264743097364535),(441,16383207115918),(442,16383071587470),(453,2292129433137478712),(456,8178472619974345),(462,51032398395),(463,7892860485521439),(466,44062760),(468,15970888681625),(474,23376993233476),(475,27836125711),(476,23376993233428),(477,32805857988),(478,56732356),(479,64073941),(480,64072388),(481,6903391588219657802),(486,5356352510639640),(489,146304637960615586840257792022),(497,33202468511),(498,58536584),(520,1163772196792202165825686),(528,4265430962433556),(529,8459658733853248),(530,16397675033),(543,17555867407561),(547,24202299093072),(548,109379164),(549,59093200),(550,67224265),(551,67224272),(552,34418831568),(553,8142874722520726),(554,125652),(571,52772505),(573,59091664),(575,13484006623175706),(578,4041639283470139961),(584,64317093),(585,16517130656310),(589,34274623129),(593,25012299429),(594,16448426692230),(595,50497613337),(596,99679836),(598,54105771),(605,303881565251337872562369676424),(606,4583551325958077983),(608,4185826977996690084),(609,3826307141745285193),(611,27028967577),(613,32273436840),(614,8330245610057),(615,1173570164624520418374),(616,26328300023856),(617,32400839343),(618,220001),(619,31871319250),(620,62233803),(622,1173497366922792039967),(624,194668),(626,53304491),(628,25854782762537),(631,16523999670961),(632,17557084270255),(636,63036099),(637,123117),(639,7588326858245050888),(645,3377775690813640562191),(646,29493698797129),(647,4367980327575576226),(648,4602202831495201954),(649,62236869),(653,4264464588763184),(654,4602202692570930850),(659,17487022103726),(660,4298823923688474),(663,9023998812868721),(665,6766964745994297),(669,16236078461465),(671,1044117357796921208879),(672,17692237070513),(673,27836125855),(678,8987436147373751),(682,17211334436046),(692,34415407160),(695,6147206445897367066),(697,4602237942708659886),(699,34289608370),(702,59091656),(703,195425),(705,11757088458445326),(706,26335830921304),(709,15973170384008),(711,34282504863),(713,16589365548207),(714,2365785725739809209506),(718,50497638456),(720,572496579138410235064342),(722,9019865664870953),(730,5588935739084911126),(731,4330503394799402008),(733,99654203),(734,8398294788628),(736,47410894940),(737,2291987043023354927),(738,47270111824),(740,26267917806702),(741,13479879285156878),(742,26267917802558),(744,13449173917031486),(747,6677622725193),(748,17626477227198),(749,26267917808190),(750,17626476174526),(751,17557085609150),(761,48059033),(762,583686122888258888604879894),(763,1044189415392566861326),(764,3419218116385339),(765,17624997093933),(766,207631),(767,6147102886848636936),(768,15283962606763),(769,211743),(770,34288006839),(771,1043666891110413513750),(772,29039345305),(773,51034757677),(774,62214309),(775,196411),(776,196477),(777,64072393),(778,4476811401788436),(779,23380884757065),(780,213805),(781,32274499755),(782,215861),(783,49888915),(784,1173497929046903000126),(785,211767),(787,215863),(788,196407),(789,211771),(790,51304494647),(792,13237654822883881),(793,2143575159334322085929),(797,23034067983945),(799,222017),(800,32407392921),(801,185157),(802,203589),(804,215881),(805,7613177733124230),(807,213837),(808,63292120),(809,26267916753995),(810,219981),(811,211791),(814,217935),(815,27026076310),(819,1903478758807142957080),(820,195413),(821,2226893230869478399020),(822,4476742138621983),(823,219989),(824,8328098126409),(825,17626474054327),(826,45659499076),(827,7516303143849202714),(828,7732335187937758230),(829,7444245549811274778),(830,199535),(831,215929),(832,29851475115),(836,4264743096578103),(837,9059939230260928),(838,8400047489592),(840,62245035),(841,14663066137238),(842,99679841),(843,3983403811900484),(844,3429221881669775415),(848,4265430964281400),(849,65649859),(850,63292057),(851,4265089108318793),(852,26267915410975),(855,11760322838567497),(856,26267915415087),(859,25854793257528),(860,51031095371),(861,11759150178277958),(863,8743638052920),(864,8330919845944),(866,8949357889516089),(869,1173570163732780195902),(870,194635),(895,99664443),(896,17555863728311),(897,8459668676468767),(898,34284602015),(900,25949978262),(910,6414433028434974),(928,63292097),(929,3826100919570059860),(933,56732355),(937,6767926818668601),(948,65923812),(949,55939225),(1001,23380887906836),(1003,3529349403376032456254),(1020,63549653),(1030,100466268),(1035,64334019),(1050,26080788114),(1057,70020816418556270830014064233373536838),(1066,32934823577),(1072,64072357),(1077,23376050819604),(1083,49114783),(1087,15421669438041),(1097,28502748312),(1112,8459665843192369),(1116,92599388),(1117,50425503),(1118,8743636204600),(1126,50633409079),(1129,8743642249278),(1130,28947977121848),(1131,115413),(1145,14595412521561),(1147,8330919835192),(1160,8987433864359599),(1161,2180901626364667392041),(1165,51022951981),(1171,28636704409),(1198,8743636987423),(1202,24202298039885),(1207,31858449579),(1209,109353517),(1210,67224271),(1233,14537478889829919),(1247,2365785303046307806370),(1248,17077418046),(1249,2183407246257721926),(1250,7083486392946823),(1251,63292105),(1252,16255839775),(1253,7430443921456),(1256,49888918),(1257,49888921),(1258,4295601049061874729),(1269,11759152459977801),(1299,8600955246923807),(1323,16242528278553),(1332,46743187),(1341,55329740892),(1343,59091609),(1346,4618172045046598153),(1347,41759374),(1348,50497630263),(1374,6019629290723245599),(1386,33611424970),(1391,25854786699831),(1421,8598467235844628),(1427,13218607067193),(1438,49897119),(1441,3806245402736159),(1445,26080788119),(1449,66970337),(1454,17480565716544),(1472,16242539317356),(1474,17487008167536),(1533,8953347644386928),(1534,17479755691560),(1535,7929694120066585),(1545,29966234137),(1546,7858783027546153),(1547,12530342776463),(1548,16448428265639),(1549,50687647),(1550,67224217),(1559,7858783025449001),(1560,1958964517782580133918),(1564,2346093309130715192360),(1569,34418287780),(1571,16036111405223),(1575,16447352950406),(1582,55919769),(1584,15829951401609),(1588,17549555483807),(1591,8949360035687976),(1594,63014509),(1605,215893),(1610,8601229310571029),(1611,32399263385),(1612,1755761185668823014953),(1617,52245128),(1620,50497634871),(1621,213885),(1622,4265433113074232),(1625,6204150064895001),(1627,17069802039),(1630,26267917774367),(1631,9023993136061001),(1641,51304497719),(1644,211839),(1645,196449),(1646,26080785047),(1666,16799275997209),(1667,8668436978551961),(1673,8953351019256974),(1676,14538717854997006),(1690,30247047833),(1691,16792295131186),(1693,32273436867),(1699,8317830203234384),(1708,17484598576826),(1711,4620001785972548653),(1719,8952115276639382),(1727,3320923421903966756),(1728,34553037465),(1756,28639315097),(1758,1118157381336404369464),(1762,9020279622237229),(1777,2291809883942845495),(1782,25952075406),(1783,30249676441),(1785,4257884090161715749),(1789,8177644760806024),(1798,12530342776457),(1800,8601228253153325),(1801,12797943244332),(1806,4257884074858010149),(1817,15828877659785),(1819,45665790484),(1820,26267917517371),(1823,17626462254751),(1829,3804387287785005),(1831,7472301448931359),(1839,16397675028),(1847,34423792804),(1848,4582425771145514654),(1854,16400034324),(1867,25953123993),(1870,120485),(1871,15418974089336),(1873,32931931799),(1874,26088129695),(1875,10915272985439766),(1876,6697629893874318),(1879,34291410578),(1880,34150394560),(1881,115401),(1883,5588619561848549910),(1884,213845),(1885,3419218117958217),(1886,13837351070856),(1888,101029),(1889,26267917515835),(1890,217929),(1893,16519562056236),(1894,119461),(1895,99661883),(1896,17556546614943),(1897,89172505),(1898,53310635),(1899,32932193938),(1901,61165733),(1902,62223531),(1903,125605),(1904,64342195),(1905,64344755),(1906,34276195990),(1908,56732360),(1909,121509),(1910,4263643041263671),(1911,30249664153),(1912,7614211478072463),(1913,13219013931671),(1914,15421656838740),(1915,27028181145),(1916,13041442841),(1917,24204447889481),(1919,34274623126),(1920,67232481),(1921,14868144796296),(1922,51304492575),(1923,1173569881637981285913),(1925,32399263913),(1926,2365785724841891552930),(1927,100463708),(1928,11969020535544393),(1929,213819),(1930,10950731832779802),(1931,577218187782886806533142),(1932,29045898905),(1933,25854794575937),(1934,13353361941641),(1935,16588417872526),(1936,5912387943879447048),(1937,47270113360),(1938,67224280),(1941,7887907310047788),(1943,29764273860656),(1944,28603573653592),(1945,30253334158),(1946,34288812751),(1947,98890844),(1948,51304524862),(1949,109209),(1951,64843929),(1952,17077420600),(1953,49110687),(1955,15971963998856),(1956,9023444998210125),(1957,7332600410621087),(1958,41757759),(1959,51304526398),(1960,13353363512454),(1961,28102444191),(1962,14539469066366486),(1964,997784500822728020500),(1965,51036084316),(1966,26267917808238),(1967,51304526446),(1968,26267917541967),(1970,51304524910),(1971,13449173915696175),(1972,17626476149947),(1973,17626476148383),(1974,8743642771512),(1977,8951425934359621),(1982,25854794575897),(1984,13353361944200),(1986,181071),(1987,2180469699157761759817),(1988,51304496183),(1989,48321177),(1990,64828040),(1991,3811453721503374023194),(1992,52785305),(1995,14868151087752),(1996,16383207118025),(1998,17556546616507),(1999,32405561007),(2000,47270109257),(2001,17557083483823),(2002,4584115652469546659),(2004,16037456470680),(2006,5660817893913539605),(2008,4265432440680504),(2012,8495405637407368),(2013,109376604),(2015,4265430292133432),(2016,30784711859),(2018,8743629385238),(2023,56403482716),(2025,12806293055020),(2029,9024748271529139),(2030,64346803),(2031,51437426780),(2032,4265430291345428),(2033,55636061),(2034,89456220),(2035,4439050556547886754),(2037,8743643553357),(2038,10461492041759),(2039,10878109925932),(2040,24202299088457),(2041,59089095),(2043,23376455571988),(2044,15421656855129),(2045,25953123982),(2046,26332602871888),(2047,41775035959),(2049,15970888681641),(2050,59091663),(2051,11760047558270534),(2052,26129799879213),(2053,16524806555310),(2055,6867784797507851290),(2058,24204447887437),(2059,125635),(2060,125603),(2061,32934296735),(2062,24202298040397),(2065,67224277),(2066,6415533341962798),(2067,922320886059646106759198),(2068,4329377494894428712),(2069,16792295131156),(2070,27836124337),(2072,11758256689549838),(2073,13449173906783279),(2074,50683551),(2075,5569589186680862),(2076,3031988538779652126),(2077,60644523),(2078,3464685946727845919),(2079,6556817215477791),(2080,7472512969771584),(2081,13420730565151),(2082,17552508808857),(2083,17555867672259),(2084,34288803523),(2085,27970078361),(2086,55937177),(2087,14183106921041),(2088,15969947562632),(2093,55936665),(2094,32271340227),(2095,30254926019),(2096,59091651),(2097,32808217284),(2100,59088585),(2103,2183723905607047753),(2107,59060873),(2108,4265429349732920),(2109,27028702361),(2115,28398221296187),(2116,17077410366),(2117,25854794574392),(2118,13838432416406),(2120,32400825992),(2122,55406745),(2123,46740115),(2124,31602348200),(2125,8601228253092389),(2126,55390856),(2128,34290368665),(2131,17211334433939),(2132,16934844335766),(2133,48846501),(2134,16385489084046),(2142,8330250590776),(2143,8456776678957113),(2144,5660817893910927898),(2145,64072345),(2147,99654189),(2148,54361247),(2149,17624997075501),(2150,34279883423),(2152,47410622519),(2153,109361211),(2156,54345366)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25378,get4 s25378 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25378 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58cd286018951558bd52a382983613d952e52c94d60409f8958ad29a4a7895e4a1416305884f1589c55e17656231508532521407332f80720428021587c19e45042436e782426df55f3370819638955970678005541c19644754c715a9d49504d4ee2d59c2678a83f94fec8ae23089fa2b14123080982e23281214f5c7267cc52d72318991463c0f23e9441784c84153e0c1920014c8732186fe7954c8754886f6545496f45181964a848f313583c5177c8f218a8a6a1778c8625b432b0ca989d366c2f627e4d9301193423648d9a3e197dd366cd923e097d201193420438182024886223b80ae5e397c27f8860e1bf8d063428cae6558d9a1ae4f872069e322de4d930119342169904a411920e06797de3649ea62254f831698f8275897dd3e0c5a60119342067920e0438ed6504a119364c7ba06080aa4e8809e48395f25d087ba1eb87aa41290465fa848a03080225518d0203a836213596e216782a21029bc92edc4962cb844120ac7f61bf882a8188cae32e8d06369888e20b8bb520ac7f62c3883e20a8d95329c93613e4b870f188d22baa14d06bc81206b4b77221875a4bc84de6ac499f7f88a123418cae66c8ca64f549271488b850c0d3fa5928b76463830206492d50c0d6764fe964a2dd918e3e18f820c0963211c94c67a195960d888662499d4a13f858a16c96ae2678c6d26fc9be1a24b774fe95d6541969d0c0d3fa5928b563e08f86541969e5aa804611d92d6575918e2019d6633596665a2860e57f96ae212969223d86ee752967616686822dd959635e8d9232b8c7e15686ba0c084fe16c55ff11d850e09655d760e95cb0558bd5541d3fa5928f823e1885a066819e4b5918e23b9b7259996765a495031fc9d754fed3fa463949e4b59502065969d540d6aa222949e4b5806259d54fb4a08bca44985d9527d49e3e08f86752549f3e0809e3e1949e5a7855615a85725ab967658c8b5a56584fe1e1968a02b9ea11e1c8561bd8785527cf863e093fa46396aa2018e0a5aba17e09684fe75253fb59d93fa4b59d2e23b9dde58c96665a793f653153fb4fe9675526df0205753fb4fe80625aa53fb5aa888a066884659d53836c39b960859c31319c6ce2934537319853614e9271319d25615293f9193c7da193815d071c1c66a9823631941c7071824e3194eaf2189381020c08275e4c5f1209fc11a1c3a21a146a31a086a11d7c75e0f3478f14b8ead133c83213345af2d584760eb8b1213388322df9f7e35e878e7aa44cf2c484ce78b85ae317548b39b8046428415760e8bca2068b7a1cc8882035869a5228155524c0625dd548f16693a5522c7c235199ba2139477236868951ccb0e845464752680ff528864603f94a1515c0c2060545302b9bd950fcb0e2c2817550dc5662cb843a7578bb150ac4e20f34b9332b99b235d879e2e4541f27989d655753f71fc870a48d93db2bfa03923fc3ae23f8c594eed8e20129bb149bcb527b3478728486821e1a065013c04e08152132c491ed294cb562944eaf2d583ae2944b7b2068895298c57a4e94073044807275e499f6559eb51e5c1264e8471b1bda03a4848d051a6cb6613e465f1a5862e17744c720688a105cca621ab871905bc65e26540ef507911603b9416064926e3ac8eae7a984c651b941e44580ee5059d6650b819249b8cd651594461bc868218388f622594621ee885e060809226786b903bc4c651b944603b93da05c816e49b41733a09476759942e3358e0a81a945651f93ba1509bc505bc4c651b8e8251d89d603b93da759942e1c3869a518a00a4a0945651f85466f140ef131946e759942e3a094761c3983649b89d61a694628029282515947e2d48a06357879632e816e05c8da603b469b507911620080f21a6883e2de44c7216941e445819649b819e505a06a4ee98364f684f61d293f62d583ae14a82a21318c5635ea012511541f50a946e50794621f8885a3ac8eae5119d7683d942d4f2c85a4d1e1a634251834f28d8e7674faf02b950d326d9b232b8a06460817a3eb469b17c88621d3869a32684f64d193f550ac81a225983a75987321d1944650b945651d860e507946217c8d2e281a0ee51f81560548bca77954231d18bce2284cef275836e2fb499f32c869f327869d1e5ca0618388721a08d5e2678cb21e5886633b541f3ac8eae6dc5413045881206080be055540316d84a94ffd3fe0f883de71e53ff69f83d669c421f087823e6e14c431be8c414fcc6821d3a01d119cb1211991ed4f9cfba3df90924e48e654f8c7f66de539b17293994f2c9aa2e2539f0439dc94e6dc4e6ec822e0859cd676d9b394d4cae20f1469f17c869d4bdc9c60af52f32218d454b8c1ca6bf518332b99b246052832f2a04549dc49649341af4e985b6304403700d82f206b525f6b89b1608b9aa148fc5ce12d52171698476593521321b88567c751eb6a69cba0f89b6d465c7561d78b01460c6c21af879e3294cd702b9e652e7c7d2060483b1258cbd191d48e1d18cd5) (ReplayFast.packedGroup 6 0x414887a206810e19983f26b7466718f8156414463f41785e2826904e0208fde0118e564e984fe18f8eae419463f0208fde0118e5616281863ea8f6e2d58b121178d19020c4f63ea863e41388de22e87663db8af641785e283190521fd8dfe2168d8e36189aa33f888e1bb8666209848211f8dee3aa8116020a09d209d05e7a09cba2ce90661748bc670f8a72415466741785e2179844a1248b3a3aa895625a8666403476780b905e1168b12178a0c647b905118fc01e23783ce3ea905e22e876640b863e3db845a0eb9c760028eaa0759b060728edd18fc01e23783ce18f876640b88ba1f1c1de1e9da6e81583da0f79b2118fcfaa2d5905e1fa84962128ded175c6ee825a09d171c1ca6b845bb04e863d0fec60e17c8d2d0fdc85a46043eb1f9895e2cd43b715a83fa0ed960a15c856a0fe83b658383f6158959213f880611a82590edc3f6158856a15c8cd60ed85ba56681025848bce1d183ea58695f681188a257695ee21c8b1a58087de13345bb0fd88060ed856215a857213f85ba11a85d62f385c5175de02171c25a58545bb3a083010edccd6158856a15c83b6567958e5669fd656243b733583f6155856a15c84fe75983b656b8c5258643b70fd84fe201846a0968b120fd846a2018102155856a15c95b257e95de21b860e25783b62099f7d133c6f2183874e21785f21e943f715c856a133916e155914e158914a13f83f50fec4ce155856a15c84fe17183fa453916e0fdc3f644643fb15c856a15585c60fe95b211585b90fec5c613f9f1236a89aa2c68b521fe885a36586ee15a85563148f163c483fa7a595a24b295a50fec39a0fe45c7133856215a914a1fe8556560958a52085c62bf9235171cf0e3c292ca101958d133c10e158856a15c84fe133959e566818286c88ee7778092563958620a9591133c4ce12783f916ed21258644cf7c583f9119c81a7788b79118cf1e1bf8f250fec55615a812211883fa3a28f1206d81c216d92e1118c5722dd43fb0fc856a027855604883fa6dc82b2074802284b83c622d88d227e88aa16e9c210fec55615a857213f812216f85b607483fa11890f21148b49118c4563149b2607293ad0fed16e4ef81ca1159b250fdcb1a79c8d9e65592363149159048c3f604883fa13f857215a8556529911a3149485101d69686c43fb048846281a8ebe752412311883f61d283f20b681e20fe8122114840612b9b95101c4061d283fa11882da114852a15084663c19d49119cc3e0fc8e0a2f1818a02b84661f19da22d9833e13c8ae60f2446753994ea53b94de2168b1225885d5101c74a0fe83f211882da04881e26ec852a150840613d94f1101dc7e3b39d490fec74a0fd84fe15c855610184520fe440744894f20408b6a3138da27c443fb15c84fe1d281e20fd83fa4518102596957e10188063118d567be43fb13f874a0788c5a3688c4e0eb83f9118c3f61d28dc204084623be8b121718eba078846613f857215584063c09ffe3b244671718eba1d283f6370846206d81ba1198eca13385d22c744671718eba1d283f6370846206f81ba07084f21198b6617399323c04b1f133852a1739381171c1be06e80aa15a838e0d144cf078852a6e985b66ec44671d283f6370846206e9e8671f85561f18eba3c0993217281ba1d29e867b585563ae8f0217685424e643f723b874a74b810e384846611481e23048b1217183f222184ce5358fae27487fe5378d5635a886e1838c4631283f609694f22f185722c793b90fdceca0fc84fe58883f604894f233c8bc66244c4b3b283f20fe84fe5888c3e04894f20738bc66e444cf0788b5614a83ae13383fa8698c49304dd2e53b9c2614a83fa5048c4a31388326558da2316962d171c74a74b810e384846607882b23048cbe23b85c5175c7064f845c72659d966dd9bbe17185d66ea82e26e04cbf0438e120fc982e5434c131d2845274b810e384846607883f232f89967658c12206881222a966672b9b9e2f485720484467191948611994a1599c1ba3ae81e21149ba1598c532314cb1a3148c59597cda632e85591c5c95e1c5565b2c68b1255f4a7f2578a7d595c60e1c08a068039eb9086c21a70d564355d806254f4c533149641592c58a75256471d188f5590c1020eb9d6d210cb12210563f2c6892558cc81a508562f0439d2e7729d9e53c55171be89d62d49eb62818b9235e433375983313e0d38e575459f02a859d2fbc10e160433354a83322228bee0019dde58c4bef0cc8b7a2fb87465494bef169833229695d50ccdd660cc95265a99d660cc952644a962e001952e06492861d1952a225848a20187ba7a682590ccdd665459d6658b800622289d62fb9286335951a1be8f821918a0e0db833229e8d3a34f8cae66c995635d873a1e794d67b2818a162952d3e0dd662fb928658b80067a1858e53594b21ce8d7a66c99a654b859b16696792fbdd6644a962e3e043331be809202a8bee191432f0cc832e062563b01190b958bdd6644a888a54a962e)) (q (ReplayFast.packedGroup 6 0x2d589d61a0a02a1c68d061e498d632b957921bc3d219cc63e0ad43ef0f482b60fb863f01890390fbc3d202082b60c28e0605987f627c81962d58dea27599061c643d30ad8136040430b0ad81020f48136178a09a0408432127898e125844a0f482b605a84ba02093e60c292123dd430b0fb83023a48f5e1c18309175c8de007849615983ce10e43d30ad810217583d212e816a18f87f6178a09a64b93923dd8f662eb8f5d18fd632007909a2f193e61259435175c10258c85e282682b605a84ba64b843243f84964f985d605d99b627442b704080820ad863e19c9632399886e228c6f6394486f178a09a39796320fd8e651f1d3ca4b246730ad863e36d8806040808239488663a08bf2399463f0ad810210d83a222184ba1d69ab212bd83677285722f187ba1768e9644942b704084ba1d682b621e84ae131ce0a6ac44af04082b6830808223588de23288ba39b8af282e8e4e69d895e74a8bca2908e7e2819d250f4c49610c42b702082b63998e6e1c186710cbc7f6216a04d0adc10260d84361318e960ad800a23788ba2bc84ba00783d21f142b7040863e77287d615c98360ad8bba805832e12b85d90adc10227c84c63a584ba235a06a0ad88ba2378af204098ea07585ce1749a0a7088dc5131c10212e87ba772846510dc1024e985b610c410304084c621b84362288b4282e8e66221890a06185ae3df4b43018a0ba40e48a321b87f6040843613180822d288a22d092ca1c1903d2d0c7f680e819e37a48a32da8b422284b6b34299562149d9d2d2c7f6178a09a01e85d6828895611d89d23438cfe2ce49d380e8b8a40c443721b84c6040808210d89d264b87f6067819a37a8db64b28186341a10e38749d310d84c604089d27598dfa0648e662218186242cb6a426443721b84c60408b4a64b9d663df890a2c4903a21984362d0906d10dc4367674b6b12e875a2e39ab12d2c86e131810202089d22d2819e3744b4b140845e2c487f617888ca005819e785874237a820a12c8dbe21586f64b293e26e68d1e08b9e5d274d92e131443710da11521bc10221b909202084c62748b4241e8b4a64b90a12d2d0921c18b8a34299561ce904121bdd66131c86e1314b1f0439add21bc87a12e875a6ac810221b81563799022201a0c240481920338e4e361818633f95be3d7486f2c78102020860e2d2a0c2522870221b80022578e5e4e18e5121bc86e39d907a4108b56219873a05993f12d2d2f22d28b6a2e980c62274b6b4e887ba03188952d2c18206287ba2e99e492c7c4c65a984ba21e8a4b1d69ab1131c10202084c640890161fd80023938a4a40a9c7236a89aa4b29009292d022216819e0618de63d78b1211785d635049d30678e15228c19e37c463b0678e1d131c08218e84c51aec0aa543463b1bf885a22844c71319039133c50686044c702081021bc868242487fe183800239984c606080921ae8cb632e8cfe3699c72426818656f8f7d131d0921ff886e1ee80fa0498f7e2c484ce3a5906d0a8c19a39d410304084c63fb8a4a0a88e4a0008ffd0a8ce9e3ff80820a88bc23fda0ba06189623f58f561ff860e1c089d23599d8a790863a0168de282da0810a8ce9e3ff85e223288ba00582a2226a0463788fd62648086820896a01699a9292cffe18f8b1d131cffe02084c62d28b1e2168a492d2c6f63f64a4b3ff90062c38b5a1fd8d9614c853a2da44c704080823ff8b1e1318fd62638de23f58ffe2928fe62d0c80e3a54a4b0618fda3d586f62d244c73a78ffe1bf9f423438cfe27481863d54103020810237884c63fb8a4a1789e163f586fe4f28b412dacf561638f192d0c5e22e2a09a3f94a4b020810237884c63fb8ff61c18ffe19cc7f6216934622344c73ff887a2069a6a0008e4a04381566b742a33f684c6226a0461bb87463f58fe68378ff5040c08217881023fd9e163f582a23fb8fda1d185e223788ba1bc88f68208af273c42a33fd8fda1789e163f588561bf88a1040cffe0a88f5611a81022c48672296880604b808221b8a4a69d8fd61838b4212a98bd292ca5a3ff808282e8fee1c1885a4f842a319c8a5a3ff84ba02088d62328b6a1889a762c7858e3c682b62928a0e70382a20014b6b3ff88063f58b6a0618b1d2dac082296a0ba3fb87063ff90062d68a067ae8daa26aa03a3f646732968ffe02085e217989562578fd682e807e3fb86721c1880e77c8fe52d2cb8a3438cfe2534b1f0008e492bfcb7e6559e61228d3467d0487360d949d167d3a21678181212c38e58943fb28183f918fc4ba119c8d623783f32dc92f1020d05e18f90660208fde0fc8e561198faa0618f6e16bc50216b446718f90661198b66199c87a35143f30fc8dee02081923f7463f0fc8dee0208fde199904e2128d8633f863e417484b199904e209c86225447671fb8849199c5e282f84670fc8dee02084663f7463f1229471119c19e41443f302083f2395800241743f318f9052206887a043a1520fc8f6e1e5818210784650fcc63e) (ReplayFast.packedGroup 6 0x53c9b60b0413704e9a79040db666a583de7224097155a191020c52249b40170c284f60058096040814e0c2808217881362f38fba1fd885a0658dda64ba09a0cb8f9d04dc1362f440830c2814e005809604080822f28bc63ee84363ee8fc21c187f6216888e3438cfe17595123d3430b0058002025414f040830a05380163ee8f9660e87190c2c1020538f960668015053c14e040830a3ee80161078f9e64b84370658dd9107c096040830a3ee87f600585e20658dda826885a0cbcfa275d8fb10c2ce82053c1020538fba00585e223788ba06589f2376a09a083d8ea1a8414f04d8017025820e040830a376814e3ee80164bc8b4e0cb8f96122841e061a0c23d38fb22c4886210cde6e845441f0c28466005432f0058102053830a3ee88861d684c50c2c4f60c2814e00580960838dfa2018fee0cb8f7e4bc8b6656f919a426432f43b80150c2c30a1ee832e79286662d984f62f5432f0c287ba328430b0059dfe0058b764e8420f0058886043820e0c2832e20684610cbc30a005820e74b810e05388860258fee42690ee4e98f7e6b784fe11787de096430b0058936083c01605381023ee8156232810e221881a85488de2cc88960438886206a1524e8818210780ca78141e332d8da2595414f005888604081e20cb9d2e0538f9e2078309053c1020cb9d2e083862204388860258082178983682693a677284320c28fb21708852053420f083832f13d80960408082376885a60d8f4e2c4846a35086f63e841e300581020788f9616e810200581e23e580961fd8082178810e82693a60608fb213f8092214832e3e79fe220a8d0e3f48cfe06195be3d3432f2d28095078c09602081e20cb84364018b0e2168e961ee880e3f5899e1608f19118d0ee6b744377a1832e3a5880e1ee81e2178a09a18e92f22d380961fd80822c3885a10d84627a68d9510dc99e24990090cbc1e22228bda10d878a23788ba2bc885a0cb90ee7a1996e3c3478b10d88de22e8af222281e22f6832e7a18f1910dc1e240190820258d9221492f22d380961fd808245c92c90cbc08223588ca0b68a122959d35078cb664bc401f0079da102eded6007c7d677f40170208792399832e025801e00580ba38e87f6178a09a2288e5e8688b8902ec7923998096020878a392886e0208102390879239981e20cb878a10d80162d98a9a19289e2302857e82280ba38c8a9e2078e4e1bf9cca68782fa714486f39f8b0e2288476360443717890a90cbc7920cb80810fbc3ee392432f39988a280b8e6636d85e21e09df239741e30788db610d80821e48e6639b870602587f60408e420078016216888e34199b27b08e7e192832d078c43639b85e223588de22ea09a27a81e21a8caf274c443702087923998e6e1c185e210da09a39788522e28d0a3278e5207886a110dc10239080821e48e6639b87060258db610d8bd20078016302832f38e8b1211a832d10dc0821e48e6639b87060258a023948436120832d1e4e0c2025878a39281021e48e411f1c5223ab479339788621998b6639f8b0e11da1162248d591e2c10213d8e411c6c1923764673218996d16ec19e37644af3728f3664b8f1d10dc6f6215878a1e7888e7c28d750fbc19e36d42b73c885f23c741e32758e51025c1023f282b602581e24248bee39d83ee408898e0668ffe12784310fbd0420ad81e242487f221585e28269d7641e41e302582b641081023f2808223288ba0fb8bee4088e7605590b20788f8a69a85763ac899235290b202088d623290a22908a062599cce04d85263ff41e30fb90221519bc635290a1025c2b60408fca025909221e881a0788e7604390ee24d9add0fbd92e82e41e32de874604d95d5025c0820408fca0ad8f3e025904200583ee39d80ba178a09a3cf88de23288ba005819a3ff843200284962bc8eb20818f8a07899fd0fbdd2e24d8ffe42c90ee58f8f89025c092025950e39d42b702082b64248e160408fca065819e39d8ffe15598364e887ba3a588de22e8af241e8f8a385912603c845669e42b738590421a09d668308efe4089fc641e89e618386f220085f21a79eb232385b9040c2b604080820fb909219c871a39d843660d8f8a2d5a06a4108f3e14a84ae1e190b112bc3a212b471b0ad83ee424808282181662d585e2826907a1d387e21c6904119cc2b60fb90922d58082178904219c81660658e16826907a1d387e21c646730ad90a20fb9092020904239d843638587fa4b28d0a65587390fbc1020ad879219c82b61e4810212e88d62378b724bc83ed1e4ce82040467338283ef04d8e75083c10e384414f00588ca08388ba127814e26481d607b8ea23ad8e8e637899d0f4c496380430b4e798362c742b704083d23a086721fd830a0ad808206587c637a43d30c282b60f48e060fb83d20c282b6040808221b87921fd88d622e8bd227a81960598dea374852e0418b562758c0e1c68dca15b98d51e4c08221b87061fd83ee0f4830a0ad816604089f20658bd237a8566))) (q (q (ReplayFast.packedGroup 6 0x59b889a14687165e043775f381e25cc80de4cc80ba5b4818616b966d078c89e037933207895e20ed9679078c0de4cc8e0a5f4983a47f83767fd818a07896d10ddde025f280de4cc8e0a5f48a0a0b68c660dd96d243b855659b85427394377037933278097ca38297d228282da319983a47f853a73981e3158966259b40df1b0973203791fe20694221b0973203791fe078871a5f441e35f297ce03791fe20688762d48b0e7598b7a5e086ee1cc895e07897b9037d7ce134943a1b09732123889a5e0805a25a8e82265837622780de6714377123889a5e084d250e896a5f28996716837654d448f134943a1b097322f28bce5f497ce5f28b0e201848e2588b4635699561959535134c6c25cc800a0e68e822428bca5f497ce16f84f627d96d222a84d254d490b5f388aa1209cb91c0c70229f47f31fc87fa5e088ee47f47c326197811b4c58a2d988864e8801e06287c21b4483701e8909200c80220d95e1200c58e20048371ad88034cc86c301197cd1adc6b62808a0a28497ca2e797b91adc6b61b097c51adc6b63e191fd1adccd65ee9d665e0860e2818da632e8b5220086b61bb8835281cb526698b9a59b84fe1e548372de8b9247f848a5f346c32d4885a06791fe0438a0623ba1b22e697825ee8a1a36a46b71ad86c220d80927838182049966d2e4deda5f34a0713f93a524cc93244041e30788a061839085256cb527ef997919dca062d488662758b9253d440713a895a21342932838d4d025c0ae290829202584050d9c23211c846e445429328a8b9d025c8e206d88be070809602b87362e78292038839e06087ba1f4812604386761289dd22bc87a50a4cb9e02580ae335a1b2049810e06282923de909640d8fea219996d0a4c0d206d81ba0a483661288ba20868e9a0678db92e8c1b60708ba10a4c0d206d81ba070801202194020a48ba32a4a0320bc409702b8a4202584052e7c0ae2e785f52e5d696060409723881b622f945202581ce02b818a16d8af61e94b8308c964d08fdc6a6db823e67442f30bc9c912ddc3c622d92d50a7c29e0c146171279f150f5daca6ba82ca6d2438301e881e32598ba18542f30f59cb90a7c9f20f6829d00dc2f20e08035290c5ea2904b6b2da9b266be82526534b6b2da99a208e99892dac24654246db17985ea1b680151b7c5e617a80161cd86da0cf8a3227286dd119c85e119493b2b3893a2b54a9b321954e54c870a5464a431798a9a0054a1f28c8016287497b290897a4ad853a4db429f278829e2a5ca9668e4b630b19c3d2d7dbd60b49c152c7dada2a89af92a6c7361b749f32a689f1290c97a4bb49f327c9ae1134c16614f84d1110de7e11044d32d684d23079d85134cb1e134408f0238a412d3cb4e04e813e65a4b4f64881426934b4b538853e4a44b4309881d12ccdbea69583da6f84b1f71282ca7364aa30b182ca6d94a432909ae52a6dbe66b082ca6c64a9727882ca68f478b4ff878a6914a670b49a95290dc460b39bcd0a7c29e0b18a41295c8b20af408f0239b2e0b19bed023c2ca0234a4327c83e26928a230b39a5d27cdc3a6f249e36949a4a0b49a35274c2ca7759a95121c566121498f2d78ada2ef49671168d3114dc53661c493344185f244249272f5889d242c81e7a348fb1b686de28080922e58ba123cc67e1b648a32d984f110cc8622d4848a2c384310f5c3d66db436b11b836a16c46772a58aa219d4893224852214992a9224d5de147932d21bcbbe2a78bb120ec7de3fc9dea7fc87e21fb923920ad11e1189141204cb5e2d88a3a4df47932d78b62288937d1e2db260f69b091cec7124f68739089c5660898ce51d7cb82223438712483851d6dcea1739c990e9c4920e9472312080f269e471b2f29839089c49612185da0898151199c11620e465f2048ff118ec7621d746232689f110a1c28676d403724c8035175c7aa0368895170c7aa56a45bb03a802105cc69605c426b09a9741160c96a49644c7244919512bc4d61e944671f99e210adcb5272f426b36497e9089c26a0894173119862e3228cc605c41f700581f61cd82b50dfc85a13142b707d837e3d1801617985ea1b68a020ad8f2e12b885a3cf84c71fd9ffa7af44af0ad8f2e07d801617a85e61b780ae38c8a5a06584ae1c28f210adc01617985ea07d872e1b68a0279a8f4622e88f63cf8f2a2c39ebe1fa88623678da275c8cfe1da8b3625587220ad41f73c881f63cd80163cfa0c28348f2a2668f1d07dcf2e07d8f1a005819e0668dca3eb8e3107dcf2e00581f638c84c61caa0960658dc9131cf1e07d8e323cb8f221788196372a09a1178f2907dc01602b83b6062406f01b81f5121c1162ed446723e865d118c45a484445f215950110dc40a23c441f68980150dfe08e005432f82480150cac4860df42970e782950c2c7fe318424b2179eb1090c7ea544423311d8a65089c03e0ca42230f79b6d086c222086925e08982326bb4223088824208e824a6e042236a89a9e0959aa9086c2160888219) (ReplayFast.packedGroup 6 0x128582670405b570977e5c993125d4973e2d4854a1f5404f7f985f5012d3024c58a124a94027074804a0688ac22af8ab22f0887a0e580261d288f61758b7a759804e17f8d02016862e24c813a6a2405b73d9b420b39bfd009c04a2b08abe2a78bce0099b5a0919ca62de84b5009dd660e5804a2b08abe2ac8a9e21e8b7a22588f61ea87b21ee86e606085fe34080266869d0a03f9b45009c87a340888a0098422685862e0cc40271ab80260c695ce4ac805a2ca40ff70082ce0c680fd012c1a22b08ab22f0804a1d2887a0e585d63409d6623d804e18d863207185fe6fe82ce73b41c76cf88f617f404f50c93b650b852223d8eae509404b093825e0688ac22af8a9e2f08bce0e5804a4ea9b1e61e9b4e013863607183126cc41c71069ce254384b1012c396093825e0688ac22af8bc201281c661b99e66c4804e0b588f608d42d70c6831e6b29b2a1068c0d08dc23625a805a2de916908dd5d257695de2de8432455404f21e88162c587d2013404b0e5824e097823606886360b58bc22f3887a01299d6677881620684b2106831267842d70e5835a2f08a5a22286ae1c78cc233e885e75983320b58c3231b85b213f83130628891068c1d2068402770280266ff41a721887ea35f41a30c48bce0018ac22af8ab22f0839617588f606981a210984220c6831e0c59c0273084da0ac442367a9a220b38c4668043170e584260c68316108442757095c656e88621fa8a21108dc0a0099d6617f9bfd0c5c5d631141a750593b25068002284925a3359405068c24e06899e63119d666b2831a570896a56d41a3097824e23d86360688c4675999da56d971a5ca97260c59179068c636296888a1ab871e33286d675981a206997265ff9711012d83e67599de012842610887910c4c1d20e58ac22af8ab22a78bc22f385d623d8c3a0c488c2311c87a3404313001831274782ce6d64c3b505941a5029ebe21890190c4c8f6093825e67c9b4e18d9d6656d971a5ca97260c49179230dc0e0939ad122bc8ae23089f92b3cace1c286f65c54c2303981cd307e05251a491b2468d212b3d71e1bc97491c5c0c62b3409b23785ea1c58099304c23205c847a4754c0f81d82012fcdf1a12a45df1a585dd078c9e64bf409b17981e100cc032026403729c80350bbc2ee80a4bbb08481d12edc40e12847c311d87c1052d2fa05297292ecc47611b946d2ebde4a22787ba03181812e9c846605465b19691f12e8d1b601891a12e7c7420e0473f1cf80ed2e4d4925ce4b67470806247547ef03c87ee7fb4b470009d3d2cad15a01891692c9d3424d885f24cb4b0743490da17c90cd2a5c92e4d84a1b286956a275953929fc9da27997e524bc92e4de4a232c38b522bf49e32a589e20b18a2129ec0024324a6b61892fd28ecb521f9914228e913d28fcb521f994ee53a8a3b2c3895e2bf4a1b27689e65f54a172d4876508ac22a6ae4a0b1509f11281c9da2799205261ccd230b497727689e65ce496346a8d85256cb522d5970d24bd3764d0899a4cb48eb5dd89d65cf441f00580ae290841d1bec6fa33b4367219951505cc5a60d940270098171217ca6a23a46c315986c11c6cb661c6469f217869d0a3c28e25d464f207864d242c86234448ff178807123ec91236648eb0c68a15071c05607148a705594f921dc0f2317486f31d87f31a087f1204c5e617a81e119ec812786416319e816223a480300587361b647f31bc8b051f6cc3a31c47d7284965e819470327587011f0c47243940a300580a1057cf4207d8021044c112019815d1e4c7da013c8a6013428f06e81b60a3475f2cb8b6615f886d063ded616287d6063471b16284f1177c92e177471728f801628e47031c48a791afca7a34e8d3e32b995635c86bd171c9e6256435f0d785c51bac7362c946c312584391adc0b276a8351158c1662d6853e23e45571e48b29134c85a2d5875d123d08241f80210ddc2ce71841e31ba8015037c3765cc81e25f488020dd97321b0933207897d203797c659b8b1a216819e13491fd0ddc48e4cc83765b480de5f1983659b84625f344d34e984fe04381e25f483765b48b5a03797c61fc88ee86c87c2365448f0dd96d207897d214f80de5f197ce122dd863088dfd0edc53e0598b5a23f437713d97321b0933207897d27a186b657841e307893321b097320dd84f65b443775f380de5f1885a07893321b0973206591fe0dd8bc65f29392767966e363866626a83b50ddc0de5f181e24cc819647f86c25cc9392089966d078c1e247f97ce0dd96d203797c64e9859612241e307880de5f197ce0dd96d260d848b118966d0edddf65e043770dd893647f437713d81e303797c60679731037c37607897ce2f097ca2f29732037933205586d247f96d21228cd6759859a5ee97821c095e10ddc0de4cc97d20dd9732777983613d91fe59b96625b443775f397d2200966e6698da233f85a60788bd64e397821ff9511078de025f2983a47f81e25cc97ce201848a0dd97d22d48802)) (q (ReplayFast.packedGroup 6 0x4cb86926f7966900bc33253c956627f8b56361802d092c14613d8bca256824a492876646b9811092d4fe759872d051c02616f804a46b88aa75984f62f385ce174888a0928312479814627689f61c7848272c41472c38b520cc895e2bf886205194e10c4c24a2d4802616f804a46b9d6613d8bce2f2831227689f67f19eb635e8d8e32b8cde11c404b06280ca0124473276853276980de5e896f24d7870e357853e5fc873273143131b89141092e0ee00941470cc9292257943d027c866435824a645883e7e74027051809e11c80262f595d61b581860c484210edd2fa4c4899a4c14313001844a25d89f652b413704d91d1051c09e112802622285be13d85d22f29d6646b89f60c487720ed87921e5814612086351dcc44a222877236287962a580625b880de0c7920d1dcc88a20693a67cb8a9601896e24e4967d0edc8aa759844a22283b61e5814647984821c7cb522c387722769c5e2708d7a36199b233f9eba29b8b350edc8aa759888a0ed871e335967a8128a4e0ac82e91c7c4824798b521c7886200b8a2235e8b6e66c81762e843b711281510c4dd661cb83b65c197e25ec980a7f18312767472f5fa97b65c3957e604831248d43b711283b61e5814614c895a1cb86e31d9956114cc8aa1b9920a2759cd90edc44a05485321b89fc61cb83b514cc8aa48291b646489d614c9cd90edd29e558833228f83b6532479311683011dcc79a42e472f2768a751c7c45a46146d73a9964d194d41600092590d6d24a0d6920d182ca3a0cc41472069f2d04dc4825dd409f11c802604d809e05581465dd91d200088064c381860c08b125ce86d22199f7e5ad41477598afa0278136097809e009847204d88aa7598156222842207389d621989c23638cde17f89f673f99ca29a814604e80621dc9761108ca7a47540ff03f977d073d73e00092fd027c09e04dc02621e85be13d85ce2f28152182813660d8c3e21c81ce29286d65fd865222a9c760eb9d6610896d91b5d8225c19662490413746b802616f85ce2f2860a05484f622a875a1b5813660392465c2876504dd99e04d81a648a46d7608970614f9371194e036194460b46b86e20549d6622a84f61c791e61d6999e1cb86d6559860a5e946d71b58b491cbc1a604d914647d860b276895e72c860a72a471f05488aa13d875a1b9895a1d9935e604853e5bc46e71a090e51b8c04a03181891b5c9621954683492853e46d45874828046434455b27589da4a280465504473169802611c8bd6169825d11cc5a600995d6156802611c85a675986a6000920a275868216146a743487c24398b6e85e468327d9d66169888a000865a482870e1a088f622a9d111a0c37a27d9d660368afa22a9c5d11cc47275989f6064869e276868223d88aa17f99ca1959d1273f8d8e18b8cde769931d1a0c9da0de86811a7d28a4a7962a85e4683036998204e9a5d161d63a450455b1698026575855a16185a6009825e335801616990a67a98925191d1b216b9241156c026156888a17546370b59241175d6424a6455b169802613e855a16986d22f5455b009855a0c0844e16989f6175886627984aa18c999606481461b89371156dd6616984fa00985d62f586323028a0206493268638d7a3638cae337855a769934e802935918cd0e2177c04649045d74ce80465f845871698026160cb8e2f544b316188a110cc1924cf44270649371108d6ee83c96c90b5d0e20189205097c6d213e409f2f580270098bce027825e35291d5097c0262f38bc2027977e28596465d8409f0098bc22f3888a027825e4768b7a3e086ee1cb972a03f97425d5950e1a08ed602484225d9425f22280fe5d0938e5ca825e2be9765097cc2e75c99163568d86253802e59490ee5ae409f0098bce1d1889675988f6027824f00092fa4c192fe2d4825d009cd4a2f0824e0098bce492874622581924de809f335809e0b5402735280250c4ccd211940272f3831200942b71ee80160ad404f47c921e45a87d648240270938026591938e2d4874622580e21ec80920139fc62d490e648b920a47c914214985f230589e635e8d8e32b99b232a87f22e686a64878a0223c44231fc869e32c441b2d48b0e79b9e350d6d1ba47d914648c898648d431f2d58765093c24e0c5cbce0c4c746335809e22582d701280161ee84fa0adc4d613785ba51d85c1097c98600b424f35282464e38bc201190ea1d188f617f936222a8b2603c9a85091cb0e2d484761d1889623d87de2cf8d5a655895200b823721980dd071c7ea0ad41a34768eae47240ff4c580625d0405b2d990c9013c1921d9935d009c0c2009404b4e887ba22540270e7802500bc8622df40272b08bce2f08a9e2ac8abe00981d20e5887a2229d6622588f601387aa1ee8182340804a016802e03b800249492721f19261016d9be64f99c264699720c682ce191402f2259d6623d85fe1ee81822de805a12d817264d9226663999a664802e177405b000896a433932e10c931d012c05a00092fa) (ReplayFast.packedGroup 6 0x59878d0e9c4862f4430b54e806255b41233458bd9015c0560099559015c0560c28005015c4f6015929253883a6061859a52f949614a830a0019dca15c8122308800a25995610c2c30a06791350e9c30a44d9596559830a44d80564a4983659894bd0c2c0564a4950e02488ee02b951e03783a621b954901cc6160484057558800201c805652f852e13d94e1015c0de01587f613d94e2065873a44d83d25574073000885a015819644d84f653881661188a5252f83aa1b0405700095661fd80564ae94bd015c19644d849655880561858749015cee23b98072547896a1ff80de054805683b955a1c2a03a3438cfe32486421e7830910cdad60c39ab5028c0a20d4442f15291a5109c116110428f0a39241100c1b680c87a5028c0b202843ff201848209643fb19389950edcb0e2c29e9d0e9c85621480dd0e0cdce3758df61188e0d0d9dffe100435b0d6849212791890d6d10e12593d108ad3c212590f9087c96a50f4217085835a0878229085c35a6538216658435b662821e6be434f48e90de01892010ccc73e499431721194410a3c84648140b72488ae20a3409b00580b222e809901bc0b601b42b703481510a4da32341406f186806d09ac70a7d0424f1ed8b223fc424b1c9866d046e1b20468095091d8326238ac5027c396027423b0848c11073d2161b541c70098be1068e0960e0416f13189ad04dc39a04840ff84886ea06a80b228c807676a842e0d340cb06aa122186808502ec19a81b409f28c86b61ba404f20c882e133404b07081be1c68f9100ecbe202e402f0ff9b5e08e9c55009c03a009888a60e804a13d928238288aa01389f600b85d674c89d6037912e0c794d900bc04a01389f600e928222a8026865804a01389f600e928222a84f6009983a4ba809e4a089f622a8e0a4a080ca037802e2fd96da57a9da62d581662b7402f226889e0059e4a1ee87b64a0856e0e388a61ac83a600b85fe05b81d224a40cb00f9d31027ca0674c404f5a98039012c02660e91ae7599e0222786ee032804a5d8973e475972623a809d012c02660e91ae780804a032889e1bb9d6601380fe16191f227583b503fd1ae0099e0201280ca013889e1bb9d6610c8192275932a027935d013c02660e804d032c04a00991ae7809d6603f800203240ff00991ae22a983a00e847672e84aa19284f9032c24a4c3406b04f89e1016c86601a403b009805a22786ee81192ea7809d6660e803a13d872e03280de60286765fc40cb285920a490921e0fe91f100ec89e1bb983a00e826a49298125ed8332608403b00e8a16037980a0d997f100ed83a00e406b17c87e67f28769016c05a009a04622a84f660e9e0227d80fe01a80ca29f9d3103fc0de5079d3101ae04622a823606981c674c813e2818609016c026811804a009983a222805a09a806a0189d66780892d016c04a009983a759824e4798236106404b0098bad00ed20a792880a20585fe22a922e65f91f100bc59219e4027009802e00e80fe0128b7a1d195c9012dd6646f91c2222805a475804a33584fe471860e04d8bc216691d20a4915104dccd647191da2c38c42474964606840ff00e802e2229d6603f8bc204d816a0008b9207388ea5c9870e0278afa5d841377598afa00b803a03f8bc204d9d66097824903fc02e2f59d6600e802e222874623d831607380fe09180622859761091c0fe093931104dc12e5dd930e04d973a20181861b488660c09dda5ad4237218823500ec02675982b600b803a57582460d685861a98046222865a275870e2be83b71aa922d0d6d5d62f58632061804a0c0858a1914333275809f03c809d0add1ae0ad431315f84450adc03a759819209188aa00985fe0ad812e1f089f615680d2717837a1a742b74c9935a4ce80f258d4247009804a00e802e2f5858a13e403b3528bc200e802e00980560c5874623d88961f782464d88002604424721882464de87c243a80f27698bfe21d42470008192492406b48c93625ff9811013c426490403b00e802e160403f27689e64ce403b00b84fa09183121d18b7a00b8b8e23d833214988aa225802621e80d200f964e12a9c9a1689f3e13785c21ea84060ad89be00e403f00b82460c487462de8b5223d83321498896759802621e803e7f180be8568a024068b9900fc5261ea80be101806a00f8192013403f0d19d5200f808501ac7ba1ed82b6135803e01a84b610f43334398a164d7424700b8b8e0918bd50c4c02e2e383162f542d76698362268424b0ed92fd051c94a0d4402f00b84f62f38bca16f80265c29b0246b804a22a824a05191ae0b596ee48a935a120853e1d642d72228a160b5424b60892422859809051d80e1d9924500bc14613d8bce2f285ce092802e75991ae22a80ca27689c23638d863378cfe0c49c6e27d992a0d6431348c97a61208d6d032d14653c831e559402f092814613d8bce2f285be00980562de93a61bb94fe22a802e2769d6601d80ca2708a960c486623a1944d0c4cd8627f96ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1c830a001819a13e9b723c086d238940570c2805604d80ba001413701581360c284f6059912205f8b2e20a417f13d816605f913245084f605991220c287f637f8d8e26a92ca44b417f01584f60598442450802e01584f6059912237183660c2846237f911e3639fce26a826a44a4167015830a0658e2a1fe81360d9802e216927e7678d8e26a9e460598b2e05f928a7f392ca4a3417f0c292861c29289059c30a065927e49e8462114413701c896e0c2405701c830a015800660d84f604d94ce53c846255f4137059983681a85726348ec27e98eba04d82dd059c072005a19a3c1405701c830a169819e4518dc6370964a13e402f0c280561f8802e001819e066816605f90ba44b84fa0c2858a007818a280809202b91320a492c905fc17e00b80060c2819a23b8e2638aa0f505fc0560c2802e001819e0668166222817e4a1912a543893602b8472535417f015830a00b8006067845e44b80560c2845e00b8006067819a059830a222928a543893602b8472536416701c830a45192a223b9546117952d00bc1a200b80723c08f060c28056551845e83d952d00bc1a205988aa13d86661b083d208984962cb8116220863a185874a07483fa76585d200b416706880560c287e2216817e13d816610f8eca3b394da11794d6090a02a4b294ea1a194dd090cd0e33f824253b41671d3830a216886a52a80ce0fd8b560598d7a3638cf63378cea1a394b505fd39e05f939e49e830a118929d068c05601c830a0ff914655f819603c92a221081a10ffc8aa01583fe449848611981c210044870158dc61c88efd0ffc30a1d3885a21a98360ff90ba13d912237f83f62d5816635e8d8e33d8cde33a868e44b43ff60d830a06584f60ff44670159126119911e0c784f652a44670c2885a63484521168b1272e88762f1913e6568eda6348441114dfde0c244430c2912e06592890d9d5f20c241a360d94cd04cddbe430407301c813200181a260d84f60d994ee59894c90d9cb520c280722c3821f1208d19068c21e0c28072065929e2c3927e041c48247b40730688072087912214f81060c2421f04c84f600141a301c8dc23718132001830a42e9836531911e44684f61509122041c48a450407301c805604c800649d81a204c800601c805613d9276087a07e0418b1a04c800601c805613d9276185874a62e9fa63b284520d9421f01c805604c800606bc1ae38998b904cc072015830a169819e066844204c821d110c44245d90b9110c072015a09a17891763899b71087d11e068cec23b19b7104cd9a6367995634a830901cc30a01c800608781a204c90ee067867244741a3110813304c81a24a7444308793a613f8bee43b80720018b5219c950e02b830a52094ba1e194b5087c30a222821e110846654388ee02b84732a683f5119c072001821e04c830a1f895fe4a7444301c8006087850e0c28eae587421f53b81a301c80060c287e2214841904cc072001819a0c2407304c807254a813206880720c2817613d94d504cc13219981a20c2819608781a20c2817613d91210facb522149e1d05dcb0e2d6816614f81763678da27899d7233f8fa67d6a115087c466068c13260d80724a1866642e830a4a784c6463417f13d927d04cc4f605f81a252a83ea08781310fac53e14e927a81a948104cc17e06894aa04c9e71068c1a20fa8b522c6830a1f888521108d961bd94d9110c546588a06a49f41a301c830a1f88852110888e34199b231694ea53583a21d081a1110c0720c288521d3886a1bb84723bc8ef654994ea5548c5a1848d9e110929a04d9e95110cb5a2c6844111cc6ee01c83a20fa81a30c28ece3b294d65379e9649f81960689121110c10605986c6158421f2c394c905fc44252a807252c817e49e88ee0c7911d05fd4aa2d6830a1f888521d3886a087a07e059847222389ba34187a23018cf6326817e19f876e52e44733b08471110c0720c287e22148b1a0fa8eca5358b52110927e1518196365912211cc6ee06844430fa8b1a0c287e2214a06a5888d961c494d90facc5a04ccd9e65580cd01cc1320c2885201c9df634199b20fa94ca3589e0a528a06a4a743eb0c2888a2e380722968bd204c885277d8d0666c98364a78466354849621294a104cc30a214807277d8d0e33f8b0e0fa40730c287e2214844201c84720e8845e1218b8a131813244b44c76458d8620941331bb874e71b876a04c86262fa448734299562094473110830a1f888520e88b5211c929e3be8efe60da06a53294a22c68542365899e1bb9e96555447301c84677f68309087d5060c2407301c84f6087830a1179541087c30a1f8845e18594da087874901cc4660c2845e60d807252d44670c2845e4a2444355d830a22285a6211953d0ffc31e49f430b009956e1108eea3bb96964e884fe0c2913a0ff95720619dca77f94c200185ae539430b3ba8eee0c288ee5439b7254e952202480ae015954e1fc8cb275c8465110c4424a5430b0c29295110c06254e443f) (ReplayFast.packedGroup 6 0x1582f60af405700189f601587a617380ba6af405717285d20bc404b76a8c01006c16e0b0401301c80123fe8072004801a37784820488196391804a7a09001006c072004812223888be0068af64e984fe8618fe20159002012c18601284623d440570fa9e9d006c072004800239140130158122222807223881be00681c2067801205781861c68382043865e84680a60248fc641d901e02583f61bf9059029c12206781c206f8012057871a222807204d81860e0810e84688e21978056006817e3dc8f5a02583f61bf8f69024c12206781c206f8012057871a22280720618382043a11a100844a015801a1188b123608096029401380c8072048819a04d819e2228e7239e8db2850a186396816606380120f784fa06e81c26e381be6f880921328baa38b830e723401300681ba07080122109cfa38e8b56045831238f418f13e81be06d81ba02484ca2ea8e2e10c9b69059c1b60709cdd057c12204d819e238801a0048e1a19788ee1239026117904504dc122057819e23881361978e0d04dc1220578b522e3888a01c88e206d88be0708b0241d8bda04d415f21687f6106413773e8222724409306f81c222840830b19a45015c122216816601580923ef81ae3c480820db819a38f817e14485b231e89aa77d8f9a06788ee3754093048819a01c8122059805622281be070809239a8f321c681362f781d614890ee00182d60c0409301581be00681c200480921c688a238b84fe15f836e0018e3a276844e4e54093048819e01c8056216888a00680122f7818e39e8e1a057950e3eb836e02490621c18a0e00189da1af418f048805621681d60208e2e43b996e3c240830db85222688081015c12205980560678dd61ae818d015c12201581aa0669e8639e405701c812222281aa2f7819a7a1885a0068012015857665b8e39015ce6a06a88da06d88be015800627b838a2768e220729b65075c1b6070844a1e241ab06f81c212c416706a812206781f6059859a08385ae075420f3c28302373810e543a1b20248f6a1be8f61075c1d61668f3a427844e2d5885a0db85b27dd8c6d07dc12221681f616b996e42b41f706a812206781d607d8e1a1228e0d07dc1aa0438072048888a2f7819e07584ba23688ce167858e80c8a4607d81be06e9c1e6f0830e74d41f707d848a1638f3907dc01a0048f8e163815d075c4fe140850614381d64e98e19075c166373948e3c241ab07d812206a81d606e81c208384fe1408e362cb8116111420f0488e6a22280722f8812206d81c280c8e720bc84620ca8e361268e21075c12207581f639e848a39c41f70668121075c50a1438e7906bc4763f141ab0678db1068c10e349418f0668e3d05fcfce0598f4904dc1be07090a61c68fbd048c1be070812204d802605f8e621c681663ed8f7a16b908d05fc04642341672cb81ba0708596049844504dc0720098fe9048c0720098fea4258122149851a1438e623de90ee3ed412340da11242340bb0889a9902cc46e07283726b8405706f81ba015407301c88e223688be2bd89fa00181be06d9c21026dc160b19c6101ce03206d85ca07087a5015df4a02c834500bc016019a12e008401700b807200585e28268e9683087ba86c805500bc0ba01ca0c2026802d02ec00601c85e28268e9620380ba3798dea09a92e634240bb01c8e961ee800602e8d0a6558196005a1b28638e5102ec0723a5880e1ee801606580ba86c8e4d02ec0723a587ba005826a86c8e51026c0723a587ba23588de13d9dca0fc4073009801617a807202680ba3ff8fe63f6845e3f5813621f93d62f68a0205940bb02e81f6048813701c8be222e88d627a88de083412300585e606a40bb04d80ba00581220118e5202b8a41048c136200813602e80720058a020488a2a059c09a23788ba2bc80161789d060599d1a0df87267b9416717888de22e8af274188d61a589fa74c41370b688d623281362918a0201c8be222e89ea02680ba1fd885a2378af200585e2011816641c903e39b9d0674c86962239d1a34286ce655818e0338fc1059c0461fd80160db819e0598e523eb8de9059c2ee1c0413720486da01c8be222e88d627a88de2bc801623280ae1ca898a297948902ec09a01c801617888d622e907a41080ba27a8be24289e922759d0217c872a40840bb026801629080ae0a8409b41b909200585ea00b903a02b8a862909016266908901cc01601c802e81aa19a107407301c98ea23588e601c88ba27b80ba2f4809a0ae80062378af200585ea179a05a0779c2102ec8de22e86a101cc32e179801606a841e07d880228083a21cd800623588ba27e813601c9042037904a394900a1fd84c60df854a33a862a0ed4073216800617889e601c93f602e84f63ec41371b788de22e8af21789e160759c2102ec70a7c34073408902a10b8e4d015c02e01580020fb40578218e7500bd09218f8e65001c02e015800649d84f601c98ba0c2885a3b2843e3b04073015802e06b800700b805682685e2)) (q (ReplayFast.packedGroup 6 0x58129008c01600840a70e88071016c02600b805a5f780a64d0920e60d967e2c4810613d96e1029c0265f7802e065920d016c05a201802602980ea4cd983681a9672579846a150825903ac8061208cda0d040a72c3805a2d4821d016c02e009920213d91a2118848a45f853e60d90d100bc61600b80a603b402f01680a604b800600498ba03a802e11284964f383021fa865621881a63638d864f789aa3378cfe055876a2ce835a17b89562578b8a4f186ee1d440eb029805a00498ba03a80fe0018026516845a276890903fd46a517815677787ea51e92ba49a40eb01680a622280ea169831503ac0061fd845a2c489da2169f61016c01658c80a679d802e0048b9e03a8496112800608d805a74b833203b98de03f80de49893ce171946503fe116356995634aa18e512405b08d80fe51f946250b805a51140ff5fe90fe6379f7e34693ed03ac02e1259e7602984f64e780ea49893ce51893924fa40eb13d802e00483a279d88aa12580a604b80ee2f19c6a112800616d875a0579fb67079c9212f82ca2428229019c4da135829d00bc1520348016054806600498ba18581d27c8a12a13d802222a810a03a815a1eb807201291ea16f80fe26b841627e802e7e040ff0438005029c0fe08480a503fc2120e880fe199849613d81d205284261768112250a1322a482be05480be0d49c65044c0fe12583a208481d2052842a00bc01612583a2176842649d866600485fe07488aa054a12a01980be78e80d600b80860ee81122a288ae0d48205044c92a2b28a1e62740ff13d801203f8bba04481ea0ac85ce0e8821205b802e085416f0cd833a78f8a5605b89424fe416f2649dba2b1415f0058a5615541132ee80fe17383a2084815e0858112051415f005801283d80d600b83c622d88c6234899227e8ad5051c20222b8245044c0160048bba0e880fe1739b7222a85b6084811208f98c203588ae24e41130d180be08540ff08481d20e8815e08480fe04483a2074842a0e8816e054a12a01980be0218145044c27605440ff08481d20e8985e08680fe1ea811205b80861768a920d240ff08481d203f83a2086801205c811284c817e02f82be0e8816e0d1417f005949905cc74201e88fe19a411308481d20e8815d03fc3a2086985e1ec87d21f387be24f8112193861e03f815d05bc016004855203f815278e802e04283c605688d22ba81671eba14d057c01600482122e78152706802e2dd8219052c5be2da801600480661538666157982a045856600182b200885ba02f83ba05682fe1ec821a84c8b7285385f613b810f04389f1050c3c61e9413708c8172505411f30f90ee0f28719031c4f676e408b0059d4900cc39661a986603680c26c499de3409b266b0808a2a780c66c78d361ab831a0348bfa00c9935031cabe2a79b162179b1d02dc892052409717384a101cc0060098096286807260d803e05780a7074805501cc0560748096001807216d802628680b60159d82002849e1dd8a061ee81964e8811d01cc00602584f602980720eb805625181360098a1a03180b6176814207482b215a803e057c1961858a05050c0062cc82ca70a4137025800604d85be17384f6029802628680c602d8056050894660d803e0658a060548b420e941432cc82ca71284be70a41370159d3a048c4f60af40c713d80c602d85ca0158096009800628680a6065811e60d894601c83ae1159c75047c09600f8005031c09600185ca015827e0548a0502dddbe015409701589f6025805676f84f6015a15602d409b0269cb102dc5ce27d9cb227d809a13d8056251983616f85ce17489f600985a67179cda6829c120b881de074890e748861602d9d120319d5268a817a42f40b729c828d026da920f69c85025ddbe74c408713d8049015c4f601540732768301015c0560e68056172800602581ca01c82b603485d217289f6009800602182ce2d38a05021d4ae443910644480da7a44057001809601c805627d89e20f89be684d85ce76b8ae24d4800e125849222a8ff2203808602682ce0b49966281409701c89f6001809602d89f21738b1d02dc09617285d26c9409701c89f6043809602d85d26d940b7005805627d8072043809668f9b624d498362b8813e11280266bc811e650825220e82f602d8c1e44390fa1ce9105047c9f6015807204380966bc9a3e6d89dae4d4800e2b8813e6b3844a02f80d667b9a8e0b99af22bd88aa247890609c9b560218a722609165043c016112801200181520349b7202e409701c800627d8a06050813e64780d22784073015863a27d800676a81ea0ac82be23489c650a811e384804a0e385c2025807261d810e056986a04f8a05043c9f661d8026125810d025c00604883e202585ce0bd9911048d84a0b4984d025d89a0b498c501cd84601c405701589f6025410f0018a1a281819600f40bb22a9c21029c9e627696d9025c09602985d21e240a70a78005025c00617285ce024c3062c783de2999a6501cd8420124057) (ReplayFast.packedGroup 6 0x1e9805e2408036708812a005814500dc0ee01788b276680aa1e9805600982ba2f680362f840ef766805600480260a988aa05284fa2f68be223e8a92302898e01998ba12a405f766805602a87a6017828a04a9dee051405f76680aa1e98056004802605b817227382d261f988205d8bda2f88aee01780ed05cdd9a02a87a6015801200984fa05f8bda2f88aee2a9805e63e80ef129897203b84da708414b015817100dc97e00d4057766814a16f84f617380aa00487a60bd808a0af805502addc602a85ce13d863a069a1560538049069c0aa05285d20019dc67669c2102addc6009800613e84e22a08be22ae8a922a980aa70841770129c2105cc0262a0415b473804643741170568116308416701187c1053d8ce62083e2614403b00e9c3d052caa601c414312b8141051c5d27d4412b2af89dd043c8aa12d813672e40eb74f800249980e781c865100eda620f69c29007c01e00e810e067930d038c0ea11140d700980d601181724c893361bc8129035cace00ac02a4bf40bb30691ea001800a13e8c1a1e984e602884ae27d80262a280d602e9e7e2ef8bd9035c9f62a2800a13e80263028bd902ecb8202340a30539dba027c4e21e940330728031010c0265d69da6473403728b869a7d184a5003c8b63fc400b00283a227d400b03188fa00280e677584f60ef85ce00383c610380be035809e00185a6010803671a82c670740376bd9b5e6ad803667d40436d49c520b19c05003c0e677585ce737400b03983be003800a0aa81fd003c0e677580ba0ef84f605983c601c804e16d85ce00b8012027800e07b90fa43d81760eb814a62d98b226b82c1003c8ae0828042051800e0388a8e028417743e90f614b90b5059c0e677580ba0ef807201385ce13d802600b89ce124809e0aa883a07f8a26737840e07b90fa442910644390b608d874e13496861a39d0502ec8fa775816600180ba04e99760b19985059da4204e9949039c8fa13d9dba0ef9dd61e983c660d806a47a40bb69882c6695409f13d890227e83be2bd9cde18e991226b406b00185d201585ce01c8bc62ab8aa613d802e2a285be00988fa22b83be01a87a607f800e1d883c60398a2602380ba0d483860d2809e02f81e619b861e208842a639982624c40bb0ba808e02e8482069834e457914e05d916d02ed16a56b831e580408f6fa8b626c8406b23e83be0f387a5015c5d200185ce27c85be01a808e13d8056278809e0f69c220c180ba18182f676b8ae20598ff101ac06a023cbc6015406b00b800617485ce27c85be023802601a805a11f848213d897a14d89e20f883da708830622a8ae23fc82a6203829a03581aa1c283d506ad1f6467853e433406b00b85d200185ce27c85be02384f601a86e5069c48242f403f01c803d02bc57e02b403708b8035066c02e85041930ec84a902ac1de77580a9063c2f60ae418b1b289bd04dc23a04d418713a92f505fc0262208bda6214173067817247786fe47e41731c286f6478416f6bd9a620f79c29052c14a6a041637518ae210d93a1057c04681e415749892560c790b5052db360f79c8104bc0264998046503412b009934a0119749049c0264cd80465cd411f13881e903fc39a0e780fe00f800503fc01203080fd046c3260c88189043c03a065801d00ac02a5cd410b436819e4d5403f25d804600f410711384764b6404701184ba0994047009819a0428bb2046819a043810a00181061698026011946e072811e607857e48880ae58283aa147836a1f683e5047c0060668026042804651b8372149939627997d902bcc0a2cb80ae228410b041810e046849a042857e10e83b22cb81fa0048021042c10e066810604685a60098bda49388aa2b484766079802149810a73a83da1359c91041c106009819a01196a1043c19a009810d046c02606681920119239044c9ae24589f9041c106001410f01196fd041c19a169804605a80120098106607867274f98ba600410716984fa011816a0099d3e041802685084c9041c04600997da279844e1459c9658240fb62e88a902bc1160ce844502ac90e2b2404f046983613d801222181062e194d1007c0aa438802600e801e474887213d91b21189241007c04e49180aa438859a013924602a90e216984fa162801e062833e02b88a22b9811d02ac10e17791d1013c10e474863201391b204391d243b83027a1851a4598a0a36b8c7e11385b20d88005013c10e474804e06080fa04983022c68c5a3688c4e753404f481804e04391d21438b5a02b921a1e180aa459410f013888a169828d013c02600ec03a1698ba65f5403b00184fa01393667a18039013c10e5da403b5da804e00e90ee044403b5da803a044d366043c046605403b5da96060c08512458844e043803a013d76a5be9606141916201385b211d9815013d76a5be960631a8c6e31599560139d9d043d81a1889769042c8621498b5230a40cb26980c9005c01683d4107005906903fc0162e540ef0058161017c01601740eb))) (q (q (ReplayFast.packedGroup 6 0x2448035011c01647a401b0a0801a0018043172800a00bc00e0058b1e00e8b5d006c282003801601180d200b9886001801a024402f03480be01182822b8816210d804a01d84a6103800600b8041012c0462b8843605880d202f8282001804200b826e2ed4043003801662b9bd6006803900bc00e0d180166e2804200b82c6681404700180160a0800e707804602f80d271a82c612a801671a9cde104840e10281820109ce9011c0160a09cde0039c1e01d84a6103840a73a93a60349c6a0b180be010c00e005834600b99f900ec00e0058b1e2a8837500cc01673791ea12a840a1e5402f0be817a16a92a5003c006003802e00c84f601c83924b7403300b89b613e82c200e402f00b8042003818e0e5811a00b9dbe138801d00bc4fa0ac800e0e58071003c02e003803a13e400f22a803276f818600b8016003801213e84da13880160bd8af600d82ba62e8ada12a84b607c80e1003c906244800e2b18ad606285c100cc02e13e803213884da004808a76f801d00bc0c600584f676a82be0ac818622c88d20bd85c20778ff201185da012802e449404b00584f60ac82be23482f622c81de01185da0f0804a10383561c58071012c16e03982d2620987e05d404716d855e050404313d803b00e80420119f16074404700e891a13880ae00e800624684da00481d2766808a011404300e80060a1828224684e2136801207480ae02280461f2a13a138a12e0048d0210181d201b802100fc0161928bf27b4403b138801673740332448c35007c01600f8101005c01e01c801e00e9dbe7608bc6005816a17385be00980320749e1613d813200b800601089e601680de482831e5b7404300b816a73689c26828d8e1a0834e06a89aa09a805900ec01e005816a01a85ce01587a6138863a0538085005c01e01c801e01380420078bc617385be17480060059dbe012809a077803a22c8121012c4f603b863a251800676f813207781d2180804a213867e017807a0189a0a70498fe73698f6019407b7129c3e69898a26299bd204f806743690ea43180ce2188b52130a01d018c0060b29bea695813e43989e6016405f0549e7e0989a0d012d89662a82ca640401700785ce174801601a80561e9811e138863a01282b21eb842a0e181161df8155015c2f60484043002801d00cc01e1739dd61e9806a1389db9007c00600789f62a29dd613e803201880262f688fa30284aa07380a2023401f018807a00a84fa0158032005804600789e6017804222a405f02a80e5010c75613e803201e80620098be22f68166220869a093884e13289ca70889f20bd84aa06c8689007c026018807a0058032015804600aa18e36389aa0078756010807e09c85fa309880e2f89dc23b482f67dc817e2aa404374f80024c2826a4be401f009802a8638d8e33789aa2198042041826a1bb87120078aca017971a1fb91bd017de160a580f60ce9c21011c02a7609dbe04c8046279a18e2199a9236389aa3378042041826a1bba0065c680f246f4047009813276f9d8200a804601789e66a49c5e73f80f20de8b06785801d015c026018809e00c805648f8be22f682f60018a2e07482c213e806603a405713e802602780561df8bda1ed84c9015c06201e802600a805600181ca0278032074809627d8aae03280b202e81266909b5203c8cce04240bb009805e43280f269040b307283726bd4097018807a00a805600181ca279803201880166bc80d66d5825608b9b1a6ab840e025402b0098029027c1d202c806200c84b600184fa02780ba7084127727975902cc06201e805600c923e076812602c8005049c06201e8422018923e01e802600c81262d19309049c05611e81964a9800676f835d042c026056403300c800503ac0262f688aa0939f3900cc062071810a04981d201e802604d803203a4127042806212d410b0e781c5041c88e2e287fa72790d9035d23e5c040af0749dbe09e80fe026402b00a8126011819e434407b009825e2f640630098bda329806201e800600980464da84762f68be213e80d63028a8a02b40d7009801262e93564da92d224289e64cd40af00498ba22a80260118bda2f88a9e28b92b60d89c5e279812501ec0620098bda2f8801202b807902ac4e2708407b01181060098bda2f8801200584fa00198ba035810a02a933e117a18e01e9329042c85a1fd8b126548d827d88d5a2799d720378cea0668c82132931a4ab862a144836228d40d700592da4b392c6338a18e4b0807b363881e01e8cde33a85ee6fd40630098bda2f8801201880af62e88aa13e80061d78c0a02b8a8a1389c222f981d1018c0d6005810a00180624c492be11681e22424063009812a5db8062049412b00187e2000973e117a18e5c98d8e20d89aa4b29751042c01262e93060009761035c0263298bd9014c0524e2994618680d500ec03a0b28b3103bc4e285540e76d89c860f79a9102ad35e0119761017c10a4c1405704b815e03940377708789005c00602a801276680ee) (ReplayFast.packedGroup 4 0x4c01676f81d2775801e00d400313e80120008006003801669698566169a460b39a9626b89fa0058002001800e696801269182ce6a589126a64013004800200581d277580fe6a540130048002001800e0059a5a2749a65004c002001800e0059a5a0209a65000c01222a804a13d801a00580260089dd6737804647a8032135813a1129d3e00f810a0009e8243a40230058006004804a13d803674c80fe043401f03f9d31004c04a00184f600680120058756007877e1e087ae1ee9d8273791ea06484d612a84b6044840e00b80fe022802203680c20149d15007c00676f801e1de82721ee88fa00b8016001804a13d801a0099456036802a74f89e600099ce7409d1604e862e433401f0019dbe01284f600380162479dc23b4878a13c88fa12a84b615e802e0e7801d012c01203e801a054801613d804e64399d20039c1e644800601584d6139803e73a884e0129b6e0b182ce71a9d3227d811226c82ae0e58ab60929d06746862e02d40570059cde012c04a074404f00184f600680164e98a6213581a205488aa1299cde012c27a7758035011c01a00599d1006c0060068006775827e76f803700380167079d320b29c69006c01a034802d006c01a0058046)) (q (ReplayFast.packedGroup 1 0x180120068002001800e00591ea70785ca0028039006c002001801a0108006005878a7ee802e0298001006c006) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3689:=zb 39 0 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3692:=zb 39 3 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3824:=zb 54 4 (by decide)
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u77 := (R u94 (R u78 (R u70 (zu 13 1 [12,5,29] (by decide)) 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 (zu 13 1 [15,5,29] (by decide)) 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 (zu 13 1 [9,5,29] (by decide)) 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 (zu 13 1 [5,29,45] (by decide)) 70) 78) 94)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25378 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [31,62] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1383,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3439,(zp false [20,39,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,19,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1573,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1573,Z1573⟩,⟨bk113.1.2.2.1.1,(R (zp false [53,57] [46] 0 1 (by decide)) u58 58),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3756,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3756,Z3756⟩⟩,⟨⟨Z984,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z984,Z984⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2787,(zp false [6,20,51] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [11,55] [32] 0 0 (by decide))⟩,⟨⟨Z1158,(zp true [14,31,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2055,(zp true [28,47,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1411,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1411,Z1411⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,17] [40] 1 0 (by decide)) u74 74),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3570,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1590,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102) u124 124),Z1590,Z1590⟩,⟨bk113.2.1.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 55 2 (by decide))⟩,⟨⟨Z1002,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1862,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨Z2834,(R (R (zp false [9,17,57] [] 0 0 (by decide)) u58 58) u74 74),Z2834,Z2834⟩,(zp true [14,28] [32] 0 1 (by decide))⟩,⟨⟨Z1193,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1193,Z1193⟩,⟨(R u72 Z2094 72),(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z3076 u58 58),(zp false [17,33,51] [] 0 0 (by decide)),(R Z3076 u58 58),(R Z3076 u58 58)⟩,(zp true [22,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [41,62] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R u26 Z1429 26),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [17,57] [46] 0 1 (by decide)) u58 58),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3620,(R (zp false [24,30,57] [] 0 0 (by decide)) u58 58),Z3620,Z3620⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [11,26,38] [] 0 0 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1612,(zp true [22,26,28] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨Z2670,(zp false [3,23,53] [] 0 0 (by decide)),Z2670,Z2670⟩,(m.conC 7 (by decide))⟩,⟨⟨Z1029,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1029,Z1029⟩,⟨bk45.1.1.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2866 u64 64),(R (R (zp false [9,30,57] [] 0 0 (by decide)) u58 58) u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R Z1226 u8 8),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2206 u74 74) u110 110),(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,(zp true [26,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [11,14,26] [] 0 0 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1480,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1480,Z1480⟩,⟨bk113.1.1.2.1.2.2,(zp false [27,51] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3689,(zp false [30,39,51] [] 0 0 (by decide)),Z3689,Z3689⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1656,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R Z1094 u69 69),(zp true [14,26,35] [] 0 0 (by decide)),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2021,(zp true [28,35,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2886,(zp false [17,20,27] [] 0 0 (by decide)),Z2886,Z2886⟩,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R Z1301 u90 90),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk107.1.2.2.1.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3298,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3298,Z3298⟩,(zp true [28,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1389,(zp true [19,31,55] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk107.2.1.2.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3465,(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),Z3465,Z3465⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,19,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1577,(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),Z1577,Z1577⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3761,(R (zp false [39,53,57] [] 0 0 (by decide)) u58 58),Z3761,Z3761⟩⟩,⟨⟨Z989,(zp true [11,38,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2807,(R (zp false [6,30,57] [] 0 0 (by decide)) u58 58),Z2807,Z2807⟩,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124)⟩,⟨⟨Z1162,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z2063,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z2063,Z2063⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(zp true [22,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [38,47] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u26 Z1415 26),(zp true [19,38,55] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,57] [46] 0 1 (by decide)) u58 58) u74 74),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3579,(R (zp false [23,39,57] [] 0 0 (by decide)) u58 58),Z3579,Z3579⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(zp true [11,22,31] [] 0 0 (by decide)),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1600,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1600,Z1600⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1006,(zp true [14,19,22] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1875,(zp true [26,31,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2838,(R (zp false [9,20,53] [] 0 0 (by decide)) u74 74),Z2838,Z2838⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102)⟩,⟨⟨Z1198,(zp true [14,38,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩,(zp true [26,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z300,Z300⟩,⟨Z1444,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1444,Z1444⟩,⟨Z2478,(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),Z2478,Z2478⟩,⟨Z3654,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1616,(zp true [22,26,47] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R Z2678 u124 124),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 61 5 (by decide))⟩,⟨⟨Z1037,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1037,Z1037⟩,⟨Z1949,(zp true [26,41,55] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2871,(R (R (zp false [9,53,57] [] 0 0 (by decide)) u58 58) u74 74),Z2871,Z2871⟩,(zp true [19,26] [32] 0 1 (by decide))⟩,⟨⟨Z1236,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1236,Z1236⟩,⟨bk43.1.2.2.1.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z3232 u64 64),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(zp true [28,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1490 u30 30),(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.2.1.1.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3708,(R (zp false [30,51,57] [] 0 0 (by decide)) u58 58),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(zp true [11,31,55] [] 0 0 (by decide)),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u94 Z1666 94),(zp true [22,35,41] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u62 Z2742 62),(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩,⟨⟨Z1108,(zp true [14,26,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2038,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z2038,Z2038⟩,⟨Z2891,(zp false [17,20,54] [] 0 0 (by decide)),Z2891,Z2891⟩,(R (zp true [21,31] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨Z1306,(zp true [19,26,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3311 u124 124) u126 126),(R (zp false [20,23,57] [] 0 0 (by decide)) u58 58),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩,(zp true [28,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1394,(zp true [19,35,38] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨(R Z2294 u124 124),(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3491,(zp false [23,24,30] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1581,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1581,Z1581⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,9,20] [] 0 0 (by decide)) u74 74),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3769,(R (zp false [51,53,57] [] 0 0 (by decide)) u58 58),Z3769,Z3769⟩⟩,⟨⟨Z993,(zp true [11,38,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1837,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1837,Z1837⟩,⟨Z2818,(zp false [6,51,53] [] 0 0 (by decide)),Z2818,Z2818⟩,(zp true [14,19] [16] 1 0 (by decide))⟩,⟨⟨Z1176,(zp true [14,35,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z2080,(zp true [31,35,55] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [38,62] [16] 1 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1421,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1421,Z1421⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [17,23] [46] 0 1 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3595,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(zp true [11,22,47] [] 0 0 (by decide)),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1604,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),Z1604,Z1604⟩,⟨Z2646,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2646,Z2646⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1018,(zp true [14,19,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1882,(zp true [26,35,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2843,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u58 58) u74 74),Z2843,Z2843⟩,(zp true [14,47] [16] 1 0 (by decide))⟩,⟨⟨Z1203,(zp true [14,41,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩,(R (zp true [26,37] [16] 1 0 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1460 u90 90),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2486 u80 80),(R (zp false [23,57] [40] 0 0 (by decide)) u58 58),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3674,(zp false [27,51,53] [] 0 0 (by decide)),Z3674,Z3674⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1623,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1623,Z1623⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 62 2 (by decide))⟩,⟨⟨Z1044,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1044,Z1044⟩,⟨(R Z1967 u6 6),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2876,(zp false [17,18,27] [] 0 0 (by decide)),Z2876,Z2876⟩,(zp true [19,35] [32] 0 1 (by decide))⟩,⟨⟨(R u72 Z1247 72),(R (zp true [19,21,55] [] 0 0 (by decide)) u86 86),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3237,(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),Z3237,Z3237⟩,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(zp true [11,14,55] [] 0 0 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u94 Z1497 94),(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3715,(R (zp false [30,54,57] [] 0 0 (by decide)) u58 58),Z3715,Z3715⟩⟩,⟨⟨Z941,(zp true [11,35,38] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u62 Z2751 62),(zp false [6,17,30] [] 0 0 (by decide)),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩,⟨⟨Z1150,(zp true [14,28,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2046,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z2046,Z2046⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R u26 Z1321 26),(zp true [19,28,35] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z3316 u124 124) u126 126),(R (zp false [20,24,57] [] 0 0 (by decide)) u58 58),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩,(zp true [31,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1407,(zp true [19,35,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,27] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3528,(zp false [23,27,30] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨(R u16 Z566 16),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1585,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1585,Z1585⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3823,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3823,Z3823⟩⟩,⟨⟨Z998,(zp true [11,41,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1853,(zp true [26,28,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2823,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z2823,Z2823⟩,(zp true [14,22] [32] 0 1 (by decide))⟩,⟨⟨Z1184,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1184,Z1184⟩,⟨(R u72 Z2084 72),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z3047 u124 124),(zp false [17,30,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(zp true [22,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [41,55] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u26 Z1425 26),(zp true [19,47,62] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,51] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3616,(zp false [24,27,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z727 16),(zp true [11,26,28] [] 0 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1608,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1608,Z1608⟩,⟨Z2661,(zp false [3,20,51] [] 0 0 (by decide)),Z2661,Z2661⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1024,(zp true [14,19,62] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1887,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1887,Z1887⟩,⟨Z2859,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u74 74),Z2859,Z2859⟩,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124)⟩,⟨⟨Z1212,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1212,Z1212⟩,⟨(R Z2178 u58 58),(zp true [31,47,62] [] 0 0 (by decide)),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z3153 u126 126),(zp false [18,20,24] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩,(zp true [26,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1464 u124 124),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk113.1.1.1.2.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3682,(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),Z3682,Z3682⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,28,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(zp true [22,28,62] [] 0 0 (by decide)),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zp true [11,14] [16] 1 0 (by decide))⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [14,22,38] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z2008,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z2008,Z2008⟩,⟨Z2881,(zp false [17,18,54] [] 0 0 (by decide)),Z2881,Z2881⟩,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124)⟩,⟨⟨Z1292,(zp true [19,22,31] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3260,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3260,Z3260⟩,(zp true [28,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u26 Z475 26),(zp true [11,19,22] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1518 u77 77),(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [51,57] [40] 1 0 (by decide)) u58 58),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3722,(R (zp false [33,39,57] [] 0 0 (by decide)) u58 58),Z3722,Z3722⟩⟩,⟨⟨Z967,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z967,Z967⟩,⟨Z1742,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [6,17,54] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(zp true [11,41] [32] 0 1 (by decide))⟩,⟨⟨Z1154,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨Z2050,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2050,Z2050⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R (zp true [21,55] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨Z1360,(zp true [19,28,55] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3339,(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),Z3339,Z3339⟩,(zp true [31,55] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [31,62] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1385,(zp true [19,31,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.2.1.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3460,(R (zp false [20,39,57] [] 0 0 (by decide)) u58 58),Z3460,Z3460⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1574,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1574,Z1574⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3758,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3758,Z3758⟩⟩,⟨⟨Z985,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z985,Z985⟩,⟨(R (R Z1782 u66 66) u102 102),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2795,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),Z2795,Z2795⟩,(zp true [11,55] [32] 0 1 (by decide))⟩,⟨⟨Z1159,(zp true [14,31,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2057,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z2057,Z2057⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [17,24,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1412,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (zp false [9,17] [46] 0 1 (by decide)) u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3572,(zp false [23,30,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z583 16),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1591,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1591,Z1591⟩,⟨bk113.2.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 55 3 (by decide))⟩,⟨⟨Z1003,(zp true [11,55,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1863,(zp true [26,31,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2835,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u74 74),Z2835,Z2835⟩,(zp true [14,31] [16] 1 0 (by decide))⟩,⟨⟨Z1195,(zp true [14,38,41] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u72 Z2095 72),(zp true [31,38,41] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z3077 u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(zp true [22,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(zp true [47,55] [16] 1 0 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1431,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3633,(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),Z3633,Z3633⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1613,(zp true [22,26,35] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨Z2673,(R (zp false [3,23,57] [] 0 0 (by decide)) u58 58),Z2673,Z2673⟩,(zb 61 2 (by decide))⟩,⟨⟨Z1030,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1030,Z1030⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,38,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2867,(R (R (zp false [9,33,57] [] 0 0 (by decide)) u58 58) u74 74),Z2867,Z2867⟩,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨Z1232,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1232,Z1232⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u62 (R (R Z3183 u30 30) u58 58) 62),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R u62 (R (R Z3183 u30 30) u58 58) 62),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,(zp true [26,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [11,14,28] [] 0 0 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1487 u30 30),(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.1.2.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3691,(zp false [30,39,53] [] 0 0 (by decide)),Z3691,Z3691⟩⟩,⟨⟨Z883,(zp true [11,31,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1658,(zp true [22,31,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨Z1096,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨Z2022,(zp true [28,35,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2888,(zp false [17,20,30] [] 0 0 (by decide)),Z2888,Z2888⟩,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R Z1302 u90 90),(zp true [19,26,35] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3299,(zp false [20,23,24] [] 0 0 (by decide)),Z3299,Z3299⟩,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1390,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3471,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3471,Z3471⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1578,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1578,Z1578⟩,⟨bk113.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3762,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3762,Z3762⟩⟩,⟨⟨Z990,(zp true [11,38,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2810,(zp false [6,33,51] [] 0 0 (by decide)),Z2810,Z2810⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124)⟩,⟨⟨Z1163,(zp true [14,31,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2066,(zp true [31,35,38] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩,(zp true [22,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [38,55] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u26 Z1416 26),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u74 74),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3589,(R (zp false [23,51,57] [] 0 0 (by decide)) u58 58),Z3589,Z3589⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(zp true [11,22,35] [] 0 0 (by decide)),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1601,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1601,Z1601⟩,⟨Z2628,(zp false [3,18,39] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 59 0 (by decide))⟩,⟨⟨Z1007,(zp true [14,19,28] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1876,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1876,Z1876⟩,⟨Z2839,(R (R (zp false [9,20,57] [] 0 0 (by decide)) u58 58) u74 74),Z2839,Z2839⟩,(zp true [14,38] [32] 0 1 (by decide))⟩,⟨⟨Z1199,(zp true [14,41,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [17,51,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩,(zp true [26,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z320,(zp true [47,62] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1445,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1445,Z1445⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [20,57] [46] 0 1 (by decide)) u58 58),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3656,(zp false [27,30,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,26,62] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1617,(zp true [22,26,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R Z2679 u124 124),(zp false [3,27,53] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 62 0 (by decide))⟩,⟨⟨Z1038,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1038,Z1038⟩,⟨Z1955,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2873,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u74 74),Z2873,Z2873⟩,(zp true [19,28] [32] 0 1 (by decide))⟩,⟨⟨(R u72 Z1237 72),(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨bk43.1.2.2.1.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R Z3234 u64 64),(zp false [18,27,30] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(zp true [28,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [11,14,38] [] 0 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u94 Z1493 94),(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk113.1.1.2.2.2.2,(zp false [30,53] [40] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3710,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3710,Z3710⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1669,(zp true [22,35,47] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨(R u62 Z2748 62),(zp false [6,17,18] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(zp true [11,28] [16] 1 0 (by decide))⟩,⟨⟨(R (R Z1116 u6 6) u30 30),(zp true [14,26,55] [] 0 0 (by decide)),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨Z2041,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z2041,Z2041⟩,⟨Z2892,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),Z2892,Z2892⟩,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R u26 Z1309 26),(zp true [19,26,55] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩,(zp true [31,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1395,(zp true [19,35,41] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [3,9] [46] 0 1 (by decide)) u74 74),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3498,(zp false [23,24,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1582,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1582,Z1582⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3773,(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),Z3773,Z3773⟩⟩,⟨⟨Z994,(zp true [11,41,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1838,(zp true [26,28,38] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2820,(R (zp false [6,51,57] [] 0 0 (by decide)) u58 58),Z2820,Z2820⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨Z1177,(zp true [14,35,55] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2081,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2081,Z2081⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(zp true [22,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [38,62] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1422,(zp true [19,41,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [17,27] [40] 1 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3596,(R (zp false [23,54,57] [] 0 0 (by decide)) u58 58),Z3596,Z3596⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,22,55] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1605,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1605,Z1605⟩,⟨Z2647,(zp false [3,20,23] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 59 3 (by decide))⟩,⟨⟨Z1020,(zp true [14,19,47] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1884,(zp true [26,35,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2844,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u74 74),Z2844,Z2844⟩,(zp true [14,47] [32] 0 1 (by decide))⟩,⟨⟨Z1205,(zp true [14,47,55] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z2155,(zp true [31,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [55,62] [16] 1 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [23,57] [46] 0 0 (by decide)) u58 58),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3675,(zp false [27,51,54] [] 0 0 (by decide)),Z3675,Z3675⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(zp true [11,28,38] [] 0 0 (by decide)),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1625,(zp true [22,28,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 62 3 (by decide))⟩,⟨⟨Z1063,(zp true [14,22,31] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R Z1968 u6 6),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2877,(zp false [17,18,39] [] 0 0 (by decide)),Z2877,Z2877⟩,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102)⟩,⟨⟨(R Z1249 u86 86),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u43 Z2225 43),(zp true [35,41,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3241,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z3241,Z3241⟩,(zp true [28,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u94 Z1499 94),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk113.1.1.1.1.1,(R (zp false [33,57] [46] 0 1 (by decide)) u58 58),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3716,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3716,Z3716⟩⟩,⟨⟨Z957,(zp true [11,35,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u62 Z2754 62),(zp false [6,17,39] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩,⟨⟨Z1151,(zp true [14,28,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2047,(zp true [28,38,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R (R (R u26 Z1329 26) u30 30) u58 58),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R (R u26 Z1329 26) u30 30) u58 58)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3322,(zp false [20,27,53] [] 0 0 (by decide)),Z3322,Z3322⟩,(zp true [31,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1408,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1408,Z1408⟩,⟨bk45.1.2.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3545,(zp false [23,27,51] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1586,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1586,Z1586⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3824,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3824,Z3824⟩⟩,⟨⟨Z999,(zp true [11,47,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1856,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1856,Z1856⟩,⟨Z2828,(R (zp false [9,17,20] [] 0 0 (by decide)) u74 74),Z2828,Z2828⟩,(zp true [14,26] [16] 1 0 (by decide))⟩,⟨⟨Z1186,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1186,Z1186⟩,⟨(R u72 Z2085 72),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [17,30,57] [] 0 0 (by decide)) u58 58),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩,(zp true [22,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1426 26),(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3617,(R (zp false [24,27,57] [] 0 0 (by decide)) u58 58),Z3617,Z3617⟩⟩,⟨⟨(R u16 Z730 16),(zp true [11,26,31] [] 0 0 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1609,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u86 86) u124 124),Z1609,Z1609⟩,⟨Z2664,(R (zp false [3,20,57] [] 0 0 (by decide)) u58 58),Z2664,Z2664⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1025,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨Z1888,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1888,Z1888⟩,⟨(R Z2861 u64 64),(R (zp false [9,27,53] [] 0 0 (by decide)) u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124)⟩,⟨⟨Z1214,(zp true [14,55,62] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨(R Z2202 u110 110),(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(zp false [18,20,51] [] 0 0 (by decide)),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,(zp true [26,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z345,(zp true [11,14,19] [] 0 0 (by decide)),Z345,Z345⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk113.1.1.1.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3683,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u94 Z1652 94),(zp true [22,31,35] [] 0 0 (by decide)),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨bk113.2.2.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [11,14] [32] 0 1 (by decide))⟩,⟨⟨(R Z1090 u86 86),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2017,(zp true [28,31,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2882,(R (zp false [17,18,57] [] 0 0 (by decide)) u58 58),Z2882,Z2882⟩,(zp true [19,62] [32] 0 1 (by decide))⟩,⟨⟨Z1293,(zp true [19,22,35] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.1.1.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3261,(zp false [18,39,51] [] 0 0 (by decide)),Z3261,Z3261⟩,(zp true [28,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u26 Z479 26),(zp true [11,19,26] [] 0 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨bk49.1.2.1.2.1,(R (zp false [53,57] [40] 0 0 (by decide)) u58 58),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3733,(zp false [33,51,53] [] 0 0 (by decide)),Z3733,Z3733⟩⟩,⟨⟨Z968,(zp true [11,35,62] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1754,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (zp false [6,17,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,(zp true [11,47] [16] 1 0 (by decide))⟩,⟨⟨Z1155,(zp true [14,28,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2051,(zp true [28,41,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [17,23,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,(R (zp true [21,55] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨Z1372,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1372,Z1372⟩,⟨bk43.2.1.2.2.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3353,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩,(zp true [31,55] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1387,(zp true [19,31,41] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3462,(zp false [20,51,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,19,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1575,(R (zp true [21,31,55] [] 0 0 (by decide)) u86 86),Z1575,Z1575⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [57,63] [40] 0 0 (by decide)) u58 58) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3759,(zp false [39,51,53] [] 0 0 (by decide)),Z3759,Z3759⟩⟩,⟨⟨Z986,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z986,Z986⟩,⟨Z1784,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1784,Z1784⟩,⟨Z2796,(zp false [6,27,53] [] 0 0 (by decide)),Z2796,Z2796⟩,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124)⟩,⟨⟨Z1160,(zp true [14,31,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2060,(zp true [28,55,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2999,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩,(zp true [22,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1413,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1413,Z1413⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3574,(R (zp false [23,30,57] [] 0 0 (by decide)) u58 58),Z3574,Z3574⟩⟩,⟨⟨Z589,(zp true [11,22,26] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1592,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1592,Z1592⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,17,57] [] 0 0 (by decide)) u58 58),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 9 (by decide))⟩,⟨⟨Z1004,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1866,(zp true [26,31,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2836,(R (zp false [9,20,23] [] 0 0 (by decide)) u74 74),Z2836,Z2836⟩,(zp true [14,31] [32] 0 1 (by decide))⟩,⟨⟨Z1196,(zp true [14,38,47] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2102,(zp true [31,38,47] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R (R Z3078 u58 58) u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩,(zp true [26,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [47,55] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1432,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨Z2435,(zp false [18,23] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3635,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1614,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z1614,Z1614⟩,⟨(R Z2675 u124 124),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 61 3 (by decide))⟩,⟨⟨Z1033,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1033,Z1033⟩,⟨(R (R Z1939 u69 69) u102 102),(zp true [26,38,55] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2868,(R (zp false [9,39,51] [] 0 0 (by decide)) u74 74),Z2868,Z2868⟩,(zp true [19,22] [16] 1 0 (by decide))⟩,⟨⟨(R u72 Z1233 72),(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨bk43.2.1.1.1.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(zp false [18,24,30] [] 0 0 (by decide)),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u72 Z386 72),(zp true [11,14,31] [] 0 0 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1488 u30 30),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u58 58),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3692,(R (zp false [30,39,57] [] 0 0 (by decide)) u58 58),Z3692,Z3692⟩⟩,⟨⟨(R u26 Z894 26),(zp true [11,31,41] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u94 Z1662 94),(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,53,57] [] 0 0 (by decide)) u58 58),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,22] [32] 0 1 (by decide))⟩,⟨⟨Z1099,(zp true [14,26,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2025,(zp true [28,35,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2889,(zp false [17,20,39] [] 0 0 (by decide)),Z2889,Z2889⟩,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R Z1304 u90 90),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3300,(zp false [20,23,27] [] 0 0 (by decide)),Z3300,Z3300⟩,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [35,55] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1391,(zp true [19,31,62] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.2,(zp true [47,55,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3472,(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),Z3472,Z3472⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1579,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1579,Z1579⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3763,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3763,Z3763⟩⟩,⟨⟨Z991,(zp true [11,38,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2815,(zp false [6,39,51] [] 0 0 (by decide)),Z2815,Z2815⟩,(zp true [11,62] [16] 1 0 (by decide))⟩,⟨⟨Z1164,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1164,Z1164⟩,⟨(R Z2072 u8 8),(zp true [31,35,41] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(zp true [22,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z161,Z161⟩,⟨(R u26 Z1417 26),(zp true [19,41,47] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u74 74),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3591,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1602,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1602,Z1602⟩,⟨Z2636,(zp false [3,18,51] [] 0 0 (by decide)),Z2636,Z2636⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1008,(zp true [14,19,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1877,(zp true [26,35,38] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2840,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u74 74),Z2840,Z2840⟩,(zp true [14,41] [16] 1 0 (by decide))⟩,⟨⟨Z1201,(zp true [14,41,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩,(zp true [26,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(zp true [47,62] [32] 0 1 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1447,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1447,Z1447⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [23,27] [46] 0 1 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3671,(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),Z3671,Z3671⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,28,31] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨(R Z2680 u124 124),(zp false [3,27,54] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(m.conC 6 (by decide))⟩,⟨⟨Z1041,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1041,Z1041⟩,⟨Z1964,(zp true [26,41,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2874,(R (R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64) u74 74),Z2874,Z2874⟩,(zp true [19,31] [16] 1 0 (by decide))⟩,⟨⟨(R u72 Z1244 72),(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨bk43.1.2.2.1.1,(zp true [35,41,47] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R Z3235 u64 64),(zp false [18,27,39] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(zp true [28,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [11,14,41] [] 0 0 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u94 Z1494 94),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [30,57] [40] 1 0 (by decide)) u58 58),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3712,(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z3712,Z3712⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(zp true [11,31,62] [] 0 0 (by decide)),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨(R Z1676 u80 80),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u62 Z2749 62),(zp false [6,17,20] [] 0 0 (by decide)),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩,⟨⟨Z1148,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z2043,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z2043,Z2043⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102)⟩,⟨⟨(R u26 Z1310 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2241 107),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [20,24,30] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1397,(zp true [19,35,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3517,(R (zp false [23,24,57] [] 0 0 (by decide)) u58 58),Z3517,Z3517⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1583,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),Z1583,Z1583⟩,⟨Z2574,(R (zp false [3,9,53] [] 0 0 (by decide)) u74 74),Z2574,Z2574⟩,⟨Z3794,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3794,Z3794⟩⟩,⟨⟨Z995,(zp true [11,41,55] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1849,(zp true [26,28,41] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2821,(R (zp false [6,53,57] [] 0 0 (by decide)) u58 58),Z2821,Z2821⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨Z1181,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨(R u72 Z2082 72),(zp true [31,35,62] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(zp true [22,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [41,47] [16] 1 0 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1423,(zp true [19,47,55] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,27] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3614,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z724,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1606,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z1606,Z1606⟩,⟨Z2648,(zp false [3,20,27] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1021,(zp true [14,19,55] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1885,(zp true [26,35,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2846,(R (zp false [9,24,53] [] 0 0 (by decide)) u74 74),Z2846,Z2846⟩,(zp true [14,55] [16] 1 0 (by decide))⟩,⟨⟨Z1206,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨(R Z2176 u58 58),(zp true [31,47,55] [] 0 0 (by decide)),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,54,57] [] 0 0 (by decide)) u58 58),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩,(zp true [26,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [55,62] [32] 0 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u49 Z2505 49),(R (zp false [23,57] [46] 0 1 (by decide)) u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),Z3677,Z3677⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,28,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1633 16),(zp true [22,28,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 62 4 (by decide))⟩,⟨⟨Z1064,(zp true [14,22,35] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R Z1969 u6 6),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2879,(zp false [17,18,51] [] 0 0 (by decide)),Z2879,Z2879⟩,(zp true [19,38] [32] 0 1 (by decide))⟩,⟨⟨Z1254,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3246,(zp false [18,30,51] [] 0 0 (by decide)),Z3246,Z3246⟩,(zp true [28,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(zp true [11,14,62] [] 0 0 (by decide)),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u94 Z1501 94),(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2521 113),(zp false [51,54] [40] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3719,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z958,(zp true [11,35,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,37,55] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [6,17,51] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩,⟨⟨Z1152,(zp true [14,28,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2048,(zp true [28,41,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R (R (R u26 Z1330 26) u30 30) u58 58),(zp true [19,28,41] [] 0 0 (by decide)),(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3325,(R (zp false [20,27,57] [] 0 0 (by decide)) u58 58),Z3325,Z3325⟩,(zp true [31,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1409,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1409,Z1409⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3566,(zp false [23,27,53] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1587,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1587,Z1587⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 55 0 (by decide))⟩,⟨⟨Z1000,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1000,Z1000⟩,⟨Z1858,(zp true [26,28,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2831,(R (zp false [9,17,23] [] 0 0 (by decide)) u74 74),Z2831,Z2831⟩,(zp true [14,26] [32] 0 1 (by decide))⟩,⟨⟨Z1187,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1187,Z1187⟩,⟨Z2092,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z2092,Z2092⟩,⟨(R (R Z3074 u58 58) u64 64),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1427 26),(zp true [19,55,62] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3618,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,26,35] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1610,(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),Z1610,Z1610⟩,⟨Z2666,(zp false [3,23,39] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 61 0 (by decide))⟩,⟨⟨Z1026,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1026,Z1026⟩,⟨Z1889,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1889,Z1889⟩,⟨(R Z2864 u64 64),(R (R (zp false [9,27,57] [] 0 0 (by decide)) u58 58) u74 74),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(zp true [14,62] [16] 1 0 (by decide))⟩,⟨⟨Z1216,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1216,Z1216⟩,⟨(R (R Z2203 u74 74) u110 110),(zp true [31,55,62] [] 0 0 (by decide)),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(zp false [18,23,24] [] 0 0 (by decide)),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,(zp true [26,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1466,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1466,Z1466⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3684,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,28,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u94 Z1653 94),(zp true [22,31,41] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zp true [11,19] [16] 1 0 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2018,(zp true [28,31,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2883,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2883,Z2883⟩,(R (zp true [21,22] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨Z1296,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1296,Z1296⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3262,(zp false [18,51,54] [] 0 0 (by decide)),Z3262,Z3262⟩,(zp true [28,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z512,(zp true [11,19,28] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1567 u86 86) u90 90) 94) u126 126)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [53,57] [40] 1 0 (by decide)) u58 58),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3735,(zp false [33,53,54] [] 0 0 (by decide)),Z3735,Z3735⟩⟩,⟨⟨Z970,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z970,Z970⟩,⟨Z1771,(zp true [22,38,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(zp true [11,47] [32] 0 1 (by decide))⟩,⟨⟨Z1156,(zp true [14,31,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2052,(zp true [28,47,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,(R (R (zp true [21,59] [16] 1 0 (by decide)) u86 86) u124 124)⟩,⟨⟨Z1381,(zp true [19,28,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.2.2.1.2,(zp true [38,47,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3388,(zp false [20,33,39] [] 0 0 (by decide)),Z3388,Z3388⟩,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1388,(zp true [19,31,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.2.1.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3464,(zp false [20,51,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,19,47] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1576,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1576,Z1576⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [57,63] [40] 1 0 (by decide)) u58 58) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3760,(zp false [39,51,54] [] 0 0 (by decide)),Z3760,Z3760⟩⟩,⟨⟨Z988,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z988,Z988⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,47,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2797,(R (zp false [6,27,57] [] 0 0 (by decide)) u58 58),Z2797,Z2797⟩,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124)⟩,⟨⟨Z1161,(zp true [14,31,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2061,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z2061,Z2061⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,27,30] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(zp true [22,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u26 Z1414 26),(zp true [19,38,47] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3575,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z611,(zp true [11,22,28] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1599,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1599,Z1599⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 55 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨Z1873,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨Z2837,(R (zp false [9,20,27] [] 0 0 (by decide)) u74 74),Z2837,Z2837⟩,(zp true [14,35] [32] 0 1 (by decide))⟩,⟨⟨Z1197,(zp true [14,38,55] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,38,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3105,(zp false [17,39,54] [] 0 0 (by decide)),Z3105,Z3105⟩,(zp true [26,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1433,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1433,Z1433⟩,⟨(R Z2456 u64 64),(zp false [18,27] [46] 0 1 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3653,(R (zp false [24,54,57] [] 0 0 (by decide)) u58 58),Z3653,Z3653⟩⟩,⟨⟨(R Z776 u77 77),(zp true [11,26,55] [] 0 0 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1615,(zp true [22,26,38] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R Z2676 u124 124),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(zb 61 4 (by decide))⟩,⟨⟨Z1036,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1036,Z1036⟩,⟨Z1944,(zp true [26,41,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2869,(R (zp false [9,39,53] [] 0 0 (by decide)) u74 74),Z2869,Z2869⟩,(zp true [19,22] [32] 0 1 (by decide))⟩,⟨⟨(R u72 Z1235 72),(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3211,(R (zp false [18,24,57] [] 0 0 (by decide)) u58 58),Z3211,Z3211⟩,(zp true [26,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z389 72),(zp true [11,14,35] [] 0 0 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1489 u30 30),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.2.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u58 58),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3707,(zp false [30,51,54] [] 0 0 (by decide)),Z3707,Z3707⟩⟩,⟨⟨Z906,(zp true [11,31,47] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u94 Z1664 94),(zp true [22,35,38] [] 0 0 (by decide)),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2734,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩,(zp true [11,26] [16] 1 0 (by decide))⟩,⟨⟨Z1102,(zp true [14,26,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2032,(zp true [28,35,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2890,(zp false [17,20,53] [] 0 0 (by decide)),Z2890,Z2890⟩,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R Z1305 u90 90),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3310,(zp false [20,23,30] [] 0 0 (by decide)),Z3310,Z3310⟩,(zp true [28,62] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1393,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1393,Z1393⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3488,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3488,Z3488⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1580,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,9,17] [] 0 0 (by decide)) u74 74),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3764,(zp false [51,53,54] [] 0 0 (by decide)),Z3764,Z3764⟩⟩,⟨⟨Z992,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z992,Z992⟩,⟨Z1833,(zp true [26,28,35] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2817,(R (zp false [6,39,57] [] 0 0 (by decide)) u58 58),Z2817,Z2817⟩,(zp true [11,62] [32] 0 1 (by decide))⟩,⟨⟨Z1168,(zp true [14,35,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z2074 u8 8),(zp true [31,35,47] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩,(zp true [22,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1420,(zp true [19,41,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.2.1.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3593,(R (zp false [23,53,57] [] 0 0 (by decide)) u58 58),Z3593,Z3593⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,22,41] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1603,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z1603,Z1603⟩,⟨Z2645,(zp false [3,18,54] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 59 2 (by decide))⟩,⟨⟨Z1009,(zp true [14,19,35] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1880,(zp true [26,35,41] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2841,(R (zp false [9,23,53] [] 0 0 (by decide)) u74 74),Z2841,Z2841⟩,(zp true [14,41] [32] 0 1 (by decide))⟩,⟨⟨Z1202,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1202,Z1202⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [31,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,51,57] [] 0 0 (by decide)) u58 58),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩,(zp true [26,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (zp true [55,59] [16] 1 0 (by decide)) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1456,(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),Z1456,Z1456⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [23,51] [46] 0 1 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3672,(zp false [27,39,53] [] 0 0 (by decide)),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,28,35] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1620,(zp true [22,26,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.2.2.1.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 62 1 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1042,Z1042⟩,⟨(R Z1965 u6 6),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2875,(zp false [17,18,23] [] 0 0 (by decide)),Z2875,Z2875⟩,(zp true [19,31] [32] 0 1 (by decide))⟩,⟨⟨(R u72 Z1246 72),(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨bk43.1.2.1.2.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z3236 u64 64),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩,(zp true [28,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z398 72),(zp true [11,14,47] [] 0 0 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u94 Z1496 94),(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [30,63] [40] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3713,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2750,(zp false [6,17,27] [] 0 0 (by decide)),Z2750,Z2750⟩,(zp true [11,31] [16] 1 0 (by decide))⟩,⟨⟨Z1149,(zp true [14,26,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2044,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z2044,Z2044⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R u26 Z1315 26),(zp true [19,26,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2242,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),Z2242,Z2242⟩,⟨(R Z3314 u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩,(zp true [31,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1401,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1401,Z1401⟩,⟨bk45.2.1.1.1.1,(zp false [3,23] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3521,(R (zp false [23,24,63] [] 0 0 (by decide)) u64 64),Z3521,Z3521⟩⟩,⟨⟨Z565,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z565,Z565⟩,⟨Z1584,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3818,(R (zp false [53,54,57] [] 0 0 (by decide)) u58 58),Z3818,Z3818⟩⟩,⟨⟨Z996,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z996,Z996⟩,⟨Z1850,(zp true [26,28,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2822,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2822,Z2822⟩,(zp true [14,22] [16] 1 0 (by decide))⟩,⟨⟨Z1183,(zp true [14,35,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2083,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z2083,Z2083⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(zp true [22,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [41,47] [32] 0 1 (by decide)),Z175,Z175⟩,⟨(R u26 Z1424 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3615,(zp false [24,27,30] [] 0 0 (by decide)),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z726 16),(zp true [11,22,62] [] 0 0 (by decide)),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1607,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),Z1607,Z1607⟩,⟨Z2649,(zp false [3,20,39] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 59 5 (by decide))⟩,⟨⟨Z1023,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1023,Z1023⟩,⟨Z1886,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1886,Z1886⟩,⟨Z2847,(R (R (zp false [9,24,57] [] 0 0 (by decide)) u58 58) u74 74),Z2847,Z2847⟩,(zp true [14,55] [32] 0 1 (by decide))⟩,⟨⟨Z1210,(zp true [14,47,62] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2177,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩,(zp true [26,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk113.1.1.1.2.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3680,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,28,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1642 16),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 62 5 (by decide))⟩,⟨⟨Z1065,(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),Z1065,Z1065⟩,⟨Z2006,(zp true [26,55,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2880,(zp false [17,18,53] [] 0 0 (by decide)),Z2880,Z2880⟩,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124)⟩,⟨⟨(R u26 Z1255 26),(zp true [19,22,28] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3258,(R (zp false [18,30,57] [] 0 0 (by decide)) u58 58),Z3258,Z3258⟩,(zp true [28,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u26 Z469 26),(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1503,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1503,Z1503⟩,⟨Z2522,(R (zp false [51,57] [40] 0 0 (by decide)) u58 58),Z2522,Z2522⟩,⟨Z3721,(zp false [33,39,53] [] 0 0 (by decide)),Z3721,Z3721⟩⟩,⟨⟨Z959,(zp true [11,35,55] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1731,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1731,Z1731⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩,⟨⟨Z1153,(zp true [14,28,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2049,(zp true [28,41,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2942,(zp false [17,23,51] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R (R (R u26 Z1333 26) u30 30) u58 58),(zp true [19,28,47] [] 0 0 (by decide)),(R (R (R u26 Z1333 26) u30 30) u58 58),(R (R (R u26 Z1333 26) u30 30) u58 58)⟩,⟨bk43.2.1.2.1.1,(zp true [38,41,55] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3337,(zp false [20,30,53] [] 0 0 (by decide)),Z3337,Z3337⟩,(zp true [31,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1410,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1410,Z1410⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3569,(R (zp false [23,27,57] [] 0 0 (by decide)) u58 58),Z3569,Z3569⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1588,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1588,Z1588⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 55 1 (by decide))⟩,⟨⟨Z1001,(zp true [11,47,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1859,(zp true [26,31,35] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2833,(R (zp false [9,17,53] [] 0 0 (by decide)) u74 74),Z2833,Z2833⟩,(zp true [14,28] [16] 1 0 (by decide))⟩,⟨⟨Z1190,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1190,Z1190⟩,⟨(R u72 Z2093 72),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z3075 u58 58) u64 64),(zp false [17,33,39] [] 0 0 (by decide)),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),(zp true [41,62] [16] 1 0 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1428 26),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,57] [40] 1 0 (by decide)) u58 58),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3619,(zp false [24,30,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z750,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z750,Z750⟩,⟨Z1611,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),Z1611,Z1611⟩,⟨Z2667,(zp false [3,23,51] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 61 1 (by decide))⟩,⟨⟨Z1027,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1027,Z1027⟩,⟨Z1890,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1890,Z1890⟩,⟨(R Z2865 u64 64),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u74 74),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(zp true [14,62] [32] 0 1 (by decide))⟩,⟨⟨Z1219,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),Z1219,Z1219⟩,⟨(R (R Z2204 u74 74) u110 110),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(zp false [18,23,27] [] 0 0 (by decide)),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,(zp true [26,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [11,14,22] [] 0 0 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1477,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.1,(zp false [27,51] [40] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3686,(R (zp false [30,33,57] [] 0 0 (by decide)) u58 58),Z3686,Z3686⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,31,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u94 Z1655 94),(zp true [22,31,47] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zp true [11,19] [32] 0 1 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(zp true [14,26,31] [] 0 0 (by decide)),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2020,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨Z2884,(zp false [17,20,24] [] 0 0 (by decide)),Z2884,Z2884⟩,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨Z1299,(zp true [19,22,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3263,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩,(zp true [28,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk43.1.1.1.1.1,(zp true [11,19,31] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1572,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [53,57] [46] 0 0 (by decide)) u58 58),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3739,(R (zp false [33,53,57] [] 0 0 (by decide)) u58 58),Z3739,Z3739⟩⟩,⟨⟨Z983,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z983,Z983⟩,⟨(R (R Z1779 u66 66) u102 102),(zp true [22,41,47] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (zp false [6,18,57] [] 0 0 (by decide)) u58 58),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,(zp true [11,55] [16] 0 0 (by decide))⟩,⟨⟨Z1157,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1157,Z1157⟩,⟨Z2054,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2054,Z2054⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124)⟩,⟨⟨Z1382,(zp true [19,31,35] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.2.1.1.2.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3433,(zp false [20,33,51] [] 0 0 (by decide)),Z3433,Z3433⟩,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
