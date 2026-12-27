import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s23459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 8855337969871575646252) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 882808885621522444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 1153024870108856362) (lf 7584194661) (lf 7584194661))) (node (node (lf 92918464454789) (lf 83572547584016) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884133) (lf 7600959383852160712768) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078722576) (lf 96766955749396) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846315699) (lf 1153049060304551992) (lf 16846315699) (lf 16846315699))) (node (node (lf 96766755192968) (lf 9371702677753190219800) (lf 96766755192968) (lf 96766755192968)) (node (lf 3422855189) (lf 134155385372728) (lf 3422855189) (lf 3422855189)) (node (lf 794713) (lf 114361021104176) (lf 794713) (lf 794713)) (lf 141303352131776)) (node (node (lf 12617728148) (lf 1144001175226794014) (lf 12617728148) (lf 12617728148)) (node (lf 12886450348) (lf 765690004797243404) (lf 12886450348) (lf 12886450348)) (node (lf 1925315) (lf 1153018272636338212) (lf 1925315) (lf 1925315)) (lf 3490121))) (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 927847081589604398) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 17181868044) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 1153019372953288752) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403045515) (lf 92368640737296) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 8855446071655795523656) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353737) (lf 1153014973027663892) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114783975) (lf 1153049060572987452) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 7084369463003828371480) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 6272532570977943535624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 114361557975096) (lf 1007699) (lf 1007699)) (lf 3293455)) (node (node (lf 319523) (lf 9371810767442782191646) (lf 319523) (lf 319523)) (node (lf 105565935550622) (lf 11811553292) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443613413) (lf 1153035864822644772) (lf 16443613413) (lf 16443613413)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 131954482479150) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 123157516910646) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513093) (lf 8560027918612425900046) (lf 15906513093) (lf 15906513093)) (node (lf 62129722695761) (lf 1099005864239235120) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43433863667727) (lf 7379517363785671557136) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446953) (lf 17181696012) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109380) (lf 1099008061383475220) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139654823035114) (lf 1153052362329145452) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10671546503) (lf 7822284261949826400280) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 16375676936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 129755526299716) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 1026915284114751620) (lf 11274666024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744829) (lf 936838887815544844) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266164902) (lf 8781478932684030279718) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350157) (lf 131954281152576) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 7231970431693979353102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1153049059901898802) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9346855575561) (lf 8855337954478412857360) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446778294416) (lf 140752454975524) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728711) (lf 129753513033766) (lf 1728711) (lf 1728711)) (lf 141304358887615)) (node (node (lf 119309428007061) (lf 7379454321087469649950) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 1153018270757289992) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668568) (lf 6789149506826970382372) (lf 140752589668568) (lf 140752589668568)) (lf 3359031)) (node (node (lf 31338833174565) (lf 8265042157312772997160) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 140748897206284) (lf 1630403) (lf 1630403)) (node (lf 1080992019110232232) (lf 8560081977201117233194) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 9372026947921477763116) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 1071960072789655564) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 8560226092389193351210) (lf 15906726061) (lf 15906726061))) (node (node (lf 110511187435657) (lf 8855121781696298680336) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 9371846814931498893376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448465) (lf 104463537258516) (lf 14027448465) (lf 14027448465)) (node (lf 16443654356) (lf 1099009163311038520) (lf 16443654356) (lf 16443654356))) (node (node (lf 114361021636744) (lf 8855211858086892765208) (lf 114361021636744) (lf 114361021636744)) (node (lf 4093943829) (lf 140751649882174) (lf 4093943829) (lf 4093943829)) (node (lf 729113) (lf 16376004656) (lf 729113) (lf 729113)) (lf 3350935)) (node (node (lf 1302559) (lf 9371765731446508404766) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 1062927584632881164) (lf 69823350956087) (lf 69823350956087)) (node (lf 8929278100447367282850) (lf 6936804524210208047140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127))) (node (node (node (lf 872488965) (lf 94568939110444) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034123428) (lf 1080973869248479278) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 96766553096206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9372026984762366017742) (lf 8781478938181588418608) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624500363) (lf 9371702673355143708688) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 8855446078252865290324) (lf 61026049777679) (lf 61026049777679)) (node (lf 8855446076609906933904) (lf 1098975076034150420) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716105719896) (lf 140753864474686) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 14295408773) (lf 8264961083723387158552) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 8559928836122088685576) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 16376070200) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 1368227) (lf 8855337962174994251806) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656606) (lf 13153894412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547813) (lf 1153051257985663012) (lf 16443547813) (lf 16443547813)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 7600923349557583544374) (lf 33538393350187) (lf 33538393350187)) (node (lf 15839346884) (lf 6494019603950962294798) (lf 15839346884) (lf 15839346884)) (node (lf 13577312605488510992464) (lf 1153052358302613552) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113809185431691) (lf 105562780467216) (lf 113809185431691) (lf 113809185431691)) (node (lf 91882494649641645491191848) (lf 14966620196) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 974937) (lf 96768029491236) (lf 974937) (lf 974937)) (lf 1711434935858593852)) (node (node (lf 1253401) (lf 8855337958876459368472) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 8560027915313891016712) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 17181573200) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 88859811084653856798556166) (lf 8264961092519480180776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557171377) (lf 140748494503948) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161833) (lf 1153024869840420902) (lf 7584161833) (lf 7584161833)) (lf 3375473))) (node (node (node (lf 79790579942186610048679940) (lf 1080969474624847936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 123158724870216) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 8781496933888400261134) (lf 1712209) (lf 1712209)) (node (lf 141303419347121) (lf 140753864376370) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 44531361898505) (lf 9372026932528314974224) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 140752455024682) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 101166478721066) (lf 2023647) (lf 2023647)) (lf 9445881521099197104318)) (node (node (lf 972878684850667668) (lf 774706000413687838) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 1153022668803866632) (lf 106115288604825) (lf 106115288604825)) (node (lf 876647) (lf 6936741473815424745508) (lf 876647) (lf 876647)) (lf 3408193)) (node (node (lf 26940786663433) (lf 11543101484) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 1044931877552914444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960491) (lf 6936777505910978658346) (lf 7449960491) (lf 7449960491)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 12885426222) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 1044949469739221004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676909) (lf 1153049059365027882) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379454313395251101828) (lf 711647909048991760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349391) (lf 8855392024062220468288) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573265) (lf 6493992585651732906004) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023543) (lf 1153025970828460092) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 864774695634190360) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 134156392226926) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 104465550524466) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 10551960982613777367054) (lf 116558836432926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638307647519) (lf 765693303332175884) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258149) (lf 1153022670682914852) (lf 7047258149) (lf 7047258149)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 1144027563506122798) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695947) (lf 129751902421006) (lf 1695947) (lf 1695947)) (node (lf 1144046262788341966) (lf 7674692308155511570480) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9887652990688889487364) (lf 9371720687753653223440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365777) (lf 140751649439752) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990867) (lf 1153019371074240532) (lf 1990867) (lf 1990867)) (node (lf 1693418338057388088) (lf 8781695128555888640080) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3691192343) (lf 109961363914776) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322675) (lf 96766150443016) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728667) (lf 127555966140476) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 3020234789) (lf 8855364983772758523934) (lf 3020234789) (lf 3020234789)) (node (lf 35738356228145) (lf 15972810764) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 1153014974235623462) (lf 7449927719) (lf 7449927719)) (lf 3228003))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 8560054940210190172174) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312604388730732592) (lf 1098979476093993010) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113810124955783) (lf 123154966773776) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030833321) (lf 14161428530) (lf 132503030833321) (lf 132503030833321)) (node (lf 581655) (lf 104464611000356) (lf 581655) (lf 581655)) (lf 14093884496544902529118)) (node (node (lf 10330573028832560988180) (lf 8265096191712208519192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 8560036922513145774088) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 17181769832) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 127004935774343) (lf 123156577386536) (lf 127004935774343) (lf 127004935774343)) (node (lf 869299194305118384) (lf 801734195516096524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132506789404841) (lf 1153029267886997542) (lf 132506789404841) (lf 132506789404841)) (lf 3482023))) (node (node (node (lf 79791760605869320014209028) (lf 1080973874818842696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390292645) (lf 123159127523406) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 8707800029585975410702) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419117745) (lf 8560145035292481929272) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 44533509398541) (lf 7084261376612771282968) (lf 44533509398541) (lf 44533509398541)) (node (lf 133053122240674) (lf 140751649767472) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023575) (lf 129753781469226) (lf 2023575) (lf 2023575)) (lf 141304358904001)) (node (node (lf 1269787) (lf 9371720695450234617886) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 1153024867827154952) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990885) (lf 1098971778572959780) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1062947375842476044) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 6936804527508742930474) (lf 15906726059) (lf 15906726059)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 15033172014) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 134155988697100) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574767) (lf 140753864310826) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1138699) (lf 8264852992934283558928) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 8855365006862502707272) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399313) (lf 1153012774004375572) (lf 14027399313) (lf 14027399313)) (node (lf 974903) (lf 1153029269363392572) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 1008889885857529880) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 846751500762972168) (lf 34638307680279) (lf 34638307680279)) (node (lf 761931) (lf 17181327410) (lf 761931) (lf 761931)) (lf 3178765)) (node (node (lf 999903581552459918) (lf 7379562407478526738462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691372703) (lf 140747420631052) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709733) (lf 1098981674177757220) (lf 15906709733) (lf 15906709733)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 1335342) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 105565330604086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772246155) (lf 6493992582353198022670) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946257) (lf 1098982774494707760) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 1080943082922688528) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 116010288283660) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731860) (lf 7010609506107596963860) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007731) (lf 1099008067020619880) (lf 1007731) (lf 1007731))) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 114358336749576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021966727823514) (lf 127556100358206) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3522847)) (node (node (lf 774711505958748292) (lf 8855446048566051340318) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187619047669808) (lf 792723697592205324) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577847527) (lf 6936777503711955402790) (lf 16577847527) (lf 16577847527)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 109964048269376) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 6936768483318561112078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363561) (lf 1153024870645727282) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 927828394321764490) (lf 7600923328666862616592) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751733905) (lf 1004399484933111844) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827033) (lf 17181212708) (lf 1827033) (lf 1827033)) (lf 141304358985975)) (node (node (lf 84122774184073) (lf 9372026936926361485336) (lf 84122774184073) (lf 84122774184073)) (node (lf 466985) (lf 6789194527430081380360) (lf 466985) (lf 466985)) (node (lf 1585320401457348688) (lf 16376512622) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801)) (node (node (lf 1035920284480454790) (lf 7600923341861002149928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1153027620231119024) (lf 1044928579017981964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789159081) (lf 140753864278054) (lf 132506789159081) (lf 132506789159081)) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 5829855753602429288464) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884139) (lf 139652204838996) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750363153) (lf 1153049057485979662) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 1098992670636376120) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015049) (lf 8855148807692109463576) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825623077) (lf 140752455090226) (lf 3825623077) (lf 3825623077)) (node (lf 5973385289) (lf 97868346441776) (lf 5973385289) (lf 5973385289)) (lf 141304291786944)) (node (node (lf 10671579283) (lf 927828389891784734) (lf 10671579283) (lf 10671579283)) (node (lf 532541) (lf 1153051256106614792) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 6936768495413189017636) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 57728185999397) (lf 123156845821996) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 1062950674377408524) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 7231970447087142141994) (lf 16846250155) (lf 16846250155)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 107212047761424) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 7822347323339725979692) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 936852081955274764) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 1098982774092054570) (lf 7584194605) (lf 7584194605))) (node (node (lf 110510650499205) (lf 7084234350616960499728) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580123812) (lf 7822320312737077985344) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448521) (lf 97866467393556) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 8781713129760258621496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941237384) (lf 6715389545532692463640) (lf 114358941237384) (lf 114358941237384)) (node (lf 4094107685) (lf 140752455139384) (lf 4094107685) (lf 4094107685)) (node (lf 6510288921) (lf 127555160834096) (lf 6510288921) (lf 6510288921)) (lf 3162371)) (node (node (lf 1540250) (lf 100066161770526) (lf 1540250) (lf 1540250)) (node (lf 1564735) (lf 846754799297871884) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 8707664933691781955620) (lf 1925283) (lf 1925283)) (lf 3359055))) (node (node (node (lf 1597587) (lf 900827139132686376) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 954868679756480558) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 1153002877996924942) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735787) (lf 6936804530807277813808) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 7084306408210998558736) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585067) (lf 9372026963314640552008) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085524113) (lf 6567833605142233874452) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 1153052359107919932) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876933) (lf 7379517368183718068248) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 6493893499862860808200) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007691) (lf 127555697705016) (lf 1007691) (lf 1007691)) (lf 3440913)) (node (node (lf 352291) (lf 7600959365160463040542) (lf 352291) (lf 352291)) (node (lf 139650863194294) (lf 12348489740) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906676933) (lf 8781695104366632828964) (lf 15906676933) (lf 15906676933)) (lf 3408225))) (node (node (node (lf 882795696851320965) (lf 12215148598) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128654337392778) (lf 131953610063926) (lf 128654337392778) (lf 128654337392778)) (node (lf 129756332376260) (lf 8781388847497343172622) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129722695729) (lf 1153049059767681072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81604190059559036492267526) (lf 7600878292670588829712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695639569) (lf 14161182740) (lf 62125695639569) (lf 62125695639569)) (node (lf 972894631594852500) (lf 1153051256911921172) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 208915397443676) (lf 140753864851564) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12282224791) (lf 8855301930079440338968) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 17180983304) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 16376168516) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 30239724216359) (lf 864783491727212584) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691389105) (lf 1062939679260966924) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1098979475288686630) (lf 1908841) (lf 1908841)) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 900825489529700416) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477755949) (lf 139650862661696) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297806) (lf 7674692289463813898254) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 1099008063396741170) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175854093) (lf 8855364976076177129488) (lf 26939175854093) (lf 26939175854093)) (node (lf 1080969475564863656) (lf 140748629106726) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023635) (lf 130853024677926) (lf 2023635) (lf 2023635)) (lf 140204578824383)) (node (node (lf 119309428007049) (lf 7822176178857304195102) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719529) (lf 1153019370268934152) (lf 106115288719529) (lf 106115288719529)) (node (lf 140752589668560) (lf 8560036937906308562980) (lf 140752589668560) (lf 140752589668560)) (lf 3424567)) (node (node (lf 22542605918217) (lf 8265096200508301541416) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 801737494051029004) (lf 1663171) (lf 1663171)) (node (lf 1080992018976014504) (lf 8707655929791062081578) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 12214255662) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 140750239547404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 8781587021274110623786) (lf 16175177957) (lf 16175177957))) (node (node (lf 110512261177481) (lf 9371630615761105649680) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 8265069192104676802624) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 123709085573321) (lf 129752305074196) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 140753864425528) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3422724115) (lf 9371720692151699734552) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172407341076) (lf 140752455188542) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 15101272277) (lf 17181311024) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 1071934784021839884) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 11543085091) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 1144024264971190318) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 101164599672846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144046262788374758) (lf 1098979475959775280) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 909820593553129611) (lf 94567664025616) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 91277957943850287122169870) (lf 9371954912317672259668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 696403) (lf 1153018271562596372) (lf 696403) (lf 696403)) (node (lf 206716105719864) (lf 1153049061109858372) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 954846693886673028) (lf 8855256894083166552088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669479) (lf 1153002877594271752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 17181376568) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 1400995) (lf 9371846796239801221150) (lf 1400995) (lf 1400995)) (node (lf 139650796011678) (lf 13959299084) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369543845) (lf 140753864261668) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 8265042165009354391606) (lf 26941055131661) (lf 26941055131661)) (node (lf 15839396036) (lf 6789167509130851991566) (lf 15839396036) (lf 15839396036)) (node (lf 13577312605488510992432) (lf 140753864359984) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 91882494582086001678942224) (lf 14161362986) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 729111) (lf 97867541135396) (lf 729111) (lf 729111)) (lf 1711434935858593852)) (node (node (lf 31337759285257) (lf 9371846792941266337816) (lf 31337759285257) (lf 31337759285257)) (node (lf 466999) (lf 1153011673687425032) (lf 466999) (lf 466999)) (node (lf 1827023) (lf 129757942218856) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 88859811120682653817520134) (lf 105564391079976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197728441) (lf 846767993437601804) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047028777) (lf 8560145025396877279270) (lf 7047028777) (lf 7047028777)) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 1080971125838446656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 131954818023496) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 1098981672701362190) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 7010609525898806263864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44533509398543) (lf 6346391613663047041048) (lf 44533509398543) (lf 44533509398543)) (node (lf 63225610002451) (lf 1004400585250062384) (lf 63225610002451) (lf 63225610002451)) (node (lf 1826967) (lf 103365502009386) (lf 1826967) (lf 1826967)) (lf 9445881518900173848766)) (node (node (lf 7969822186296669536392) (lf 94568603549726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897448) (lf 7231970428395444469768) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 7674611236765148987428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961)) (node (node (lf 57727649128487) (lf 100067101294636) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295834821) (lf 1062946276330831884) (lf 14295834821) (lf 14295834821)) (node (lf 16040960235) (lf 8707664936990316838954) (lf 16040960235) (lf 16040960235)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 864780748853870616) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 13422362670) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 1062963868517138444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218402152620) (lf 8781713122063677227050) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793297612932) (lf 6715326490739862650896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 9371900858127027437632) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178595473) (lf 8707601874500905631764) (lf 132505178595473) (lf 132505178595473)) (node (lf 974963) (lf 7674728343549600366652) (lf 974963) (lf 974963))) (node (node (lf 12013723795) (lf 900803493190025240) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 17181868243) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272217) (lf 107764085456946) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 86441664369572064459407374) (lf 123155906297886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 792714901499052044) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 7010609514903689986084) (lf 7315693637) (lf 7315693637)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 927836092177694764) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1144030862041055278) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 130851414065166) (lf 1925323) (lf 1925323)) (node (lf 1144045712696983758) (lf 8560136023695180660784) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1206988890464952330) (lf 819734300642885648) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 35737416622097) (lf 140752454746120) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728659) (lf 8707691946493453205524) (lf 1728659) (lf 1728659)) (node (lf 206715166064696) (lf 1153049061915164752) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 3691241495) (lf 113259898847256) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 101164197019656) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 129754989428796) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 9371873817837565493278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 1998860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375)) (lf 3309923))) (node (node (node (lf 10134610055) (lf 13826023502) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 9371900852629469298742) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 8707628892800135020558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363565) (lf 1153022671622438962) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 711647915559436422) (lf 131951059927056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766673) (lf 14966734898) (lf 106114751766673) (lf 106114751766673)) (node (lf 974871) (lf 127554355527716) (lf 974871) (lf 974871)) (lf 14093884496544902398014)) (node (node (lf 84628054252196339615170568) (lf 8855392002071987912728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 1153012773199069192) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517712) (lf 130857722298476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326251)) (node (node (lf 127005875298439) (lf 131952670539816) (lf 127005875298439) (lf 127005875298439)) (node (lf 9445602264933595545776) (lf 828755793682972684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608430249) (lf 1099005863568146470) (lf 128108608430249) (lf 128108608430249)) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 1008922875703066708) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915728511147) (lf 131955220676686) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412305) (lf 8781587005880947834894) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464107210014896) (lf 1098982775031578680) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 44533509398537) (lf 7379409281792660979736) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 1062972119552196658) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 130853293113386) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358772929)) (node (node (lf 1302683) (lf 10603577374) (lf 1302683) (lf 1302683)) (node (lf 105565532782744) (lf 1153025967338799112) (lf 105565532782744) (lf 105565532782744)) (node (lf 1876163) (lf 1153014974101405732) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 31339370061861) (lf 109962706092076) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369674949) (lf 134152364376076) (lf 15369674949) (lf 15369674949)) (node (lf 16846282987) (lf 8707691958588081111082) (lf 16846282987) (lf 16846282987)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 16107044910) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 140753058463756) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856700463) (lf 6789203556619568693296) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739467) (lf 8855148803294062952464) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 8265096218100487585864) (lf 34637770743847) (lf 34637770743847)) (node (lf 16175079633) (lf 6494019607249497178132) (lf 16175079633) (lf 16175079633)) (node (lf 8523800631) (lf 8560226102284798001212) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704458261) (lf 1080947480969199640) (lf 5704458261) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 140746615259144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 103366441533496) (lf 1007709) (lf 1007709)) (lf 3244301)) (node (node (lf 999903581552427150) (lf 7600923336363444011038) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117047) (lf 11006148620) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443580645) (lf 1153024869706203172) (lf 16443580645) (lf 16443580645)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 548910) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 109963377180726) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027415749) (lf 6789140487533087719438) (lf 14027415749) (lf 14027415749)) (node (lf 62129856946225) (lf 1153025970023153712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 25840603766799) (lf 1143993478645399568) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695672361) (lf 116011093688332) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 1098981673104015380) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 1153051262549065832) (lf 1007723) (lf 1007723))) (node (node (lf 12282175639) (lf 139648178307096) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 127552476479496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 129755123646526) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 1026915284316102818) (lf 9371954882630858309662) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187618913452080) (lf 801730896981164044) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040911015) (lf 1153019372282200102) (lf 16040911015) (lf 16040911015)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 113262583201856) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 1153019370671587342) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363537) (lf 1153025970157371442) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 927828394321764486) (lf 8265006115321614434320) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607913) (lf 1062972118612672548) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777863) (lf 93469628776486) (lf 1777863) (lf 1777863)) (lf 141304358985967)) (node (node (lf 101715094462613) (lf 756691601904173086) (lf 101715094462613) (lf 101715094462613)) (node (lf 466969) (lf 6936768480020026228744) (lf 466969) (lf 466969)) (node (lf 1585320401457315920) (lf 17181818990) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569)) (node (node (lf 1035927981061849222) (lf 7822284270745919422504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620096901296) (lf 1062942977795899404) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1080992019110461640) (lf 6567833617236861780010) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 6346364587667236257808) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 131956428636256) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843385361) (lf 140753864081422) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 1153035866164822072) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 9371657641756916432920) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825623061) (lf 1062972119954849848) (lf 3825623061) (lf 3825623061)) (node (lf 729173) (lf 101166881374256) (lf 729173) (lf 729173)) (lf 141304291655872)) (node (node (lf 10671579275) (lf 954849988058660894) (lf 10671579275) (lf 10671579275)) (node (lf 4362575917) (lf 140753864032264) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 8560081973902582349860) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 57727112224777) (lf 131952938975276) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 134152767078412) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 7674692304856976687146) (lf 15772246187) (lf 15772246187)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 13087408144) (lf 90119) (lf 90119)) (node (lf 97318121824421) (lf 8265069181109560524844) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 1044938474622779404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1153025969620500522) (lf 7315693613) (lf 7315693613))) (node (node (lf 92919001325701) (lf 7600743184681767469072) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 8265042170506912530496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 101165002326036) (lf 15101206735) (lf 15101206735)) (node (lf 134706416615636) (lf 1099008063799394360) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114361021636750) (lf 94568200896536) (lf 114361021636750) (lf 114361021636750)) (node (lf 4094107669) (lf 140751649865788) (lf 4094107669) (lf 4094107669)) (node (lf 729161) (lf 129754184122416) (lf 729161) (lf 729161)) (lf 3227907)) (node (node (lf 12617728148) (lf 7084369466302363254814) (lf 12617728148) (lf 12617728148)) (node (lf 35738356211759) (lf 936826793187459084) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 1098976176619536420) (lf 1990851) (lf 1990851)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 1008898686447255592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1144019866924613678) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 90169483231246) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735783) (lf 8560118009296671146032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624270987) (lf 7379454313390888255504) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 8855392031758801862734) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178546321) (lf 6789194534027151147028) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577781943) (lf 140753864458300) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 7600878297068635340824) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091751) (lf 6789041405042750504968) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 129754720993336) (lf 614427) (lf 614427)) (lf 3522833)) (node (node (lf 417827) (lf 7822320294045380313118) (lf 417827) (lf 417827)) (node (lf 1144019871287656606) (lf 12616957964) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 1099005863433928740) (lf 15906676901) (lf 15906676901)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 13960298692) (lf 6936723447322287325198) (lf 13960298692) (lf 13960298692)) (node (lf 62129722499121) (lf 1099008063262523440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81605370723237347941498886) (lf 8264961079325340647440) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446929) (lf 14966489108) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109332) (lf 140753864130580) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 208915397443644) (lf 140753864867950) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 12282159239) (lf 9371810764144247308312) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 6125057697579801018376) (lf 4362543159) (lf 4362543159)) (node (lf 1040479) (lf 17181474884) (lf 1040479) (lf 1040479)) (lf 3211559)) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 1071946878649925644) (lf 141300197744825) (lf 141300197744825)) (node (lf 7584161895) (lf 1153022670817132582) (lf 7584161895) (lf 7584161895)) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 900827140743299136) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 113263120072776) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125265038) (lf 8560136005003482988558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856689) (lf 1153051258925187122) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361898509) (lf 8855446040869469945872) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863632) (lf 140752454991910) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728663) (lf 17181229094) (lf 1728663) (lf 1728663)) (lf 9445881521099734106334)) (node (node (lf 828746454143238280) (lf 8855193846986918133790) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 8560117987306438590472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564909264) (lf 6494019616045590200356) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935)) (node (node (lf 57727112241189) (lf 8855392010868080934952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 828759092217905164) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1098975077510545450) (lf 7449976939) (lf 7449976939)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 734173610880778264) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 864791188308672558) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874249) (lf 1062957271447273484) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 8781695107665167712298) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 6198817656675055681552) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 8855365002464456196160) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595529) (lf 16375775252) (lf 132505178595529) (lf 132505178595529)) (node (lf 134706416615636) (lf 7231979464182001549372) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10134659219) (lf 819738698689396760) (lf 10134659219) (lf 10134659219)) (node (lf 1387141673934684180) (lf 134155989573736) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 14564368585) (lf 101167015591986) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 109961766567966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956079) (lf 9932275724) (lf 69823350956079) (lf 69823350956079)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 11544059948) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 1008919572671741998) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 114358739402766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080995317913796814) (lf 1153022671488221232) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652990688889487364) (lf 7600833256674315042832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 9372026969911710318676) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 8707664924895688933396) (lf 1745107) (lf 1745107)) (node (lf 206716105588792) (lf 1153051260133146692) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 91268592222216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728715) (lf 104466221613116) (lf 1728715) (lf 1728715)) (lf 3490073)) (node (node (lf 1466531) (lf 7822347315643144585246) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 15570108428) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 6567806593440074252326) (lf 7449944167) (lf 7449944167)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416811) (lf 9371846809433940754486) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 6936741461720796839950) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 6936804531906789441586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124972175) (lf 113259361976336) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766697) (lf 14161412144) (lf 106114751766697) (lf 106114751766697)) (node (lf 778263) (lf 101166076067876) (lf 778263) (lf 778263)) (lf 208914457788476)) (node (node (lf 10330428896601853558792) (lf 8855364980474223640600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 6494001586253917896712) (lf 4362543159) (lf 4362543159)) (node (lf 2089183) (lf 130857453863016) (lf 2089183) (lf 2089183)) (lf 3195179)) (node (node (lf 100616656707719) (lf 109962437656616) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728433) (lf 140748628738060) (lf 141300197728433) (lf 141300197728433)) (node (lf 108807456308923179341512744) (lf 1098982773823619110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3441009))) (node (node (node (lf 79791760605869319544422404) (lf 1008916278633300040) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 139651399532616) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434569) (lf 1098982772213006350) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314385) (lf 1098981675519934520) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26939175837705) (lf 711652307095502872) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945163411) (lf 1004403883784994864) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023623) (lf 107763548586026) (lf 2023623) (lf 2023623)) (lf 9408965512754617893054)) (node (node (lf 972878684850667656) (lf 7379472335485979164702) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897432) (lf 7674692286165279014920) (lf 105565532897432) (lf 105565532897432)) (node (lf 1892581) (lf 8707628904894762926116) (lf 1892581) (lf 1892581)) (lf 3506497)) (node (node (lf 31338833174537) (lf 7600878308063751618604) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 134152230141964) (lf 15369576645) (lf 15369576645)) (node (lf 16846266603) (lf 1098976177022189610) (lf 16846266603) (lf 16846266603)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 774708756708950046) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 13825065006) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 1071971067906097164) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1099008062859870250) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399558) (lf 86871082516496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189316623) (lf 8855446067257749012544) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 1098968478964285460) (lf 15101206729) (lf 15101206729)) (node (lf 1040503) (lf 8560172059089269456956) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 927825091356901400) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 17181868255) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 129754318340146) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 999886538786652302) (lf 131951999451166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 1062930883167813644) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 7674692301558441803812) (lf 7315693605) (lf 7315693605)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 25841543503883) (lf 1144037459110920238) (lf 25841543503883) (lf 25841543503883)) (node (lf 1663115) (lf 16375726094) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 8707709976285125509168) (lf 1974385) (lf 1974385))) (node (node (lf 1206988890263601156) (lf 9664053264) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62126769446959) (lf 1826828) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1098979474080727060) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 140753864622160) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 103363220307976) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 16376102972) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 95119098552453) (lf 8265096195010743402526) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 2097164) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 8560081975002093977638) (lf 15638257863) (lf 15638257863)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 9371954895824997842998) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 8781415869095107444750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 7010609522600271380530) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600770206283894702214) (lf 139647641436176) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607917) (lf 14966833214) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038938879508502) (lf 129753378816036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884496544365527102)) (node (node (lf 10330573028832560988168) (lf 9371900836136794882072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 6936741458422261956616) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 16376496236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789)) (node (node (lf 819747502366670982) (lf 139649252048936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1153027620231151800) (lf 846770192460890124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 1153049059096592422) (lf 132506789388457) (lf 132506789388457)) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 1080987068958376032) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059301) (lf 123159530176596) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 8707908115977032499214) (lf 62127843434513) (lf 62127843434513)) (node (lf 8892402629997261095088) (lf 1098986073566511160) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10035389090457605750796) (lf 7600770210677578252312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133052920774802) (lf 134154580017202) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777753) (lf 16375955498) (lf 1777753) (lf 1777753)) (lf 141303419248833)) (node (node (lf 1269907) (lf 864777994169073694) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1153029265873731592) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 6567833613938326896676) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 26940786647049) (lf 113261241024556) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295801989) (lf 140749434142732) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 1098979475557122090) (lf 16040943819) (lf 16040943819)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 1144003926154002462) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 17046683694) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 134156257165324) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 8707664940288851722288) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2885787659) (lf 9371657637358869921808) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 8855392028460266979400) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 8707628896098669903892) (lf 15101206673) (lf 15101206673)) (node (lf 17114783987) (lf 8707800054874742849596) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876947) (lf 1143997876691910680) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 78074452492296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 104465953177656) (lf 761883) (lf 761883)) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 7822284265248361283614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 11140382732) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241477) (lf 1153025969217847332) (lf 15638241477) (lf 15638241477)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1597486) (lf 11074183301) (lf 11074183301)) (node (lf 128654404575394) (lf 113261912113206) (lf 128654404575394) (lf 128654404575394)) (node (lf 15906513099) (lf 6936714440123032567822) (lf 15906513099) (lf 15906513099)) (node (lf 62129856913457) (lf 1098986073029640240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43432789811215) (lf 100065222246416) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 16376291340) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771093) (lf 1153025968144105492) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816755) (lf 1153052362060709992) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 7379562404179991855128) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 129751499767816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 16376119358) (lf 794717) (lf 794717)) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 9372026940224896368670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421881) (lf 828752495148040204) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577781927) (lf 6936804525309719674918) (lf 16577781927) (lf 16577781927)) (lf 3178861))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 116561118134336) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 6936804512115580141582) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363505) (lf 1153035865762168882) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927828394254614662) (lf 8855301925681393827856) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030800529) (lf 134154579902500) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023641) (lf 96768163708966) (lf 2023641) (lf 2023641)) (lf 141304358985919)) (node (node (lf 101715094446217) (lf 92369580261406) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 8560081958509419560968) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564909264) (lf 2097396) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424565)) (node (node (lf 1384489) (lf 9371810772940340330536) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1071950177184858124) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 6789194546121779052586) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 684626311284719632) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 90169885884436) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 8707908139066776682552) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559503) (lf 92369177608216) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094058533) (lf 134152767299640) (lf 4094058533) (lf 4094058533)) (node (lf 5973385241) (lf 103365904662576) (lf 5973385241) (lf 5973385241)) (lf 1157564758318907584)) (node (node (lf 12684845205) (lf 1008893184392413214) (lf 12684845205) (lf 12684845205)) (node (lf 499757) (lf 9529573388) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 8707655926492527198244) (lf 1892515) (lf 1892515)) (lf 3424585)) (node (node (lf 31339370061833) (lf 139649520484396) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 140749836845068) (lf 13490512007) (lf 13490512007)) (node (lf 9224444023324234301610) (lf 8560136020396645777450) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 9371873825534146887724) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 1062952873400696844) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749317144620) (lf 1153029268155433002) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 92919001391241) (lf 8264825971336519286800) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025450) (lf 8855337980866691924032) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16174948559) (lf 103364025614356) (lf 16174948559) (lf 16174948559)) (node (lf 16443654372) (lf 1153051259327840312) (lf 16443654372) (lf 16443654372))) (node (node (lf 936845489248256136) (lf 7600833261072361553944) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825508373) (lf 134155385421886) (lf 3825508373) (lf 3825508373)) (node (lf 5973286937) (lf 130853695766576) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 1540244) (lf 8264961087021922041886) (lf 1540244) (lf 1540244)) (node (lf 35738356211743) (lf 1044913185854963724) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 1153019372147982372) (lf 1990819) (lf 1990819)) (lf 3457359))) (node (node (node (lf 1089541) (lf 1080971124227833896) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 1008916274136809518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 91268994875406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 8707691961886615994416) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476885643) (lf 7600815242275805528080) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 9372026966613175435342) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 8707655917696434176020) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144050111280365750) (lf 1099008064202047550) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 6936615357632695353352) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007643) (lf 130854232637496) (lf 1007643) (lf 1007643)) (lf 3375385)) (node (node (lf 1351843) (lf 8265042151815214858270) (lf 1351843) (lf 1351843)) (node (lf 139650863194270) (lf 12751192076) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547845) (lf 1099008062457217060) (lf 16443547845) (lf 16443547845)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 864791194952532022) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 15839396042) (lf 8560036925811680657422) (lf 15839396042) (lf 15839396042)) (node (lf 62129454063665) (lf 1153051258790969392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87420906365067) (lf 9371765723749927010320) (lf 87420906365067) (lf 87420906365067)) (node (lf 91880723694654925561987088) (lf 14161313828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 93469494558756) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 208915397312572)) (node (node (lf 6715326495144419672198) (lf 7822320290746845429784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 6493992579054663139336) (lf 3825655849) (lf 3825655849)) (node (lf 778271) (lf 16376266832) (lf 778271) (lf 778271)) (lf 3227943)) (node (node (lf 88859811120685952419553314) (lf 7084369471799921393704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744817) (lf 134151424737292) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584161865) (lf 7231970444888118886438) (lf 7584161865) (lf 7584161865)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 954868685058244672) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 116561655005256) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 8707709957593427836942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347153) (lf 1153052358436831282) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854089) (lf 9371954874934276915216) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564830864) (lf 134154579951658) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1827015) (lf 96768432144426) (lf 1827015) (lf 1827015)) (lf 9445881521099733975230)) (node (node (lf 972861642219094152) (lf 9371702681051725103134) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 1098979473275420680) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 6789167521225479897124) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 31339370061863) (lf 8855446054063609479208) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940559313576148996) (lf 846773490995822604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 1153018273038991402) (lf 7315742763) (lf 7315742763)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 1008906378532012078) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 140750642249740) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177901) (lf 1099005863836581930) (lf 16175177901) (lf 16175177901))) (node (node (lf 7379382255801213173892) (lf 6346391609265000529936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994347) (lf 9371873836529263165504) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858284177) (lf 17181081620) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443539668) (lf 1098982775300014140) (lf 16443539668) (lf 16443539668))) (node (node (lf 10403094675) (lf 10200924184) (lf 10403094675) (lf 10403094675)) (node (lf 1387141674337337364) (lf 134156258009196) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 14564368537) (lf 103366038880306) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 113260301500446) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 738671705165299724) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 1098979475154468900) (lf 7047258181) (lf 7047258181)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 11543273516) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123400) (lf 1080977167783411758) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 127552879132686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144046262788374734) (lf 7231970450385677025328) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1206973497100812292) (lf 8855211853688846254096) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416622125) (lf 9372026976508780085344) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1098976175545794580) (lf 1728707) (lf 1728707)) (node (lf 1693418338057388088) (lf 140753864523844) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 93467615510536) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056403) (lf 107764756545596) (lf 2056403) (lf 2056403)) (lf 3522841)) (node (node (lf 1351717) (lf 8265069173412979130398) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 15838576652) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047274535) (lf 8560054953404329705510) (lf 7047274535) (lf 7047274535)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 9371873831031705026614) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806735) (lf 7674611224670521081870) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 8707691962986127622194) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113810124955787) (lf 116557896908816) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390276241) (lf 14966718512) (lf 97318390276241) (lf 97318390276241)) (node (lf 974919) (lf 103365099356196) (lf 974919) (lf 974919)) (lf 2089087)) (node (node (lf 10330573011789929414664) (lf 9371873814539030609944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 6789149491433807593480) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826975) (lf 16376463464) (lf 1826975) (lf 1826975)) (lf 3244331)) (node (node (lf 127005875314855) (lf 116559507521576) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197695665) (lf 792726996127137804) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404873) (lf 1153025969352065062) (lf 132506789404873) (lf 132506789404873)) (lf 3457393))) (node (node (node (lf 79791760605869320014209030) (lf 1008916280780783688) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307602444) (lf 116562057658446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523123217) (lf 8560226076996030562318) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419314353) (lf 1153024871048380472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 44531361882121) (lf 86871619387416) (lf 44531361882121) (lf 44531361882121)) (node (lf 100067571941522) (lf 950362887279837232) (lf 100067571941522) (lf 100067571941522)) (node (lf 1630359) (lf 127554758180906) (lf 1630359) (lf 1630359)) (lf 141304358904033)) (node (node (lf 972878684850651272) (lf 8855211861385427648542) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040758936) (lf 8560136001704948105224) (lf 101717040758936) (lf 101717040758936)) (node (lf 1925349) (lf 8781415881189735350308) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 57728185999399) (lf 9371765739143089799212) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 140749299908620) (lf 13490495621) (lf 13490495621)) (node (lf 15906726091) (lf 1153019372550635562) (lf 15906726091) (lf 15906726091)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 878296495940796446) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 14227767342) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 1071984262045827084) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 1153051258388316202) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454317793767399556) (lf 7084261372214724771856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060967) (lf 7822347338732888768584) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948553) (lf 1153011674492731412) (lf 16174948553) (lf 16174948553)) (node (lf 974951) (lf 8781532987974186729532) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 954846689523777560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 9126903816) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627771322520) (lf 16376021042) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326217)) (node (node (lf 999903581552459926) (lf 139648580960286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 134150350864396) (lf 69823216607263) (lf 69823216607263)) (node (lf 6778560549) (lf 8707709969688055742500) (lf 6778560549) (lf 6778560549)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 376867) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1144046255204073518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 17181032462) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946281) (lf 1153024870511509552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206988890464952324) (lf 864770297587679248) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 62125695688721) (lf 122606552645644) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544200349672429731908) (lf 1153022669609173012) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1040507) (lf 8781713156148537688168) (lf 1040507) (lf 1040507))) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 104462731952136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056347) (lf 17181409340) (lf 2056347) (lf 2056347)) (lf 3490079)) (node (node (lf 125905692598437) (lf 8855392005370522796062) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 765702099425329164) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 1153018272770555942) (lf 15638257831) (lf 15638257831)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 9372026953419035902006) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 6789194530728616263694) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107185) (lf 1098981675117281330) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927820697673220230) (lf 7379562399781945344016) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 2097375) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777875) (lf 16375906340) (lf 1777875) (lf 1777875)) (lf 14093884494345342271550)) (node (node (lf 10330573028832560971784) (lf 9371954879332323426328) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532537) (lf 1153014972222357512) (lf 532537) (lf 532537)) (node (lf 1585320401457348696) (lf 17181802604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457327)) (node (node (lf 1035927981128999074) (lf 7379562412976084877352) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1153027620231151792) (lf 936842186350477324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108474212521) (lf 1153051258119880742) (lf 128108474212521) (lf 128108474212521)) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 1144046257687216240) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 131955623329876) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 8781695092272004923406) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818463007429755056) (lf 1153029269094957112) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10035389090457605750792) (lf 8264852997332330070040) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094107699) (lf 134155385323570) (lf 4094107699) (lf 4094107699)) (node (lf 6510288981) (lf 17181261866) (lf 6510288981) (lf 6510288981)) (lf 141304291786976)) (node (node (lf 1269899) (lf 900806791724908574) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1153049057083326472) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 6789194542823244169252) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 57727649128485) (lf 116559775957036) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 846777889042399244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 1153022671085568042) (lf 16040943787) (lf 16040943787)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 11275624488) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 900825483422728238) (lf 101716705222793) (lf 101716705222793)) (node (lf 119310502109321) (lf 140753326931980) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567834670) (lf 1098976177424842800) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2885804043) (lf 756683905322778640) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 9371900862525073948744) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 1098971777499217940) (lf 16174948497) (lf 16174948497)) (node (lf 16577880247) (lf 1099005865044541500) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 6051171642093026263048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 107764488110136) (lf 680011) (lf 680011)) (lf 3326221)) (node (node (lf 303139) (lf 8855301933377975222302) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 11408850956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 8781587017975575740452) (lf 15638241445) (lf 15638241445)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 107215269134382) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 116560447045686) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906463941) (lf 7674584203072756809742) (lf 15906463941) (lf 15906463941)) (node (lf 62129856716849) (lf 1153029268558086192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 43433863553039) (lf 7084369458605781860368) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672337) (lf 17181597708) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 1153049057888632852) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816747) (lf 140753864818792) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159251) (lf 7600923333064909127704) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 130851011411976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761941) (lf 17181425726) (lf 761941) (lf 761941)) (lf 3309861)) (node (node (lf 1026913085091496068) (lf 94569274638376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691421873) (lf 846766893925957644) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959)) (lf 3195245))) (node (node (node (lf 22541666164741) (lf 17046986878) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926672416805) (lf 123158187999296) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 1153022669206519822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1099005864373452850) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 9371810759746200797200) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 134155385208868) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777815) (lf 101166210285606) (lf 1777815) (lf 1777815)) (lf 141304358953151)) (node (node (lf 119307280490633) (lf 7084306415907579953182) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 1098975075228844040) (lf 4362543129) (lf 4362543129)) (node (lf 123709958062288) (lf 6494001601647080685604) (lf 123709958062288) (lf 123709958062288)) (lf 3506485)) (node (node (lf 26940786663461) (lf 7822320299542938452008) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 134151827439628) (lf 1614019) (lf 1614019)) (node (lf 1049465172316979368) (lf 6936768498711723900970) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 6715299469142098378768) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812916909) (lf 139654083887216) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716473473078771728) (lf 93468420816916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880243) (lf 1099005864776106040) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559497) (lf 7084306412609045069848) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094058517) (lf 134154580066360) (lf 4094058517) (lf 4094058517)) (node (lf 6510288969) (lf 104465416306736) (lf 6510288969) (lf 6510288969)) (lf 1157564758318907584)) (node (node (lf 1261716) (lf 1080950779504082974) (lf 1261716) (lf 1261716)) (node (lf 12953559213) (lf 738668406630367244) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1098975077107892260) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 57728186064937) (lf 8265042159511796252716) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 855787287454646284) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 8707709972986590625834) (lf 1941613) (lf 1941613)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p23459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab219cc7ed0fb10cde19b84f106711e3e35b8695095613ec3c750338de20f527ffcfff0d5140c6092813b0a1e05a225cc4ab097140be265902d89a61ab27cbcf97077140ae7ca83b6a053022477b478f89721e3c3ca87ed0f561f643fc87f30d521b4431b86c2a04f3be40bf50259de61f62811c07f00e600927d4c6951f513e7e2a085010a7a3e7a810c4ab09f614fc25c47618fee1d8280fc7d90d5915860b9854f026e144c76885610782060a7d5c4ab0a763eaa7eccfd902c940767e687d68f331fdc3cc84d4a0371a743508588a03315347f7839d09e21b9a80bc5271f8d405617e8ccc9f5b14ec7d6476f8ee21dba809cf9d1da540463fe87878fa21e1a807c06302a940363698fcf0aad402e0768d0aa01314142e386b0a00f05cc7ed455389fe11dc2a94fe1895a3f82802c03700e6400e77c8182a003018c5984fff899e10427fec6b71f8d157624d855c829f018c0a74ffb89fe11e42aa4ff99f8a04bc3d6818d0e731dc439c4ff7893a157a7fac733063e1d8e3ee87629fe71e947e5c7dd0e553e667cc818c9f830e247e08fca9f2b3e543fa4ff18a9a0e743738537032d3fbe2a6839d1da13fb635f86bd0b113fae25886bd0d05131625684c489830fac2604fe9891210c42224fe79a0e339c14f8cdc9fcb12b42604fe38f561ea27f0c12509893b8608882ee812f3b840a84095812a002404b4fdf856a0ee27eec6230c4a16227d7c3791f5d3f6e2a783990286065a7ecc07300fe3be27dfc5451f7d3c0e0a08f029faf05ec06381949f4b13f42558fa49fab3b4c1da8fd38f521eac3b64fa79f4e1e3a7e8c6b71da63f1c7e7c7a11f9b1fdc3fa4fcb8a8a1a6c1c486d29f9304940c04fc78a8a1a6c1ca86d29f8b140c2ab4fc38da63f063fa87f70ece0ed27dfc53d1f223ea43f584c90fda1e8c2ab4fbd824604740124fbb82863b427dcc5490ac13ede1fd842c9ddf3bbc3634fb58fda1faa7d9c4fd095614ec08d8faa9f631e543d587f30d8d3ebe3638eef1da51e463ee87909f5b12ac27b8fab89723bd47694fa98a8a1adc7c886d30fd63e9e3f687f89f4b12e40a88fa38f1e1fb43944fa1826e05a27cfc6c70aae3bbe77787ea8e6f1eac39b4f9d8d5a3e6e3d487ab0fc13e661da8f978e623e563fb87669f2704ec351833a9f231adc3634f218a923c820d9c03503653e3e28684c29f1b0fac261474386be14240aa45bf80d61d0c3f287108b7b16fc2de84f29eeb06a41b5832b09e616fc7ba4f158afe160c78a4f8b8fc23e263d5872c9ed3169c7b44f878b3617727c2c5bb0c553e0e05385389f0317c411e4f7f8afe184a7bec3cd07011f160d687c49ef717a4152809f046d3de6069805309e53dde04f829d046d3dd602d81d89ee7028c11f43e987ba0fa23bcc79f0ef13dc67a6873a9edf027405a4f6d8b363d1a7b5c50d09e53da625f868e9ecf17ac3094f1d8e9e1c1c78e47038e06001a7b2c5a50c253d8e2fc85389d93069c7644f61887e14e2397c1550e1f1c3c3974f5f8a66111a0dfc1a70b3e06fa7aec5a51eb7069c0df4f5980ae13ca7abc05b09e53d462f381a3013a3d427aac05503b13d4e2d481bb834e06ea7a8cf25046d3d3e019809d1e62181a3e2c1111e591c2638487c49e9b1f943a14747834e01042d581be8e0f1c1c3a34f4b8bda17bc29c4f498e861f943ac41d38b1200940e98589004a1a94179c145067d07060d385a90cfa070400682f29e8f19f43434f458e8a1d363f3874c9e7308140d38f45037a15b42b78f389e8b002400581d90aee08fa7a1c5f1047d3d060d381c09e7f1d2c38c46ff8dc21bfa79ec3df008216ac1fb4f3b834e167c0dd474b8fca1d2a79cc1d9002608fa79bc4df067d3cd61ef8025086a111a799cef903093cc605a8f2f8f861c763cf871c8eef1c6c3ea87769e5b19f417a4f2b813a096405a41b9834e06e2794c1a7008216ac0de47c18f821cf63ea873c848317ec05482409e4f1c6405a47b18e0e1ec42b54f258c0e3c8e3a587e50f793c86285855e9e3f09fc3094f1d8346012414e81c89e371fdc3984f198b3a176a06dc5350889036606c801301b53c5e0d68f1582ea0bd2789c0470b5e0722788c1ad1df20094088817e9e1f05dc05485389e1b136426b80a1014a14e2785c0a30be2090a784c3b912cb1f6c3ee876a8eff0b5c082470d92ca25842e489a88e171f7c3f0870b0e1a1dfc396841109a2054a783c7df1e0b1f443bf44a38a921444251855e9e07032c77449658b96171c4b245e38cda17862f1856d0bc13c0633882e69dff1524256850b09e52d260f581df16913ba60b981949db7152c774419d9db60674217c17b004910a621784db08513bf60d385ab038117d605d8efa8be717d42f985389df723b405f88f49df305d40bb80249def14540b64ef58f463bce3f6878e9de305ec0554eef8fda1e8a776c1a7035208b2775c54d09e61b6429c47898e1a1e22266c4d3099a1b4a774c3fb08c93b9e2a484950ab93b9634082f49dc72d345ac81ef16b918c62fb82428c5f18c42bb862e9dc31cc43fb87269dbf1a8c1d3416f8e6e1eac3ff416582de137c0b24edd814e090276dc13d02f2067276cc59b0bb53b5e046842a9dab14241a986ac9da7150427b853b0aad3b460b981969d9f04cc0c64ecd8a8211f4281855a9d97160c2b78ec9807a0702763c19f0365) (q (ReplayFast.packedGroup 6 0x3fa4223860b07ed43667f4843121af0fdc2d18446a18b14ec27b90c4a0a7172c8294fff80ca172c7ff50d5810e0592869c1371fae3c0c7de50d18d36420a848c77d0f3e4242867c1371dd143361ac86b2a19713c40b650c9826e05b2863c4d108a541c609c90708a4b14940c550c5823212e2861c04f045143061cf8196a17f0d6c356503fa07e12e285ec063212142ee22890110da142e624d8f20a1433f2c85050b78efa104285ac53f023612e2859c533089142c60e786a50b8142be351839f0dd942b635b90a98d2a42a2855c6b70da140b61ad902d02a142a630b86d09f473e8c0a650178a461b42767cf1b1f9a405c76745658a1615923d7c5e50b1a173430387af0f6d429e35b90a58d2a1b4284cc0bb072e06440b786d29f8f3f1c80e8ed49f1742647c59050a14700dc04750938d463c7c84950a18e661e143f34f779eee14e284fd0991f163b5284ec6950da541461a99050a13710d4222509982620d4c0aa50978d2a403284ac52308a5424e79a808ea123171c7ff508f8b42184a5a4c14516911cde39b8190a0ff14fc25c84b7023241fa846c45720221b523c4c7890fa5422e0878194a11305cc0bf5087827a0092842c69521071adc369508189be3ba283fc3e520d91a3e218845e8d131a3c2b88688a03f13f429f84b91f4a3bcc269901e880b1a6427e84ab0a7e3b543eb87d90f323bcc20284b69deb14ec2aa8ef5097141f62f9862ca0f71a8c37342f3839a0bca7fdcffb0d51419e2868f8ca0b31e7c7d74efd80823bf27fdc4cf081d3ebe2e386b29f0314242ad4f7d887a14e27bbc4350049001e003871a9ea31cfc38e80b69e6b00dc01d84c29e3f0514789c05109e52d2609f80248fdb00fc79a47e78a86419a3f2c53d20b11f7629e8fae8e17141c385419d8a9e0672190c69b06411f6e12c8f508a8315047fd41b38b2e06ca3eac1ab1f011f1e0d08f768f7f164c1f447bb84fe3df22f6c5ed1e3d1ece0f48b488f5707c4789418f8a8e063a0e2c1a10389156e2a0855a839306840e441c78342071a11bc1a3046d08e60d1823887cf0f741f344538a86114a25bc4ab096d15662a085588da7151436941938a8e064a0c5c547031506462a381908dab151436a46d18a8a1b4222cc54308b1115e2a1845688a3150c22844558a861152382c7ab0e091e063d58780800f1f5400347138faa1c4a3bac7e70ee91ebe3f387be89ab1f7426a479f8fba1f6a3aec7dd0eb91d563f687548ecb1d943e3479d8eca1eea3c5c7650f151dee3b2877a8e431e7c39047158f3e1c522b5c7e50ad51c0e3f287028ad71ebc2b5479b8f6615aa26ac79b09a91c163ce84d4800f1c1400341cb8342072a2a9c5410aa541e62cd8686a0ef04cc0c6c547031915562a08554a0eb006c17a44c18a1a1302839c173026e065a36bc5450dad3b5634c8ed49fef15247fb47f78a2a1fda770c1ad1dc13e3e2568f8e9ef7068c7bd4f7383563dca7aac1a91ea93c0e2a78f029dd3153c7744f0b83563c2a796c1ad1e593b960d68ee48c6306ac31843f787be0fda341c4b10d053b760d58edc822f12cc08b41bd834e06f20edc1a903b508ee0d5823a8ac715242b1455f8a92157a0ecc1a903b1075e0d481d683ab06a40ea44c7895a131a261c4ad098511862a584608acb15242b2440187c21002121c1ab048508f60d5823c847f06ac11f44638a96118a22fc54b08bd11962a5846488cf152c23346ed8a9a1bb2372c54d0dc91ba62a686e885eb06b417a42ef835a0bba178c1ad05e1066e2a7819a832b153c0ca41978a9e065a0ccc54f03311b9e2a686e68dd715343754feb8d3a3faa120c1ab04813ce61388f389dcf14447735071804a3ef409a81668943152428884a10abd41be2a4849d0ac53f162888fc4a0db036c0bf506b80761112768c54f1da141a608c817ea0cf062c2928452a0cb005409550638862111a397c72f0f59418680e86ac9f7715341cf8fbaa0bf04a40bf504f8bc23a027ebc54f1fad3f162a484950abd1ea63ca87f28abb15242ae472b8a823f143d487a50f561f743f0872b209d1cb60aa872d0f561f8435940cb818e032c012504f8a120d8403385cb209d155e2a08556a0b3140482c505d86721b1a82dc1551f161ac282cc7eb0d8d3e563ec86a892cb25941d943b99f2a0ee23bec7dd0ef9413e82781548fef04dc04481668feb1fdc2a287f50da5415e7cd86b0a0ab05e4217505386a2414634c86b0a09f134c3584a018b92172c50047318fb61f743e64727871e1a541ae8547025e142439387309ff3151c7fc504d825e0542825c06102a93b3e2a383951d9d41263348108a08f0594822c16702760daa3e8c6b10c2e1f443ef47958f561e523b8c5e11aa11c963b887248f071fdc3c14f438a8a1a54822415783563d0a0a6c15709960532190c3930641411630c864f0dae410e7e687c8898312b42604f8d895a3e32820c5cb0a0a01941fc846f08213b8e3d68edb8ede0eea3e8c64f0f9f1f443e742039b6a080c77147278fee1d9c3eb872707721ac410081548643070c190448d891a3b6a3abc7d10ead3e662a38f988fd71ab419cc3390fd540de2849036a07f40943564fc38a8a3f0a81ec4ef09da0cea81dc4310a7140e635b8f9ea0271404809500d8a8214f435b900c8e631cc43fa818d0a4e1b4a3c7c53f0f1d40de0a890359f16) (ReplayFast.packedGroup 6 0x18242c451ed8a9615348f3c5f723cd47ae32d862ea3d3028c318510b89ee442a8f3c5bb0c65475604f8291058f475416351e58b763d528f1c5131f71478618283071b31477e6c78e7f03ee38aa18ec39712d50c6e18e84d3063502be01983e70eee02ba8eec02b1d8d476e02d805508c11f062ca91d90f82181a8ebc09d23ad47660188ec6a3af17a414982cb23ab1d3411b45678ace15a430351d38ef61c5a8e8c09d051a08da8e7c5131fed473630e86d4a3970fe42358452a393144c0b451c7860e0bec6ba4e4f9c9e0c1c17d8d829c9f36341808e4ea38b323c66c83071a551086210859d00760fda8e1c4ff08d615528e0c10f014200928dfc4ff0ab546e624982d70ce946b6092817e9aa717242e389e09a9b354c68386431a99407634a901c9bff172c4df4c07824a130a5a6c24305051e9e3e787a6968f0a6c41c4b45968e07dc0f5820116892d1e5a381fb03ca2d325a3d1ad168d280650089be97ab00dc0494bbf980e37fc5ea8253177d37fe12c91b8980f301c6cb82511bfd46f68de825504ce35b28decbdb049e2f0a80dc843108a406a437c5c710dd46ee5cf824f173546e61358d68a36f16d41b74da79c4238b417d82f91c9632ac8b08d809ae335c46d3824d1afd2f1e5e38da704ca35fa8dacd81179209946d451b385f233628d8c2410bee46be76e85389c0b381471d824b181544fe89f86b0a35b07c46af50578a02172482b8556a35708540dc51a98b4a3b22657ce511b0a0c1c65751a78b4a06ea8d2c50b1f71468e2808556a34314642aa519f8352069c115519d807a131a8cdc03d0082130a8ccc1db0d4216ec3764ecf9d9e155a895c79f1da93e362868f8d023244aa26ac7350f0e1ccc2a380bd07f2135428f8452a32f14240a851078a12441a8cac52308a144ae34c912aa32719f48c8c5a10d0d463e17886810cfe1b9a8c6c6870b4e130a8c5c6b7203b1ab480e86d0a31316f40ed4295852a338a217c129030d032e8bc80cb028345e40cd8199028210ba8c3d01b0dd546160bb81750103020403a8024a307126408451818a06155a8bfc5cd0f3a1d02894d17f22520c0417f8ccea2ff320c68783091995403634d900ca2fb1abc1f3517b894a04228bcc13d1da145de0b98180a2eb17343dcc06b0e2a1ee27d2c11b1f49421e0a09086a2e713ec2828946a2e31bcc7dc8ff189ba137c7f8516f8b8e3542898c175030144a664382fd18f916d62da8689030e0f2c6ae46cb823645ba2dad1290d960d8c898898306c60da48988a3f0b6a04641a18fab22de24a2898c3690d9604641a1869922e204cc8989037126944c634c8343226145c68b38990a2df04bc7d2c53f1f4944a6894916d8de6451a04bc133012e41da8b5c53f1f633ec425c516981ba124406951678d3244c2896c6bf0dd9406611d81468fcb1cf438d46cb86d244a47f7813d025600fc26f836302320d0c8ac8375079640647dc86b50b6a44b4365853d0a7e29d2365c6cb0fe61e5425c8a750fca459634c8a3ea25b0f2c80c85330bfe1122785c2831e160a2a894c11906c60d0c894834302321a548988363225a28fa0a3c14722ce45946ef8267179d459e123825d04b62f528b2c24f04a22f9a0a3c1471af22ee412a8d64828f051c5db82611ad1458e123825f04b637fa71ac24f04a638d20a3c24b04922efa086c10d028d41960049064a2c300f48afc5a91e81457650583971305456e8ad839512e5456e1c88393132d45660b98182a2af002c00d812a8b6b14042da5155a03a1ac27e7c6d71f9e15522dac4fb0a1225422d9c5b50b6613ca8a9c53b097145462418444a29f093c12d8de6a26736ac8998ea48feb1fd42aa514d80ba170c115514b8a7640fa89acd35226a345a8a4c1110255451e3448d5ca28b34b41e28d36a2871a5489850618f523e427e3c6b71f8d1b4e35b90610da54506356913f9f36155289ec6950d32295289dc5090f3e3f2c35884d302a144e6005823ea26f018c5a0513585fa335a899c2fd1cd144c627d912f8a7e40fa896c69502320da41a18935225704c481b512994f213ec29f903f0d322912893c7950ebd449624d8562a2473ed4891475b85921d363a6875aa2471b1c1ba8180a2432df458e80ed1851156623e85589f1f02341b3813b1ded0fc61f881291f1d447e38486069e47181c79182368feb1fd43d0511d8b6e076a88dc00b011d44667da86c6a22f0adc30c864ea22b028c0124f658be23d92809c35b2025412e1b0904a9d9f3b3c3d0511387c614e2888cfe31da5443e76a8f9b1da544361f28444a2070e5c881510b8a761552884c62708bd03de15b80bb01ed441e03185c71f1544161c89103817606423cdc6950d59175e2e985d70b111de63cd877907cd3cce0058f32a203018429283610fc23e240aa452586c217243594455817a149422a50ff837a00240ec46af8ef61d020bdc69906961aba067c17b019e065287ec40109e5409681286a8a1df1e7c3be84d50d621044096834321dd43ee35987050fc1431e863818aa1f3166c76c90f78af21a1a87ac43508911ce639c87e2a1e719ec34350f186961ab2877c05d02d943b609d816c87f70fec22f50eb80f243a609c8166a19b17248664ffb8f3e1df47fd50e781120592872c49f088d438e26e84f102cd43862788168a1bf14d422350dd8b4e0fda86dc4310246))) (q (ReplayFast.packedGroup 6 0xacc7cb4a35871628d222cc78308b1025e097809720ee0bfc7fa47318c6202a40bb85388c9313243988648a60b15d4981c5870d0d453628487f30fde3e243cf8155229a1322980ca5f25ff0e2c50c460d8ade18341218284a5fb037408050f78ada43da96ccb4925b14bee2b985850d0d374e8ef8da503c2374a91fc5850b020f8c91f52f98aea15f42ed4f1f8ae615ec2ed45b38b66176a3e8c1770a6204ec3e892651e3e3ef2233c57b07c216041f18466a5ef15d42be85dca07f13ec81f5297a52e295297ac51501214bce02580d2a5e30cfc19b869f05e945ee044917aa5df16d416683daa5db036461452eb80ca2dda32ac6550dc94ba601e8f5a884b10942f052e78ade15c436052e582220bd2971c695213a17248aa4f438b8e3d0a970c509206a4b6a96fc12f213101660ea81d700b216f296ec3c31a7d4b6e284812f02a502a60548242a5b30ff47b552d7848214e296acd531d7d4b4e0d381ab05054b4617e8d8ea59f0d8c11852cd8462089c2db8ed89e870adc7a149df8b92277a965c3db07a20e6c37b52c98a0a4162963c03d02554b1637a82d507b54b0e26e84df06754b062b7857f0d0d4afe05e84528cf719ec360856f21e54af646a839511791b0e35b86c2a5770e6c83d527ba4f6349295cc5c71399295e34c8a56a56f0d84695527b9916052c59e4e839cda0c246c7413f866e0cfc09f82f49cfb15e40ec4e4f9c4e39f431e8e82996708a493d82308e73142409786ad0e72064a656c6b714fd324e7278cb319260be4656433186620cbc27952b58d461baa361c6c321094ace26c8538a56319f493f52af8b42168c26352ad8dea4aae8d29146a55313ec2828a9aa54f13ec36952a5837244ca951c39506961b4a950c5a51e814a7e2348108a53b16a47ad46d38d2a1b4a94dcf8920994a662d08684a52f0e4451a4919a132246294ace011bce096c6b9529386fa27e28c6d18d0989283e84c8a0ea1e31a6428090f0a187430c118529186fe061a947c37f07a14a361bf9254a51718947f64f3789ba3cda861d0c3011d40ce1cd90328fef434c3fb4a578d2a295a944c0cd1dd14a1e28085570f4a1e7c7e5902ca08b3e3c82252858d6e1fd2941c79f25031a64878404f809e024293fc5a90d0d2aa680f8aa8a4fb0d6c826527b809e076a7f0c50f1fc124ae1ad834b125549e68268ff3230149de293818ea4eb3cd40b35273870e2912905d20b132d49c67da8fb786f21b1a1dcc38d07724212245c51109163eda7cbc0bb07163e5c0c8526f86ee0af41dd526d871e3e642938fc2a4d704840948024a0b7142482d52698ba217547f6526782ee060a932c3e1095e13ca8cfc5750afa176c8cf507189be41c2021c21b0836010a6b8cd7124ca097c1238e14a4cb39141298de4826b15bc2bb85de822f04d408b50e189ba4382822c5150112411487352638a6e05fa5c7cb95171e097c5c947d1835a06a419e46b389c612c417a833c8d5713ec35640718d2a1f42037c06f000201c2264c6ab09921aca930c4df0abd1ea63d484b6a44f136c2af521da3920f943598f07081d1246248855f09b6137c230853503291f0613587c0a0371a8c80d518b8d2a462a825c5092095427e284909e8a4b14242924f8b8a123e2a7d7c4ff1f5d48161c49204a3a34874508515d8496474271ac2471c6944160999104a2b74574367915aa0a3142482851ab8b4e489a8b9c039235543062849172a16b050c86041b389fa42d20cfc19f03651efe01987bea4bf19fc2bf85790c5a1a04376478f8a8a1e3a8e4c50b09851ba61b2813b23911a86350869d1fda3f743744f6b895a3daa92ec46b07f211423f5c6950fd63e4292dc051082a100292cc13702da3f5c811525787be16142b99242a4ab0b4c145523da47a493a929c0dd020949463368108a49f16042b9923b0c2649361ef83e3093e1112925c4f722d548f6169837f07be3fa48ac923c8d871fe47da86c2a4931fe47da8f90a48f142c7f2523987c616041f0857b092248e2922c3df0b0a15cc28792438d0e3f92920c49d088948fe3608538a47b00442c0801f0ae6006412180dd050604040438f5aa4770f7c1f18448a47318ac22f522d893211125a2ccaf196a0be464a44678c56119a43ac215037921be43788748f672d1491687b31ac607d45a85237835e2efc13491bca46b48cc6f9825f1bb948ce12382531c4d48c62a684af07c248ae351922a980f143c6034be597ca2fe41268bd2a45f0f8c1f09108a45b2d145ae8d7b03c636d2915c13b09e548a67a082cd1eb5489e25f83f68d9b0afc91346c58d8a146c36652278c06193277ac5011de943fe2db82050b3e43fa912c3f708891eae0d087aaa4472ba41288ac0a4432bb41328afa8e2b01ac38a873ea3af092c8eb47db8b261f6a90fc5e7046d48762a791fd243a0e5c4c5521d8a9a298a82dc12f20b5486e2dd81d6a42701540ea51fda3fa484a90cc39714c5485e51080bd116d48562f28606a42715342a78a1d071e25ca908c04f03b1483e02781d4a41b0384056406981c20114034520b871e0e244c152098e7e481e38e80aca40b0e544c552038ade090a900c5bb03b147fe2a6854f074d47f62a6854f071a0e2c4cb51fb808e072a8fcc04b01b947de2f48236a3e716b42e6404980920aa48f951f585aa1bda8f9c5b1039147c62f482c6a3df) (q (ReplayFast.packedGroup 6 0x21249a489ff25161d741bf81830a6a3e940b886eb06b604bc08080b90c920d6c5208a190d320e4439c4649821211a408080b906fe060c29b853502e24b2c1b18d5309921f5c78d819307060f5c37b86a30dda185432485ff24aa27863a384488ebb04644fc830f86b614241be86030d8a1fcc3f78f890eba1e7c96d830f09923b54866805d035e170c2e3918314964b3c4f0528b8dd629ea502c5ff17ca09641328ddc8dd70484094811906b6127c92682df0212041402e804b25c21a4434c869510b2290453e802507361bc484d86eb0dce0fcc94549ff90924d241ad929120ce061c1ba934f23f229ea207c9ff0b8e13243ec87df1f6a3c1436285ff088e1124234848907ca103c50251f993f247e4534534f82fe4a44927849f05be0424082885901f6012c9a6c5351df20fd4222534990920d6c29e91810f4a3f2c3d08f1b0a1204bc8378155023201749a4534b86fa35229a4c17f030e05c40c580b902020f241e68d2a90930ae449782b91092297a986c53f26194b6624f92d89f4b12641f5844490930d6c29e91810f4a1e7c284812f057241bc08c88491f4a2972424c53d20ce132452c85c70e5621229a3d0cd11f94d161ad906ea6130e0c1ba83d09ff314f47fc52798cde1c028a6ca4122ce29d2837c53d24f12126424884b13964534530460b89464c2424e906f02fe1be429a90e5088a182c33483f700760422829c50520a54d0e24f8108a6831fbc362533f8c2a20ea86bd0d708894cf62e184c8a6773cbc30353338ae60092998c38b1415453624f914ca65b127c082531da63a1e8a98cc49b0abd453616e817f230a0422207c3f9081d3b6629186c69a93180c3624a378116042251ac5010f7928ce17f8d18923b172c26442b9923a0ae41d68a330df60d5c6958d5d0d1204946038c8f07e61a1c33e8d19060233643a383672659247615c83ad14661bec8a3837905720d5c28e9331071628d448e8509025e0ae4519837906ae4cc446a8a7d0f7a3e7c3d087a50f5a149c78d8fcb0ede062c3a180e7077528d615c83ad14661bec6ae90f706ae34ac1b9851d07160de4998891d025e28d424f82dd0212089410c82110cee453498c4a3587163b6451a83eb0116460c1108428946b35241c58a35146e11dc5154ed989323b646a88a370b8e28aa519c2b9075a28cc989c51323c64ccc2af4a339f8a0eb499d90c126260d5c28e838b123a04bc7d28a32a6773c848d2933389361be2996c37906ae14749989272a6270d5c1c786d2a1d346b42878125180e05dc0ba83f5004a408c874530188da193a96cc17f030e14d495c52d587d610a28fcc5c70c06132419cc3390d89412624f9049257210c48fc5049893e060c7528e6d030e14d40ae904921c947e624f838125720b5c3bf843523f204228a0c3eb20ce426c1f84f9d886a4ae250ac5e125a920ee24292270d1d20de242855e8d730fcc92344559a5243e469143f187e24b6493542b988aa0d5c1d683790a3a0e0c1c386b9057220dc2018701228235742e390f71db2354241bc50507160e0c97f8f9f0f7a148c35a87a10dda1e0c30a862724ba285235cc6910d4629042808f9d0f790ae622a851d07060eb415c86350e023574373868921e614cc1f985a108910ae61ab845506f214741c583ad260214047cf87bd0d761ae43d187a50f5a3ed43cf876f106e20ec15c52b98702496e3078446a2831c0453d86e70d6a3e7a80dc5230a323eda3dec53d0aad15ae29e878885731b1426486ad0776163434b856b0f7a1ed415c4edb87d6112a15cc58d0b9a0ae430347898a024502323c64f0f12115a22ac35706f214741c5838708aa144c32382c11f8a478c2af84691db61a245058d2906ce4ae49994edb8a26157c2428c07024a495c7f083f307ea43dc960868720364cb450bc58724b6409c09c8efe85830d5c88c82c1121f3b6c3f14647a3c61bbc50d44558a3a0e2c1bc8357075a4c4c22a86891a6a34a41c083730c8e4cec16283bb0ed23bcc50b81b3121d4cee4678881243b046c80f4647893a0b3c6a386471a1111567e2933b1e4211a424e8485243a0b141dd87670ed21dac78d87831f6a1e7c96486c5099240bc532863708a9487644088cb119a142482685c707f2046490e5313a6264cde3779124a6273f141ab893914d604bc7d28a771e4211a424e848511a64c4c53946478212191c99b533b8e523f2c3878fb50ed61f8c36283bb0c86132299cc49d1e4114761bc8357076a1dac3cf902f0a394cde1128d4ea66b1f3c3f849e58bc2353c4ef8a9d0b962792999cd291a8e353c1b385e2a6631a541c7932f8d6e3f0a996c51302ce04e4996511986b24462996c6870b0e409a4efc5c713bd4cae1ca8a38a6531c045894e7386ae39ca993c9d1219a29ea72dc3a10dcd367616b917a997b396c65e83011b394c9605d80bd12294c8e3fd879f0d514c86060887ca63f1c1c38d51198b921322784cf090d593e6616283ba87730acc1dc47a98f521b1228ec3b51f321da428e852722314c767da86c4a6371a2469453198bfe1b1298bc22106e54c5608c9196a627018c05e83f921421d0a938d2710fb14c461c588b4a61f1a8c372472d8a12018c2e3872ca61b046c7d8530b848e366a984d1a51e42129c37c53078d6e298a83bc699069a1ab27fac5990bb516fe3d580470b7d28d61c78a349f2f) (ReplayFast.packedGroup 6 0x1fb628087ed20b21e92555c5cd15430f9c3ba87b6952f14043de92830f4929ce1b0905694e304649434a6f8c060afc32844838c220a2c2d5844887f710c424183fa8e6b02ec50544538e6a3c6c3c387a12342114a525c431090e4422439c47710e5285681284b893ff11c454049e78a6a05fa4f2c12502c9278e7f58fdc9393137486546a18d421b9a439c46b151921be97c8eec90db0d6c1ac88fe909b128c426485180ba1042426c49d030614d486b4835807e46aa412c26b1a091fb623b855a8f4f16ac1fb47898eca1d22365c7470515191e01e81b88c17122486c45dd870e4cc22d1c38f24e516663d3864e896f00f494e4455823205920a8c087021100ee01d8151057224ba01dd1cf0075109e2d185a11fc90fce83280dc87db186c323430f9fea16642bb41518076054415c815506b63fdc2858fc5093a2a4454185c70d1211544f28d4f044a0884084415586b61b2a0a8c35b00764cdc89284a71e4204bc15c81550d2a142481a815082ab2a4c3058119203d054624f815102aa046402e817f021214d4334844681ff2a241cb8a1e807700ec07f83ed07e61a2425b830f0112460c873902905b2046409d914d06960d644e4430f807603fc1f683f30d1212dc9548a750a7e0c3c213811920421e3477987830fb24a049938a4114d229ec04382d90b8e040408492cb0d5202e4234848906ea133c53890951f61109e91e83f30d124a4486a818710e620d421383cd0aea069c0d5858310a10c3e29f92a9247a0b7c24f810913fe0c3c04385750afa06a40d3886d104a177c2e58dd2896f0d0c1b2836913c6127c8a684990232109c1e58186884f178450a8ebf1542172c4f343ed8572297c07fc03b096e0fcc34480ff0a2a022424c918313c60b7c16982d921ce40a408e84ef0272109c21683ed25ee17743f685778aee184a07fc4b700760fcc344886f0f1248f44268ef502324a440b2887313fe20b407f8575034e06ac2c1849f10a3184c6b8484da47a14f4280846913fe048c86c884d061e214423b846b14e52146532847114d50c3e16f830f02112136426846b10a10c3e08e9023200a10d41ba830e8f1314f4280834306ca278c234849f0aaa3bd43c487a302321a647da9291030e27ac1ba8d491485278e1b4836513c6048c0ae8ee102120b4c1e483cf254921be25b803b07e614f4280886f149615543d087a30f4a1e0c7da879f2502299c51f8849139e021c16c81090202122424f80b914de4b2c8e583751db1292e91e846913fe048c52590d9152e11dc2358aa4952f2a742388a96949748f423489ff21b6299c2358a6e93ff05fc0b288730a6a01fc2ba922490df0fcc344853d06860d94533886f08d211dc4f1815d02120b7c53b49e386d20d940bf81870a6a05d41e5844505de33147348747123b0c046d548739fb205fa437d1650f1112de01d886f096d032604380c890df04641f986890a020ae40c4886f1dea408477987d9250228e409d88731f1e40a44e58343223229846ce904906fa27c2439c46914b211dc2358a6121b6296a437c3f30572297225bc03b07e614f428082b902fe061c29a837525b2297425b87e10fe64a044379045147112de7f187950aaa12dc234910c90df14f428086c514c229642ff84770aa6171c22487a507ca3fea1f9cc071fc2491487483f3260521261ac891c8c9317c476e430f893e439422285ff07ca1ea20bdd0851f4e4082064c2dd021100ee01d89370076212428080c9061e1a244378501126a24e40bd81191dea408423484771de6042449887d901164d1a0bdc811101e1404948817f030e05ec1ba918523061922437c49f02120414025924d101e24d419c818302fe0464437837f120921be81087910fde0df492586b712761bc43628e4b04ca308219cc53520d63be2064c84900761404064830f85be0b4c16c817b927224149a3837d0c060ce2064c84900760c3c0908129019214f4280880f102224e443789310aa6171c3d2879f02f63ebc48f834325960dd41bf864890df12641f5918300ee426c01240c9824204a424f8109020a012c064475d86fe1ce630781830a6a4392064d24d093e14f440780252006426c21a80c906ea0fac8728933126217fc98e91c2861f4a44833818706ea0c3c16f8648861f061c1ba929120ce0c3c324c9390a7a24144988603263a154a187c17f2522493c24f880f061d103e29a8182861f4d34084804b020900ee424850926921924344803b02320c3c16f82d305b229ec4fc837d0c061b143f987ef0f2a1e7c81090cd13c50c3e324884926921a2401d906522ae04641ad8189081e29ec18789f906fe060c0ba812b007e00dc7f492fc881f046424f810900ba00dc96d92e102561ca43878695021e3bcc7da87e30306408426483751556170c36286f10bfe19da01dc35b252205fc0c3924f06ea00ec53d840f07920f34745440fa49e00ec29a840f0932460c03b8083088e111477c83ed0b06184a207c35b0a12103c301830f0d8a046c3f792c915351bae2e384c880770b7c29a849f21ca042408284450bfe012c01d86c51df21fcc4398795036519269a4884913fe1bac945864905a61ce4260849907d64b04847844a8e730d6c94991f88c9321249a489ff25161bac08c835b0eba0dfc0c185351f4a192402e92db0e1e1f8c264886f0b8e354c43691848c93)))) (q (q (ReplayFast.packedGroup 6 0x144c27d850510ca2a0c1facc07024a285c1fa902702cd15f652c90571192296c0b983f9208e262a200c017035a15d42be81a70b0e218c43492f90d0e100428285c7161a3f8472f8da52456219c18088470a7e1a6450a406fa39e22d403791e30de61bbc7bb5057a5021f64779817f023204948108a5c9eef3ddc53050478a861a6409992810fae1e0c3cc851f257d40f631d86c49eef232415b8a10916b01bc8e78f77058a0ad445a4f7780de478c377905711a53d4615c89949c7b0ae44b7406fa64e01ba5afc54d0a723bac36e8ee520792b3605280d680df411c8f186f30dde144c97b854d092a467c037817320e604dc0ca817f216a1b7c36e816d024604749328acd02c23dda037d2f7092a478c377806f264243e47f0406fa08e4bdc24a8485239e07740a490eb02460494037934525d901be3448bed1c822d7c014806f1c7a11041fb8e450b5635fc1358f511b9d43ae8f1904725ee12148e786f30a2643ac0bf925918524d1444a82b911914d165d080e1166117762ee898326670e144b953318eee02d2057c40b015d411e8f18513264e1bcc8238125264148ae2a6922aa64f4c8450bd2f70a2604947f0918d21ee19e42428a16a6431a246845259814205cc06a5173a2e633226b2c2591ac915de2b68576a2e7339c1288ba0a2c7105c0288400942f144c6039257231a3cd450b50278272409a845c29b062e282a741ce351dd20e8271ac13b026e0e826efc67105c9365e3ec8ef3036535e628993189ad335a48b18e351bbd35a66bc8d97049a35a207cc13702da496407c908a996b3a0c65a4f3b842e3cea7b8c02b23f63dc47634f7584f645ca02ccf7500b1373e2ca826b23b12c2658480591b9d425e2809096a63b14f48e6c5030aae1eb43b791cca6070e1c28e52fd80b6076297bc5130abd3f4e0a18ed080f704e403d8ef69e3b0d542818fd307691de61ee87788f8f3c743e352d18dc218ba93ec28d05260a4466f8d2723ca30aa8e0cd35191a0c1469451bd8b3a0fda807c30119ad3dd61948f7499bb0274619c5e704710a66307844a852b0a64683829518650a66807829905523372807cc29052e309a7d1ca8508de2a2a5dfcd0b186e038c5da4749977e46f41368257176d18e631c9214818b027c7bd80c50e421d42002c7490ea6072400282368107141c8074077821204140c18187010601dc8e04e5386fe4562426c49d109a060c0c38535007e1112426d3391099041e0668493020d32de08d8fa3036532c665883070602394a658ccb705f232c2647cc8f0602346293acb7108163a62760c63d0c863b02044c08905a6460a89fc501227d334e93e8cd280df163c205806f23a7474c1f35003803e00740099002a45314042e385531f361aa2822c1a726663d6a093c50f024e49d2811c67d05e105e668386e11a15041e09b8fd7032a041c0bc90229de310c4243925a9cdb12b42a781731e0645640bf926b06fe031c21a8ef124e614e272bc045005203840354e518b1a16bc20686410b991d162c787450f553666785803d1eba3d6c143856f09a3028c12144cb899613442084d859b32361472b83031ca136668228d9905f239b2822c2f725a113ae0b2816d024613942758139208944360d3910d24514b662a7817320914b3e0918186a59714241af86aca5531bcc8d252a586ca40c27d0d07322ee0ef47d05293807206fa945c1f723b1362e6bb8d8b03d63582669ccc9199a07fc669419982e6066293ed27d03ee07cc691527d9a0607e467d50fd8b7a43f293bc3cb06e549ce2fc823ca4ab331474583071b55492e25684b10d19491635186eca44b1a8c12185f90dc912460668490a417166c87b85de8e8b1d143ba83e6a3fb00340058275047e15fc17a51f9805216348e8c40b07cd0586029805709e605841b641db85de0bc400a857903b53b8e6958cfb079a346a2acc2c51dc615628e6c35507693dce2f88f72a2970d2c8a551bf8de60f528dbc145067546ae8db836c8b47168c90551a18a024aa28c2d1fd23a102a62fd80a8a1df141487751018a1244027ffc5051ffd424627c9090a05b1424816440582621012793c0331e4d135623784d4a00710bc801514b89f6452a8b2c4330bf913361cb84cca2a702f451844cd9e36133405d9276a29b183c224511388f246fa3f3c1191f5913fe3078497088d114e23980bd09fe15041fc87a108a61e0c3f34fc18d6e0de41a28fc0a2070a1c7ae8282899b3f3478d8397099a440a008c023002204aa886c0110b1144262cf8ec8a1b312fc86c50e78d6e1b2286dc3970d6e473439b87ff09963f8c3de47378e6e473284dd09b24d51cde3ff80c10e6d27fe1a7832090e727fc4398a8693ff11dc4ff506f8a0641ba86cd08f089143360978190a197140c3de50c78a02454a490c35b069624827e9cfd30ab521462e38850a12b140493e506b872e421282cc38b0a39415e16282b31435412625791129f870d5c7e150459df214e2540c473150140ee6b98da904b22f2232ac6670ca940de29e8f90a04b189c3804ffb86b6250a231c43108c53e361ad8f8c9fb30d5c3564faf8862121c2234885a64222127d3c4970ce93e96090812916924bc2776c54b20753b6623980bd0f063c6c2938523218d374e28093449ae3441452242ab856e02ec1cb86190555354e83387c5098135268338119206d) (q (ReplayFast.packedGroup 6 0x3f5c11d807f01f220a441687f6905317845008daf1baa0f141e78dcb051e36d207cc3112426433a03fc9bf068e04dc4f481c3062240a42f08a0100fe144c287868901f23a046df86f7073a06ea07cc1a9175a20a203fc137205217844df831102da01fc90781b901f215d42c388290d0e2eb60e183471b8503e609b816901f2334a5d4c227223a08c23ffd1110ffd2e7e1af812f1f2d2e761fc846d0c2e46548524b8d80c6171c23d90090fbe1f847828f8909952df60f08e24965f129c7904aab8d32452a3dac36521d91eae1c689e88dab40ac36a4779857223aa3b9cfc513e5053e283814e8e470e7c95a4083817a11bc1fc812f2142020a381d19b22bd19067ab90fc846b14fc11a45fd826227fa2efc39313d1106668690151a350c7e2bc86a505ea0cea175c69d05e1088e01682228543188c2fe41f79b7e07dc6d9429d86aa32da11ac4f9097107562988182838300dc09541bb83ae484c0ea857b001205020bcc5790bbd01b65c6829d00da2e7c12c8c7f175103d62d685cd0f6a3d3414f87aa80db2e3414e806d173e09645d68b9f04b217fc1228f3b1b9901b65c68b9f046a01b42058c8b173e09342ff81c11a123dd45a0406d973e09641268ba100da322c5cf82eb04b2091407a81b91eea06ec0048b170ada07643a28b9c81eb0f9412c85ff048a03d42258ba7077e0b8424f82e281eb0a6c15182a1173a2ec48f28b7c80db2e7c12c8b8d00da00b45cd80f504b2085458b40f5849a03d4598406d971a2e7c126825900da2e845cd85af02f101b65cf8259049a2e840368b9f04b205e4175cb8d053b2e7c11ac259173505e61028b9c80db077403687450b262e7c12c824d171a2c5c07a8215043e2cbc1f387731e9a0d2c0e340f5848a332401c915f1a1101b60ee8593173e09642f3824d03462e3411a829d053e0a6c0368b17155618d432080f5042a2e6a07acc291a0e33fc6808179083101b603687b70eea088a036c0470b260f7472882230ef21dcc3bd86931e9a1c0c38b91fb00da01ac09882eb06a603d418f87630e451d16205802d0e89322e2ff8e3498ff091477e4b9f8bfe2e3466381c119e9072e02385af03e2072a5c6c25304d62e7a597cccd04a633a20e0c2451ea645848af81dd004e010401c8b8d1bbe2cbc79d8205042631fc6788c8b1a82397c6a5927b19c2068c04e83dd0b5e011c03687111e9a1c0c8fd810b0622070468a4c7f84b231fc6768cef19d2336c20591f90296011c3bd871700d92e360ee8245171a37345d78ba9162e3cec10282130b262eb45ce8ba30816011c0a591d300d938d671a8ba5173e095c5d74e9f843e05741b94b2f967a09645974875807221d2741d2e51e2e05fa739ce73198e099c6754e7384aa09446674e5f9a96102c6a04e359c6a33c412a8d329c6b09b412c8cea9c1f383c5cf82471735383e12e824b198d380e1248b9e9bbf377c132825919cd377e678824b1a0937365d08baf049a2e7a265c4cb0105369627e930c98db1be47dc46af8d5e067a60cc3f90f0d2d7e851817e962301048ce4b0fa10e13ca586c3650d460cfa0b0c38f02c105ae092850f02d51fd616c80870201115e1fc846f08ad1e1e30e908c876f0acc1db451b8a0211ac3fa91cb0f061e1c3d087fd0aaa146c84e47f58a021a5429185190fe92b9e092850f1f412af67748019003e035a524c1730a9e12bc91f4a47a38618743d087831f9a405c92e4a17890a111245ac0bb072e063a3e3c53f09f23ec23e0d1e300b61be236cceef0aad1ace0378fe08afb41c40b6453382e6434c0bf441988b618ba200c40f08910fd64ae839713a90cc6279841902d908b60d681a9066d088e2c791d0841f14fc7d441618d6e0dec815909c82b70d6c81f4159848217c48d7411d898212a2038c47500e102ae17c8e6280b7016c037c5130d124bec09283f50b0e463202dc513080222d48f192f70dde01bc24a805b02e60de429b811d02fa15f46a780ab1ea104760c38123023a178478f8222823b265474f80ab8b8e263202dc51323c64bdc37786f300de10048e78495090a05fc08e81250d12056429785330db21b74772907302fe04940918ddf1e02036412281dd030609ec3dd82732476112405583f7237a056c2ba8a171dd63ef402d8341041d056628991e325ee1bbc379806f239e12140bf81250d12100424a817f024615348248f010446377c0c182730f7609ec0ee8245142e05641b3820d02c241cc06c820f8bba37347538c6d1c0616bc2f387c682c3153437086df1d06083c29c81611599083e5878abd15ba2b9c58885e70c6e1f020acc17f024615348248f010446377c0c1827b023a05640b68079041e08b4351833f067a1acc19882f50af2458a116c54d045a3a0c06b84350a720d5c57f422da0e617747394159827204ec0ac8e35233208b2111d2f90442088c0b684eb086a41c250bce0f1832369475c809d0b2a00c476387e5016928362f3809d016a3cfc11b415b8246056c0ac886f20e122d615c8400908f12c417a4401a39e3f14200457d8bc20884111816487eb144c1fa44018a26478c37786f325ee1214200806f108e298420084690a9a15f409d86a324623c041b3816d02d201e4107811d0fa23ef4359843516bd21a678390408afb0ab42be88bf148e29242e383f907da2832431c13703290fb605f83ec908f) (ReplayFast.packedGroup 6 0x340b492f502c916762ce859b1fc9338e1ad919699b700340484cbb8a1e463265ac03d037d211e2598846992b1214831431d863a27f22d8c2790fa90a5e14b85b097230d7c1a689028ecb14b42568f3d0836111a257c1ab096212bc2f885a50b1118f61e08b908ad315a48ae45b18b62071a30fc5e917ca18f42d687530eca187a645d2070ea130de14991f097cb0a4c8fb4bdb843606fa5e1c4ad096607060ae81c08d1712c4256859b0d1517ae32b85eb0c592e4637086f88f13135c95946218b6201243c4862096fb09141268ec9172128165028be5049637ca5aeca051c4d2d465a8825d04ca092c6b64b51969e2f0c1238bda969f093412f8bb6961b4774206917e957b0de47df4a498cba1bf2315c56d0ade18aa523c4ad0a71007e00c801f01a511762a584e108ba14e250ac3a1261e0e9a435ccb510d6478465d49ff802a006c069486b996a47841818c94865b3b7c1d041db865a076a420ce0f22e51d0e8178742907f065c1ef8fe89017070c8394803900621ac41f82b7100d200e40188410566202a401c2b5058a200a062c2a5018921c62ee8a1083f300d40fc4069805201a2150c6bf054121b609d8b0c870f0e1c999482784ba4a2a2cbc01f104d080e2cb820283df09340f7486184ee3d9242dc67920f1119e233819690af48e40cb464984f21922429d22f032d213e15982b113e11f4628290bc812f0d2404b41d3845a074a398c52b0fa117de2fb8730909713ec50a4043844a010a422c509217d209e00e8f329043140c82646d186ae21b222bc53523590fa61c7932a840700d41f442018da2404422b41f98b2e45f40cf41f7822212ec01f812a83df0a4404f921e816302c43f28dce816300c407280b0822b045479641ed84be09945cd41eb9b1a09945de41e783ce07ac10181ff03fa2d420f5c1e7169e36cc1008dbe83cf079c0f681e903d62d920f6c1e716b207c471241e783ce07bc0f68b5c83bf07dc0ef8d8b03ce07bc6bd41f7904207dc0f981f91b6920866b08d5f03fe358a0efc1df03ca2df20a0c1ab0016007c0518140900b16548ee47999a9a1e6431d863d1a951e6668286371a051e1618089fe8e6f050c978472b85923d240e346a784ea4582314c62919c60a4c66d4629852e0a3467944ab872e1cda229c11921290c9e15e8160832f214c0cb83270956114c43086290dea216c86d883c8c53114c2c08861064e214c2bd885d0dee18a430b8bad0b0a15cc3428d5888a712ac19388530de61bc442d885d0a0214f423885550f4a1e7c353881108a63b54422445390a60c9c25586f30de21a9c408885b1b5e214c0cb832709561bcc37886a71022216c097885d0a7a495c286884f0e56114c3f68821100a0d0c16c88268d4f216c42e84710a0214f42aa87a50f3e345494088448957065c15c884a864f12ac926832715c612aa193c32710b912ae0cb818910a6007c00c80d5100a02f461b4327909e3c7c8b74197832e204428484ab10b6206c0b992d90d6a0c9c425835f0d4e42d45d6884510ae1a64897853f0d56046489187d88d4f292440d4327903612ac42d81730a9e33b20cbc81b0956216c02d857b026e153c28992650b0a1a9c2af8173026e153c2899265003e00640cb8195064e035c07d90c88a371e143fd8b9c8957206c28d84ab247a2af4255c8531916204442784ab200e211434c8353107a11ac29e913f148e171c430887110b912ae4298c8b109e11ac1fc88110a02150c42b84ab22161e846e0869902621e626e5c5011f5604648bb4c8b9022322c42b9007221e21126e0d0071089146e40d884b0a362044280853d0aae1e943cf90772596211434a8fbb10c136be7d988568a37206c425850110a60f7c09b8173180e41cc7748857070602e429d8daf109e470c28d87a510c21e7c85a9077108936be40d8ae3157936a630e838d0dad363e1c6820e9ad34cd48734d4186c244ea438c3df0b0a15cc3788ff12485209e37b924f07364a3a411c8230b8e172c413482390e217244114d158b0a008c1b2839b05ea3e4a683ce29051a3702677c21b25d133b62579171247d337e1ef83e32481331e6d48c1f04a2385a657c24b17690a6624f82989917143492b4bb1a39245849234bad8a16495a5a2c6c71f6a3e5258bc3df07c64532584d00714852b8e1ef83e324592af609b8abc942705f429c49ff860e3432221c3df07c6110a27ec4fd06f24c32418c5030f7a1e8c7da86b70a7a3eda414c38f0a391f7635b87dc8fef32bc5a282fb0602363a10ec21d25251d2691b87488f4f0e4c806476191d226f405e8aa68e0b2ef45e9825317f10c6e2f3915c83870c6c0e144f989f64a021cec4f90733171c354431b86360e641ce83831416287450d869b21061fec3cf8fc514260d2c804434781c62c5a18dd2ad03850c661bf92c483870e741c18a1d212e28620ddc7a70c1a0fda083c37d1ad101fe4f489bf020e0c4441681bb068e070c66f807f06220dba083c9bf00fe0e0c1ce890513fa04c44ff80f98ec61fec868407f80fe0b7c8bd89bf13d20d1c0e1869900fe0b7c188854f106220b44f9810720a614144fa87d70fc2150c1fc876101f20c6436989fd0de20e747f88b08863320b418883830bbe0c640dd89fd0e0a1bc457140f9905a0c4418d83830bbe45e40dd89fd05de1bc46dd407f906226fc09b89e90386))) (q (q (ReplayFast.packedGroup 6 0x1a7c33e833a9acb11a433a46c9a66a1b22249c3c5078e388a066c197019a124c2334d6196b6038462c4d2d8c1e3e9a68ac24b17492e760058b9c8c9f171c327434d8d320d347844965869a259483b4b9d886a435a487c4750b8e0ada356c90f0d59193e30b864f0f921e0c7e68b9c83c7078c7b8415b82ba056a687c3ad0da12d3e2c68d60904f09945a747d1879e49e2058c09b016117a601585e88c4b164441345978026165a311c6250c46189c0cb85888e6308b47d243318a2a0cc20afc47b0fa103d60f880f482b7057c398411b8236056a3d7c5ad0f5d32c615c8878868f44849a280e7068d32461d6836d06ae346a5d8cc911121188633e8cba8553113c15486208dab4c4428e45238b3a16ca22ccefd17610ede30e838d05660edc65886d50ece133c29184589a1b3bb483e4091882a0242681c145039a0cf230dc38d112117ce30d9300823f3c542f94117823e045a5a6c609169933c67a5861299db0e344b94389871a0e244594cd184d62e921dbc38d076d32c68158da894173b3c50545bd89e616f497e4ca78512112422384951e7932961c288ba99471c840614c9fa0c212e22aec6ef0ab9325e30891ee8c5b0acc1dd457f8af215fa18bce4d1b7a0c5c735457f8afe18b2068c61b24b9033e06780d10049324634a838d265d321e159850906be0e1434c8f08986b126c92d4beb825e49b215bc3f9056d26b623689ac959b133c85b48b5827205b20b7c8b502de41aa350cd150d410fb630b8200856f0adc1f64a7388f63d0a3cdc0ed19f5021604282268f0f3e6c83b4305860a1e6a320c09516d1148682584d314e5147e290851e866b1874100433386660cd4320451f8a3e42ea195c6371c490ca619583290c811abe1cb80c10f0d117602b84e10a72117456642038d5e080a5efc1df03ce00e47ae4bcf96ce07c46e147059ada37cc38282511b191186066928909de10c423041f59c9636ac0fa8b7a81572f3c5dd825f01552f3e17c8bc6972b2e547344bbb977635d41328d8282f315c40bc4bb986d243525cacd7f1d152d4602385af22e9124e1f1849295b337845f482551c651c9612582611bf91a0e94a8683261638da341d14f0492360222fc3e107c6117c0cb41bda27206f2249c3e108c2065a176c5870d3e0094176868288c3124c23042bb95b21c946bb41b183620aec6bb482580da33c20f6c82503da335412e8bae904b33244128ba095b72d4456d41b9807208240dc4b9384ca376a5aecdf5193e0bec6f64afb9bca2f7c1328e1495e72bcc1258259194d2bce5c9824d172921b643691fd1e8128165028b5c8e071c0c7f24aed848e09745f049e193c2360256dcbeb15b609ac6b24adb9772094c5e74ad9a46a359c1268d8c956f2b6456d8ab695d732c46818c9695b72b6c12f8af305f22bea56dcaed05f22baa56cd221186a2b6c1328ad8986b0be41358af297932f2461a8ca50602386a61ac30705f2328a5e4cd77238e32424f0cde704a22fba4e0ce4704d62fba4b0cbc91b02092c6b941eb83d635da450c2651b1921b62b7857120ea08fa39bcda71bee092c5fe4725a46637722ddc2ad236a097c12e8c1e896f322417d8d10883303dc1e843f5873621b218fc06312c1075e19b85bb03ad0c26297924486071af433c86ec85ff16f490840f781ee0efc6df82cd05ef0bdc17f83f50f8a0c2217fc31f05ef0bfc17b8d0f0e4a0c0c66584b71a2d0bde17c82f705f634d466784b7190d0bfe68d8d0d08320bfc64284b71a511c966868d0f060a320a184c3091a36333c1838c8686131c94666830919091c96181830518f90fd669a8d290606335a0ecc53513c1075e0eb81d90d4646da07bc737079a0b3407b827d0e8e100218fc2fd23823cb4006929c85fb00f497285711eb503de16682d505a636fc39b8cd1079a0ab44e088a113a634b418f83f512ba1bcc05d89d1146a11f43d6872501ee017417e835b11fa21b47c98ced02ca49143e291e518690bf66668d291dc630ac17e89ff1e5a3432696c9c51bbe0d2c34c86f313a211f42b54cd18e6e0f346df8cd0997339ac6c98dcd060e3a3c3e28cb899a334b468e830319a137367358d9305f2395239bcdbf06fe0f5218fd1790286066c39b831f1ea936fe1e792ab1b7d0fd61fa89c09b7f0b346e683651b7e27426e6c2cd06de0b346e68dcf1bc60f241e783c307ea1a8c37385370305378e16689c09bbf27141c989d49b9f0b34803836e9b9b0f3c96e4dc18df2158a6dfc5010f7a1e9494189c49b6b0b7c9a14db382e6417a6bec13702cd2fae5a88d7d1bc609445f54daf8a7e1adc1af869520ba1aaa6c8c2b3071a362e81590849b0f190c3ed4d7f85f236aa6bdcedd25ad21c66ef8dcc816309ac05845dd8bba21c451c8391131535b6382825904d6359a6b1ce2b1c3e0be46bf4d618c6e4852680c59300660f9a3d7c6370f5d30a66148b39185a039c6804c29985203ac0798b1c98532cc40748c289757340459c80ed175528ae515838d071e25da515ca2b071626aa43ac5a504fa21d4220827d1e7a3ca410b842c8bd316440fd8ec6846f17a414f82368b7f00a42df4d5f841647923a6c5a505023b22165c24d01ce0a440f7874d059535367488e010536372268ac6bd0d7e3f748c34d039b220bec6c34cf3a1163392676c6bd02760d947c983d11dca4b9416682d3002a) (ReplayFast.packedGroup 6 0x30c077429f8056197441d80d881d31cb41b986d10d122d9a033c6710dde1bd403380e925ee3c8449d835f053e0a961688380853f0dcc98d40e9881a0e0c15683751b15019e015866900ce0b747d780d880cf19c497b802b0cde1bbc37a837501d20aa42518f2100760a9447d89ab06ba0a7c033927716c90aa606c876305c103a697b82ad06ea1a5407484a30abe0ae479084f5054a0d7414f86b10fc61dbc1d9838d11da36bc4bd40e9855a0dd415480e91b2225ca154d2f7055110369308ed085531a541ba80e9111a21e41ae85090d5900ae33886690cba1bd401582dd05a20aa4206444d8a7e1b1a206c3b7081a03044f88c311b7a01b21dbd0810abd0aa601582dd0ce21974377837525ee0aa479084a1081a157c26f8ee9089a0ae41db88fb00c626aa1dbc3b700c60d7c1dc8976855319c497b802b05ba19a432e86ef0c6a0dd4790840d0abe137c774844d03ba2cfc59c8b3d163a113c2f282a9165a0834599835f0bea24521dbcddb11da0edc47a40e9871e362a015c6710dea00ac07492f706e6343c599444d9962233c15c8daf11391036913846481d31bd4377867101d2277435b92f711fe0dd47908da513b503a633886f50dde1974337802b02060dd425092f71e42157c26d84df08ca3ba40608b290187172c0748361127902c606180b0880f01b459e42a58076256c4b38d8f12c50a7e01d85cb11e626ac6d789a483f7266c4d0861d12e900ae01586710dea040c17040ef8a7e364a074ca831512031629f84fb0fd5030e4e189dd007618744af849113b102c64ee89db214e14fc924402b8ce219bc334865d0dde1bd431a8551048a0b5c139827b0162030c06288a5114600ac70681fb1add031663b8c731716310c07781fb1145030e122855108fe030c15289c3116e03a40708bc103f63042061c0c5116e0a7c06140c5818a31bc0778b86818b03146388b85187e02742f4873b0e9630ca062c40d01de2dfc5c481fb0b221d042f440c38a92228c45b88df0c3a2364245846511ae136c27784ed09c2172c2de8c46816309ec13982d7048a19c433786690cba18d42a880c3005638346b781fb016100ae062809f114a00ac6cf8eb10f3a3052015c045080e2f1460b802b03f6103438a85e8880f00a46f1871f0e121e2c2408eb71b4616542f38606818b31dc6398b8b18860274077879c818719c433786690cba1bbc2a8847f080e01147bd874f0e7a030c07480e118262f0460881fb1009030e7bd87510e42027c15280c5113e22ec061844d25ee1c9c44244078ce219bc334865d0dde18d42a8848d0b5a18e45bf8b8703f6103444f88a90c3a101a31cc029013a02b438f87090f16120463a8c410b2a18e2240c40d090116b65c28c3f18de02743ce448d8cde19a431a848d01de2dfc5c38b8903f616342d68b0c891b19c4616447f8c6a12343e188a7089e11fc5db8bd903f61034203447f8052378c38f878b08fd229e6b58e0918062f5a3e1cc5318a2313c3e18b80914b03a40708c148163384c62a8bdd1c1602c46b7448d891a2f5c0748b80891b03840778c4e880f229424688a681d7101c0754c0381361e725f3c54d0dc617da5b6c11305dd03ae74d8b6d08163a4a072c0eb1c6e0392075c0eb1705039662c80e51c6103ae5f380eb18053936009911a9c4b4a440c180371c4938de07880e318c5389e7398ba4847f091411f44239c4e108a204c40903f138d607391d49c5301347894dfb80724a726cac0471c512dbe933863096d7105c7bc4b4f9e622d3a203c4071d2a10345b54407880e10245b74b0f961e3a726b0c647030d2c3e6fd82531b291f968798a46884735845f3423d848a08f220bc54f161d0cf68438ee8816f105c21184f281672d2419e40038166000c05b40d581aa1f947ac452f89c614bc3724e29805201aa713ce271632038c5934e2781ce03b45c14e2582ea04aa6dfd1e31dce02523f2c05301a9067e6df87e5033d37966df87e523b136fe0188f6e816b02746df80b48f8716345a78de50f86000c38e80b2800b179c146911f0009388e0ae8bd49c37081c8f2479d805648242f447418e821e746fe4e0f8b6e082c7aa4dfd8c6e47ca1f3c03326620f9a6f9c245254137b66e782829bcb02dc7978638815f16340574de38136483207fc0ff133137863fd879f108915be2b792e89bbf49d47504ddd8bf2134218fc061063d376e77d88788183376c90b80bb018223626edc897133602fc4ba4dcf8be202a47c182429b9b3c5429c4dc381523d8a6dfcf3f17c936f612084469b53491c2208f209b4f15c47bf46c18bf21b026c9c6950d6e2d126c6ccf51a12092c5d9486991021adc43449d78076262a14cc2d705323f143078c3513ae3cf4142843309a136260368d32999f09746674d8397ee36241288df099a334cc6688cce85cb09141724d7f884e33c26bbc6b71b49228612e88a09aeb0e4c8684d6d8d5e22e268dcf5b051518868a28d1a87ab47d41ea44c58a1e188426249d785ae4cb2434c93112720fb449948498176454a3b1c27f19291cb639688a300ce235a396c06300c2275a327cb8d09a61cb2190c7fb0ec60c822a2c2031a3d1046434884887db171c282847b0d2a0fb428d83f90c9e1df407384108a3f1a5430b854507f2147a2a2c6950a8a171c28d83f921dd0e6628283988677143c09d8cbb098a)) (q (ReplayFast.packedGroup 6 0xae041806701e600ac3e0835b125d020e1e68083041b127408441e38696290a0d8c51321d9020e1bf86f3079a0f04033802b06b60d0c0418fc506ea0354285883703623f4c790846903c623e44ac894d129232b41fc86af1235078e22c834306b221a4445890b12020afc30192cd1b5239120d8c92b069621fc4968923124a040e35b83ec81ab3f141a180d5023e040c49c411f8a9220dc41d84d709ba137c961833f023e3e12081c93b06ba220206ac92b020603541a5887f08f6248a081c34b124d03561a5887f125a240c49185c70655020e7e285490a264bdc83989e502ca27240b6883702fa048c27281970106090421e84350afa03540d3834715b62002041c53925ce0fdc678844880cf020c99c806700b606c40818fbb06da4c6a081c08300ce016c0d88102810706c4079802b14c206c407980831191046e29f811a8107020c07981b100ce016c01581731f8a10c4106848a8107019c02d81b101e600ac0f1894311ba267c90e8a910a1611fc5438083106e2a32110c64f243a2a0a106c64f14b1078e07981b1119203cc0d8806700b6106c1b6831106e60e0412284ed0f7609ec110820d0ec603640608c31184a2c746178c270c0217140f144ed868e13b4285883701b113b63448b41176603b4684441b81e606c446481b107020fa420d876301b1136e8438ed08973403c68b44a799fe2e9c0768b36890335dc4ce441b96662e8c0708c2a87d32ccc3cd8ba285770aec531432b8c0614fc6b48a6e858312b46bf40678362019a15dc3e9090106c601583cd07961bcc0d8837f0a920b0425684591a524b0433d908f1af60aec4fd42c187964c6a0d8c37f2636106c22c9339095a129c2a48375065606c469492c10cf6423c6bd82bb058222c20d8c90b03622402195c37f2636106c1ba869509721424422849123161f6496090f71f0e18547da908f1c9e40f419544918a121a544228e2b231612443ec44b986fe129c98d8459095a152469492c10cf6423c6bd82bb1209106e22c8f210a1612b42a4841b046216749238687258219ec87c8da71af6100c5028772861f242c4a586030b8e3a141878e7e894f0594092931a88ff142423f90670fc2046494d447fa67a11fa160cee305822cca248cfb52079123623d85c700c61c2c804441b8462089c20d85b71e31122e49e893f121e2442160c2bf05811206902898488ff125496a43f3857225aa1aec6b7120a24d449986030a7e1b241ae42c180c61dca079c3ad00560dd4160817301e61be485a83571fee127499c817f09ea1034084811907060ab41d987690ed63bcc3cf83f30a7e12e21f9d281147d03ce1608173075a00ac37c87c1216a0d5c1b6931b058205cc1d6802b0df242d43e08357070210c40cb8fc506da03cc2a48f210916491c21d8a470dba3b4409683f308fe120443f447f926224cc282847e89032494491890f12190fce16083ad00561be43e08173216a0d5c1c08431032e122c25a817f1f8a0db407983f30901122e790817302fe3f142a49305106a122c308843d0fc9122e0b9817f0252142c256854921ea42cc843833d08ba3b4436f8b6a89033c847e28173216a1524923843b148e1b74768812d117a232c466850908ff1a642e3854307f22bf487d43f3848a0b1467d8b3304f601846948ccd106a1512160c3ad00561f041d682c102073fdc24e9339020604241c087bb0ec6437c7af817f1e1a0fca160c2c108eb0ae447742c1875a03cc1ba83810582114615c889485830d547e282c507761da477981b305720b047908689226e2692160c355058a0eec3b5877d0f3e1da47da87670f0609147e28469090a057c160901b108a132436289a3099e1ebc22840f3875a00ac3e080f300560dd423a817308fe3fdc24e848109ea103408490b507060ab44b28a4288ff11d41d6802b0df211fc49c44818922065c7818173075a21dc4ac817f195a13f45568db324d6032c7eb8143074511fe0b990b51486234c6438a1a88eb00ac7a84465857223e2218c431090a20dc41d8dc10db61e221aec61708ea1b32079c3ad00561b3c37c40ef8c3a2532063c2450701030e1af85c700c611ec26540678df200ae033802b0dde1bd406180c71af22512063c49b018e03cc4d040c7893605547908a92818735e401580c700ce1bbc37a80c306ea126c2068f21070603bc24d840d07060a7a061c35d0c1e126c86f802b0dea0dd42508f2102fe030c08c8c290162233a227c35b01050d7603386f500560d74478889712ea213c250900113310d7624d80670dde1bd41ba8f21054a0aa6488839701dd0a9615283971aee288a152c29f01dd06ee35b869524e23f62033c06700561bd424d80f382e6128479083b701d30e04061d2b90c1e0294225817f007e06ea033cd79018600ac37782b900ce031c44e40678942030c37782b9135623ec015806300ce2cc2061c02b0186031e253810881870dd4015835709363c843448d091682351c07980c5119d02c627d853f193d019e15989808057019c01586710cd21bbc37a837525ee030c0b9840d1e420e0c07780e905ba0b5c063817f13e208ec1b986470e0a0d8405840e986ea4bdc790840d070603bc25082a501d10a7e34a8de12109083e0368d5481df25141078940818719c497b80670dde1bd41ba829f05ba128c2af8f21007613d44af89a1133a) (ReplayFast.packedGroup 6 0x302a190c88b064221fa07cca43111222e407c88e88c3f018406a460b8a121b4a300c185220600f414145fd8f7a3e6c049432190fa0c8443c45e991660e5c44945c58a0217242aa85bb9f36132207cc5fd072603e2190c13306423ff2233c0610b75007e00f84668b7f04ec2a686a30b7a0fd22ddc503025e1cbc8c0459d8b3a4af22d6cccb05f63332290c9950a42257200ac01519b516662cc85568b471a641ce459d8aae1e8478d859d099a35c22ceca0b1439164630e8fce8afb1c342f08e81078e39c21f6c3ed1cdd0ffe24583ff20a9151630c90aa8a871ffc36b4523a366346218acd2b1a320c5467244fd8c523f9a276c0392089139e6cc8100892702a429c449189ba1a748c642398bce3c9411c448b895a3bb2240ca97123d11fe0da8ba888cb27d41fd89f288bb35244e6443d86b6487205ac24b01690c3e132830e88630d5c490441b8b1a37f21f6c3c109250eee0158700876f26fc16d89f086bb091439b40ab855a02aa1aac02b194d0ce60f88b50861f2df441342b788f60ada176c58505d90b66273845c859f07745ef42bf83e216fa0ecc27d03b10a4e149861e823b1ae408e42bb85a60b6403f406d80da34ea154c82f10561ec2152c2451082055c0f6429d879a210214cc24504421f542dd89c1236908864f08aed12c1078e5f0826b1ae506760d591150339066629e86d882ab0e7c839414d82a63fcc2aa40fb99ee0f3467340f380da355a074c79f0efa057a06ac35b196d00ee031850706be00ea049c6951089023e63d80e31c95020e2d182ba805700ac955403b88f63e645c685c7159a1daa015c03b01aa020c01591cf125d00ae01d808301aa00ac02d892e8057066401d80d5010600ac1ba86ef09364bdc4a2808f21720aa2047c1e311e100ee04780d50106275c0a4802b011e127499c84a319be047c01b90650126020c1c082cf048a077401d868901aa435c37780df01f63eec31e80a912420db45fd8df51c563a2404e8c368077023c041803b011e127425193390056337c08f803702fa020c6e0814901aa0dd483280f301260edc16e80e881e712044d0408f81e6052406a80830056017437c814d02aa142c79a8fc5011e013434886a30d3a24848c6811925c105560a480d5010600ac02e8155119e019c65b41558056017404180d501e605547e2835b044105560a48a911ff632da0a6c02b0292078c07980d50106267c44b835b1f8a193c4cc40f38056052414c86ef01aa020c1ba90b901e612040a48375054903ce54981551341035604180d50f8203cc0a6802b0946127466f9339023e455c01b906517aa182c15f414d8106035437c87c1005603cc0a6830f094605cc07d8f031f7618f41b6838102fe2f541678357093a4ce43448e79053a38aa187c7c112710afe1c082cf24a50a7631f8e88829b020c0a6829d01e6128c015849d19be4ce408f8689023200dc30584a300760d7c80f8d47135a269208fc17f023e14d400490d6829b03cc015805d06ea05cc07d838306ae053214ec375005603540798083057e017401d829d267226da15fc35f00ba05cc07d8383029b0ed43b58fcb20d20532079c0f30daa0afc44a80f386720c3c16280f300b60dd47e2835707761dac3cf84c90b8e24c219cc30f005601741ba83551f321dac195c79f1f960d543a1430f81e6016c06a82bf08ca03cc02d80d506ae0afc015805d0a9232dc7e282b9213e26dc52184ad0a16424a15fc0f300b600ac0f1cfc5003103ce04186f901ab35e404180f303c61bbc06a90b914f1078e01582990dde035415c81e28533128400c41e386ae487447d419981061be208fc17f0a6a0ce400790d681ab1a541ba86b71f8603541c78cec809b01340288efe81e72cbc14c838081ab1b3c041931301061b3c37c84a100560d5c00c80fb165e0e0c86086d2803305cc06a801916bd03560b98b5f1c9a002400b804b0679020e04186f50de60dd4656811f01aa128c99c90c114ee11343f98795061d035608f80830de61bd4656837f07960f341e0802b06ea03cc06a8aad1b4a2562079c54901e5035653b8cad018a369406a411f81061bcc37a8a7f0d661bd4041837514ee031405881190dd2078a041c08306fe1bcc1ba811f0332128c99c90c113fa180c36287f30fde1e543cf82bf061f127483f42bf92aa2a7c1ad86ea8333047c1bf86f507960f34015854901e6047c041837f0dea1bcc1e583cd07820dd44fe868903320d6c46a82bf1c5506667e2868901aa0c3a08fc08306fe1bd4379802b00ba0dd497b84690d661a244fe81990c06128c04386c5023e10944ef8d4e83334bdc234808306fe1bcc015805d06ea27f430186c51f8a1fc43e7811f119e2a7c2e38a6e823f1fbc8488a6c81e7142c22c8fc501e5020e1ba837f06564ce401583c101f60d7425190c10332180c34a86f30dea0f2c041934b0fde1e7c35488450b8e251a041c53f01061b0c08f915a83331a5435b87730b8e2d1429f89f681f7066407d840c86bb473c195c37f0dea1bcc1e583cd078200ac1ba832b07da3f142a4835d0d1224d41ad849087db12d4062835b01a90d76285845901e50cae1bf83750a261adc7e288370d66020c34488cf06560afc684432b8ee60fb450140f39e6a12b404a808f2186013429140838a7e1adc27d844d1b261fa42e38fcd21522992033c35b1105))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c379807106321ac44de848d13550f5e0a4807109020fea1a7c369069e0f5c217835180e211741d5915b01ee0d4468e442f8d5a23ea1ebc37f06d2061c092868906ab0dfc0c1807108ba0b3430b434f86fe060c29b85350a6201c495486f30a2e11742b18fb9090a13743728be706aa09f42f590f7085d0c86038845d22b64b8c07b40f986d201c418c832107ae16740a48fc508ba0eac8ad82cd01ee17841a7846701f11676358889c87af0dfc1b481830a6e14d47e2807106324aa4379845d0ac63ee41fd92ef1b7e121426e834f0bc21b9490d8b6f06aa17ac87b85e886430da41bf818702320f5c46a807108ba456c07b83210d6615be0bd88ce87af0dfc95486f3119e0f5c1fd441980e21062240c1dd069e018432043fb80e203dc1ed43d38c3e06121b4ce5306d10e5630588e686d30f4c1b4913d0ade12041b483d30b3a0fec4dd83950a120d4c36943fb86d20f4c2b783fa8b3b0f4c1b4913d0ade221c47b895702661adc48c43d580e20f521e9c36914820da44c983690ade24dc098837f00e2167416a86f107a60e0c0c8912b0e6516762b7859d06d224dc09883530d32234453d8d49171a29a21b4c369152e188428087bd0f4a3f2c3d08f1b025e0dfc03888bd209603dc30c83d08c432a5c2b7891e8903231452a898712521adc0978a0e832312040c8461f8c1e437a30cc3830e6a433230bc1d9085d17a65e78e7e8adf15bc2ce45bf8306183c58b92d31df21004145807b1e7915be1bf856e8b3b16741bf8a410b770d2c34e459d86fe061c08c8a971f5a28fa17bc07106fe0bda2ccc18324ce440c29a82430be2120c68d45259b86090a217cd851dc221aa03cc07911690e462178891072617a20f3c8c7113a0e4445d41df83ce37ec0ef4321864221fa290c619222e410c85544a39136224434a83610a12172430c84a28a2f00ac8df432186a20c82251d155214d0e562518393072a25f2251d2971375120650c88d10176264a1eac3d507a10fd6280853d0b310c261fa807b0a2a480418485be88cf1724738445d80560f441ed86f3075510be1ca85e883c30f1c6728cd903c234aa1ebc35122cd053634a93232109025e1bf92ce80e3394c038875d012e0d8c0a6409780e205342da809706d20dbc4c94369952e260a04bc097029a16d41b4807106fe0f5c1b783fb926e29f47e38a4087af0d0c1eb8119030205c429e84810a0616747fc43d7a0de120204bc14d0b6a4aa403886f106d20b541bf83430c720f5c1c183fb11a224dc09786211482286434c8509220a025c39981711f964c540c043fb8c421204519906e86df1bd48d242c3a55a24da0a6c07105aa0dfc30786cb0801024e29e8503029901de4ca846711a501c672982c300e24a44169807706c60d9404942c385864a4408c807706c60d0c1b789d120de25721b7c07125220b4c1bf807703aa0d8c1b7842f2006060c881852b0a6e0fec1b1920325d10fee6e7928c86df01c403b83652522419400882d306fe4b4c0ea8363030638942e2852b1df2042428b85e1007a1224194c3290f650b0e038929105a601dc1b1836507f6024e99c84a322ae4194711810122d20422038c52106de01dc1b183430a4a4aa4790850b0a1216ec038895d13a6275409786950c9e1172038c509012626544cb85c9058601c43614093825e412c38787e32232024c53f45bb91a623548c58617106e2332292c52100ee0d8c2928991112a187c4ae45258b76149421e89ce8b7710f453b4525825e44044678d970a4914861b7807706c60d94290850b0823220447e8fc5106e24c420889328a430dbc03b836306ca0dfc11ac93511fa24e488c8fc50fb2061c4988ef3023208d21b7c07707f60d0c1bf83630a42264c1b1834306fe1484097836e8a4314242dd853d112a18f429045bb8c7e41ba1fdc07706ca24dc1a1807706ca0d8c28088fd12721ef42e485ba86df234453d910113a101de32383fb06fe0d0c35482d32522400c99c92d3023204841b7807713060fec35482d306fe191c801933925a64a44090836f0686046403b891f20de290203bc18302e201dc35786991326206c2b58081253d1abe0988699108a41bc97087d700ba3c6c08080b914320e440c94077926e24e434c856b0a7a2044914846900ee24c2354c64707f61aa452186af2552247c1a188bd148a1a547e28b8d14751abe354898307f61aa4521891f0c8e0d0c52087ed20de28ec08c90668d53191c35486af0d724aa434c88450fae3f347908995132e42b4361c485131d1ae695486b18a124a8c53f88d51f8a441c53646af87f623bc32392a907f61ab649d8fc52546141449846a9952e1aa4323834311a229ec3278f8d14d11aa61fd8a97126d191e1fd91aa8b8b126403b43fb86fe0fec2b7c125030d0fee1b4837f0686171402d91e324ce0f141e783fb25224b3c0ae91030202090c2b78f0a8c733b8489882ee87f71a2432388bd138a29145218a3f0b920b0c31c8e410c2a185c2f083fb1479191e323895d112a26544cb89910b920b0c31c8e410c2a185c2f083fb131d191e32389cf119e29dc53c82c3072a38e22e2c36906fe1aa42e282d32522057427346a986fe0d0c34eca4114ea191e8b3863f8232061a2e2c36906862a5c45e89c5148614f423e85c48c7b3fcc3de459988fa166231cc4fb231518a671d8b7301da) (q (ReplayFast.packedGroup 6 0x1c673991bb1c4d007e66c8d5704d62ed2008c37f00221ce400f406f8f3e13e2008c37f22b20042030cb4d051500460088071003e4a4416992d307b61bcc42b81830a6a14dc030810f267204ac01b820c80c3144c80284ea80a72b8c2e24011803e0b4c03883d107b61bdc36f839b0a9a4a4496981d50022400c090814f107e0184935808102020424029805708d213cc27a89930ab61e943cf92811305018600f82d3252201c41e883db0dee0184008900325a6153436f81d5029e060c0b88121107e49ac040810100a6015402b822f09e6170c27a801f05a64b4c41f8081021211a408080b900e20f441cd838300de24dc09781930e661e7c8288a4080df3fe42ad87a11e36064c099891e8023007c03081d505a601c41e883db0dee1b7c1cd854d25224194086806f003e4a44832801105a64b4c03881831c4a11fc77c406f9b32139c08280b717a9018600f807105a60f6c1e886f707364a44092806100f202244c8801f252204948d0807105a60f441c1811914ce053c04387f5021202e4234806f02e2060a03cc5bb14a101be29e80f90aaa1e8478d819309a648a2030c01f2522049404491a105a601c41e883db0dee0e6c08c90210f1a3bcc78d87a300c2053c043810908d2156c2dd898680c3007c9488125234201c416983d10706053c04387f5021202e4234855b030605c40c981331481013e077891a809b0e440f3401f803e0524026807100de018403c837f0632401c7e2804f059a03dc38685e1012a025c18f8b3a812f128c44e404f87a20e0c14f8996803f01340379007003e013c477401f86fe01840c38fc500e20c64037900700f2007c1e8815b070623e443c88fb11e629cc47640798736145a026c04d059a0bda026c04d06fe01c41e88383025e060c0c381710232063403b8732809b0134166837f00e2018418c804f0822142c11a404f86fe01840c181751f8a0b340378071009d013604b806f06fe01c40308319200e0f441c1839b003e060c29a8483030e499c0a792d300f214c47e2893b127242143fe87570ff61e7c34a811902f64b4c2a4834f0a1649ac0a281cd0b6608bc02686a50d3e325c143823305560e64489409782da0b34038806100de0dfc7e2818302ea2204027c0970276478c0d8804f078e4bc20b6c37f00c201bc0388319200e0f441cd801f11021ba40add267029e4b4c03cc51300f23ef20a7c183030e1664298852b0a6e00fc01e8ded080101ee1ad864e80ef3f2c3cf902c80c30dfc0c185350a5614c40c3926700de01c4803807707aa0e0c03d814f00c20b543078ef1162e0f6c969828b0802111c14391eb007a3cf425d846904860ccc78a80b30d22056c161850902da264c06c812f052a064451384d5145905b61ad839482b714042ad87a10f4a3f343cf9085108a24ea030c06f00c201dc03d814f06fe0f541c181870232060c0b88071200e1bdc1ed83fb059a056c50c8aaf11ca05bc4dc415b92720d84837857c829f0dfc0388097254a053c16a85be829f1a2403886f707f60d64745407b86fe01dc1ea8383030614d4295926700c201bc038900700f613fc37b83fb030e046437b801f029e4adc4ac817b12a501ee1bf81830a5614c40378071012e04ec7c785151dee0bfc2cc81d903c203da03bc37f030e04640c185370a6a01840378071200e1a8c1cd903307a2106437682cd03ae1f1403d815b14f624e41b0807682b7025c95290d708d229ec07ccef514ed01ee819839b0612130449c8361155201de29e807680c301841bf863500e201ec37b83db07f60b342e4877080f70dfc0c38119030614dc295853100de01c4351839b07a2106437682ad059a172430a81d70bee0bf414485ff0c961f346a0837f030e0464038806f07360f4415681830a6e1a8c37686150832172416681d705fa14c429585f7051217fc32587cb1de640843e6879f0fa61e047f187c50c6a0184116853524ce01ec81881291e2e1614176925f0e622d248ed85bd08d213d42ad893680f717248d088cf01f2025c86b84690ab63ffc54d406186fe060c29592670c6a01bc038900700c21bdc00f83fb029e4adc03d414f830e13041f5930508020fc434f919080f701c4037837f030e018431a9007003e1bdc1fd83db059a04640c1814f0f1e24d41bf818302ea499c03880970276145403d816d0d1213b47888d84829f172453c81190a7e212c348893b027614540ad816c80c30dfc0c38119030614dc295853100de01c480386a307360f4420c86ed055a0b342e4861503ae17dc18482fd0f8a0a2426085ff0c961f2c3e98ef31fc63e2481088cf01f23b341b0806125b626d207cc3f512a101be729836901f201bc1aa80710632290c1a8837f030e04640a786b70641053e4c488c7149a04bc227814f149e1ca42428ef31e42408452943559f8a0da2190c50906420eac1b0841886a301c418c837f25521bcc77383fb25de0d842e4904e80df0da407c80710632290c1a883d706fe3f1403780710756117420c82cd0b9217848ad8d3880df0da407c80710632290c1a883d7125a01bc1aa43d780e20c64521837f00b64aa43798ee707f64bbc6df89230b921784975435190fe144c02d92f71f8a121446384691182147c46140f99ca603e21a7c94714e6245a07cc36901f20d3c1bf8fc507ae1bcc1a8837f030e04641a986991f8a) (ReplayFast.packedGroup 6 0xc4c18b414f835606a46a6414d8356069c008814700a5041e00880530b0e06ac0d381ad029e041c0a683c5232236120a6c011029a014a0a7c01100a60f1c0a6c37d0022014c0d581a7035a366c72c8e010d060be412383c307d9047e0d581ad035239546f48b471b710476015917681170d7c1dc40238046047404583df032e3fa40a688031a15008e2c28023023e0bd497d923b011609fc13e91328117022c5d6814d032e0f843808a4b0df5040e0978ce2819b00440298103079a007a045c08b019903a61c69084819b03a441e814d032e0f7c7f48ef100a6033415882af100d03360cb80e9090e033422140e98b0215cc91d8613032e0f7c7f480e90b0a15cc342857b0bb605343808ebf1842208c0ee885d07be3abc2c782450b8e219440483e703f20b1404e8dab1c9609c470c40cd829a16142b98685029e0334725414f8df6199c429414d8022047e08e85810ae6184c91d411d832e0f7c1f184870889023e0478c20821f0e0c37386a30bb9040e00881ed00a503a60cb83df07c64542066c66b0cae117a05cc02b0305022e0cb83df07c6285a03fc3a50dfa020c69f407399d6345467e405b80b625cc50e838f1421016e02d838b2431016e4cb838d1315014e029807f00b6022c4f8807302760d9495289f70d123eb46ae8d2902320f0418390e102ca0cfc0dc8cd680e701cc02d408b875a0e0403f405380fe0e04482805b00e601fc02d85030f7a1e8c77981b313ee12b43d2879f1f6a1e8478d837500a6401c4fe896b0a9a0e6c1ad8845025e1a5c34981990d8a132429386b50d7616340c592bb248a0aa41e591b10e9e3b8c0f78ce880ff016c045807f02e63f246e589f6816f14043c38a348117016c039807f00b60fcc4f88187254a04647d689f680ff241403f87a50c7e01da03fd0cb00b501ce54b89ea80cb323c66c405380a6425c02d405380a61b3c032831d12d101961cb89e880a7014c03980651209014e039805313ee2b9c482407380e6401c02d850313d21e9c4f5407393e220c402d406580a627dc1c080b680a7014c4f887dd00b5014e029805b00ca41ac4f440658d6e13dc29d87f90ff63bcc7da879f218e0c14363405380a6401c032896d0d2a016c03987a31de601fc80988ea80ff016c1b2813b0a2a43140b440739da6016a029c07300fe27ec16f8065105a27cc029917b06ea35dc482407f80ca016c4f5869b115601fc2ef84650c2a150a03fc69b00b613dc29d847313d20e4c2c8407393d6016c03988ab00fe3f444b5407f80ca27cc15d807f0116460a039c69b00b613dc23e85df01d1019602d853b00ca154c3d2879f0d2a0e72032c05b0a7627ec03282df23461a543d087a30f4a3f347da879f00e60d0c35540658d2a016c809806500b613dc29d887b0a821e8c3d28fb50f3e3eb4182903680cb27ec03280b900b613dc4f48fad072e04640a68bb91bfd02e6032805b0a7622ac2a087a1099a27a2039c6b7210a4c24226406580ca040c45590cf017241cc1c1880b080612d4367805b08c2033435b8073106611ac60c4103880612d44478815102e01ce24f8db5173a01cc7de811e80df01bc3d2406592d6016c29d84f708f215543d08fcd02e63f6c4058d7513d5016e4fc802b020627c43b980650a7e053c08c805b0d2a05ec3c7914310960e0c1a185cb07a20edc4f4839707262c244b7405b93f2040c4f8805b021e4ab4504410f93f201940a7811920423bcc3ec87931e0a0474087810313e21dcc02d847b0b46057c1ce89ef1216133c28988510f69053e09989f8823b27e42828772821f27e408189f10ee6016c95680f7116222bc34a86b700ca0e743eb879f1f9a146c852933f1159040e02d89fd02060d7c4fc80650f564a9a081c9f900ca14fc27d81bb075a016c4fc890b0187144c98c87c080b727e408189f1021e1bbc08e8e3d00b61de43b9835f0572171c26487df0fc203dc7828f890186223a08ec05b005605cc7dd818117220464032916713d5043e08189f913e200ac8d2868906f23a92081c9f9255245b2074c53d2509025681286fa80cb03e44fb86b300ca142c3b991a51e42127498c8837115e223c43d88ad05720d6c4f892c90de6146c45840658d661dcc04a92a9120a27c41af864f0a1627c403180950806019406f80e90aba25ba074c02b021d0256201806501be00ac04a80e900c6040c504897106de27c4087c01906f22cd2081c09501d227ec1b789f106be0ee44f440e9a172242204ac5c708f6025448586950a4227a204ac50b106e0254503869501d21fec2a289e8812b171c15b89e880cb142c08789f125521dcc03286b3106e02542e3810300c6113c7c589ec8207242c0818906812b043c4f886b300ca0dbc954890914123f1c5214065821e27c43b9840308b23c841b7850b1f72037c2a484ad254a20dc08e89bf012a178c500835900ca2d941e78328823b043c4f88363254a1dcc20184591e420dbc2858fb924ae037c0158549095a20dc09981210252060c2078177029e04740ad8017214621ba0adc363004a2d240e685b325e20f1c861414fa5824362099c02b030d043e82c89e881f300ac8ac40f780562132077c415083e13ca050c2d90142015c06940b7824a45da04bd22315c10226044826904ce2eba044cb9b04da3352043ccaf19ed02065d08ba504b62e6a03ccefd0e05))) (q (q (ReplayFast.packedGroup 6 0x62e57d818b1c8909a615b844a81df163c2058338819705cc781800f093e05fc06582691f3a091a065c17302fe003c0ec849f08c2153c8ab82df021200dc065812b04d612cc18b844b21ca108421986750cee1b84319856d0b7203bc1fb431782e605fc00781d9093e0b7c084803722ae054c6f9815710810b7e16f80c7036d013e367831714f6013c3e089530a1631b218bca7712724a9481c837914c10916122886c83cf09140f34061848a4062029c06100a501e61228078862b13fc029431387a6014a187c60100a500460088052861309142bb4307848a369a182cd2d00a50a261448052837b09140de42ff986a014a17bc24522110bb61228d7a82b309140ac4157848a055a171c2451ee50b861228f3a85b309147a942d7848a49ca16acef100a50b4e122915e85a3091484742cf9b3a014a166c60d00a50b0e12291a88583091487f42bba372014a15bc245234d0abe12291608557091476442a98efe014a14fc2451e5109061228240850b18240294283848a3b2a140c28100a509f613e8052836b06d4029427f848a3d0213dc27f00a509e613d805284ef09e4029427584ee014a139c27500a508ee139805283c3091417041c3848a0b8a0dbc2d700a50626168805282a7183c0294137850a014a098c61100a503560db8052818b0a0c02940bd848a08ea027ca7b0022014c07b804f11d202f444486b3018a233a05eca7b017a3c844678695023502f653d8fc511c21adc234848511c60fe407c8d6d1135013e53d804f017a24e409b91e2817b3f1453580bd090a03544de89b106b6141c35b901d0c3a25fa06ac50700c6401c584811d14ae04c41a98119206a054a05ec0f71f8a018c2b1855f09be3c8405e80d5136d02f60a4801100a62c24768801906a6070c1e383c505622d62027c04f14f602f42af85111e42062421e8a9c8313113c0c48aa70d6e1a5496f8a2e831300440f0404f94f602f42af851125ee00444ac894903c2013a05eca7b053e0aa407b802b090a013c4ac86b303121d8400880530d120df4155404f8266046434a86b701ee0044029802b06fa1f1c15786b3129a02f402742af83122a9434480bd0557036463542a994f60044029849512922a8c35980c515390a7e53d829f025e12542428aa315321adc2558a28853f29ec227812f090a2a9c35b8695213228ba027c04f04010a7621a8024826f265409b87c10e0104de09b8fef0ac21bda062c6b709f60314374811906fa45aa062c01100a6290c1be834b0189098e5d08263175d0086008802084d3003c134402380460ffa0cec023033902ce01180b28533008c20b428b80460cf2144c023192d033e01180ce850f008c4f1427180461a82135c023210d09a60118e6c84b7008c8a04259804649a2123c02324d5032e01180ca846b008c2eb423380463fb2116c0231df108360118588804b008c01241f98046003c34484bf2135078e663903b04a6078a0f3c18723523bf4200404f809e25620f0c83b0c563d9c64a41d9804614ca0ebc02321d1074e0088d6081e703cc5e341bb80561bf20dcc873150a2a2c2368a9483673234694830719ad06c60d887850b5906c66418c8505f231f20d6cd811c5a0be471041ab95fe2b7417c8af483532c0c57082f915f1025e2d8801100a6025c14e81a8812f00446d385b1012e014c93f8d8c835300440d480970532014a0d4c09710c200440298087810e342a0c6cacb15e2092c55f4097802215dc6d383cd077e025c94c81a910c2469c2d2874d040a44342f685ef020e064419b818d1a7e33cc68c41a98022369c04b9299079a065e5ca92e524a9064e01184da812f00446d38097255e064c3098efd0be203ea04bc3cd0022369c029874d032e025c25e92e51729025e21382c10c2617c404b41978e9a192407dc3cd055a00440298bb519b2094407d4193a322131a0c8c8471b990636565853914263c5c5ae40ff945603fa044c08919a1062e12c8bec82d305a40c582fb061e326a0c5cb9317a105a6579824d04b20bec5f1414f940a05a417d814e82df3a1466082fb1cc505b67228c1d049638520b4ce1d17e2092c6f5415b99860bec732414f95e6327208fcbbb1c3a09745f840f381e609ac722825d01e5041e295817e81e7307412f8bec8157358c05588a117f500860798052801f003c010811f1026041c0d381ad260a14f425c9286823f003c0108107260a069c0d68fe110ce12e47d64021820e056c010811f0572206208fc15f0232049408f8aab10a90086083802106ea057c15c814f016e047a0a7c53d103a20340a791cc82bf14f428081ba82b700841ba810702b640e442f415b820e0ae40a7802106ea161c1ab8fd5076a21543b68cbb1fc6432c407414f8d9e206408f83851071053667b8cd904a22ed208fc85f023e210a083c10710b1047e35181a9035a0e7c0a18340820f00ac010c587034e15d40d686872269007648e8cc4801f160c083800f079615d41e68011034e06a400e86130cc208a4167881e803b041c00783cd0022014c0d581a715b5003e007801100a6161c2ba86870356069c7258e19048e36aa007c107023e008c2c18021077e003c00e85750b0e0f240e98842823f041c1e481a9035a0c52083c01100a6041c1be814d004606b42c38583034e0084007801d035215d408f8839029e0f3c65c81d31086) (ReplayFast.packedGroup 6 0x9fc0084073823a01ca038c06d10820042036c01100da0f3405e80708047118c011868e814305ec5fb406d802202f40e982150142101c1e683c7017a074c0508201040a0044109824504ae3384008825504ae093c036829b0e8a3032127cc7f002109160508011079a02f46c44213817a028441280108403085c00888250022362400882571a9502861e682008047008c0504201840237cc00841d3879a074a05ec3cd0022060c0bb80bc840300f40c341fb9ace2f4c1338df083c309245f4417b97a6093c5de416184820b5c7c180bc82b30c247fa41478a6e04be03881590111047608e82611c0504766738255174103463e487d30f063f8c06885190aa5046e1288de481df00b407740ff85ba0c6207bc6810d8103d6122827281cb2b6c09b40c5828e0312002c24d000903061c7861a817f00ac89a40b182f602c41d791428117003c0b9886322ae0a2a030c49b266e018406092ad01ee237c0728061266e4ab406080f711be1adc05f849b112e04bc07a88cf0aca022c46c84ab116d03d695680c100c203dc99b88df0d2a046c05f40c181ee030405f806105b20d7c34a80f506f62fac5d840f58182018424d80e5823a10347908383023215ba060d33700c20b6424d837b018204747908119119e40843c887ef05a5030603093370572227205fc0f71af24ab405f8061266e222c07c882910f102fe24d92f700c203dc441406181f20184892808b8936418c329883a80c30b6424d92f700c2449437a80df01b24cdc01582d101ca03d404588fb134226cc4c0806306be0af405f8212811703d406f80d90d6e1a5406082bd06f6022c2378c631c6209a43348063161e085459c408b91ea022c4bc40c181be03040fd8201133503d620180df01b203d435b8695064e030417f92df03c103d6201884901ea113c23782ff06f6318a07aca8f129e2e7c51840e581be0b44030912501b24cdc015837d01ca0af407f81611092316433780f481ff039415e837d01be0b44030912501b24cdc01580ff136626ac4c085d9017e03d207fc0e5057a0df489286f5266e128407f8d8a81cb0df406f82d100c2449437a80d9266e00ac06082b101ca266412989748563289454482538562176407a40e580560b4424d92f700c21bd499b82530bb203d415680e484a71a5435b82ff25be287a07ac635189a319462c865d0cd231a4633860504a630f410a8205060e03d46224307964e095c59042ff928a244449f893d0d6e1a5419a41e183c225d2109c2ff04262c8c62b8c490432093c61c42138426312c592824f042a30ea109c213043e2c7c1278b2085ff3164593821f18b909a62fa932511d9078651088b7089e287a0a9c1530895018698c851101ee142c956849b00560b640f08b9d04d2018216cc02b081e0bfa134c29f04d10b4e467831d11a90b46120849b088e055c98c85110a162e7211fcbb302d3351c0788d08810305a40408261199d05a60408cfd04ce33220a7c5d12161036e0ab8274810f05a4026834318fe0abc958868905a601e40a782d1047e0d0c04383d902fe199c06d42d398fe0abc34484c309b216a487992c12562492c026834325860bb406380878782021a0b4c07902d108fe603843082d317fc02682af0b524ac40b4419b97ea0bec5cc40d7976a355c1328d0a80f30b4c005823e809b0134157817e809b0b4c01c800b001231fc16c85350a6e04541aa864924fe19e418384450caa199c24f8487018e0d6c1ec83630b6a01e406b84df068e066c0268e0486b70ef41ae435585a6002c05e887086a30bec67c42d1a5820b420cac17d028606540548ddd1425019e1ab8066852f2b7c17c8af68503335c17c8d1684f7148c6954277a30a2b520aec15d0211096e68982f91a3d08de25e8688840703b4056407f82a601fa067c02b0df6007203fc011050201fc101807f019e05fc08a8d5c84070eec03241f3a4123b1a0ddc4b91919033e00883ba80ff00441dd914700fe0044092837303ba0db4188802b0e020484094817d04ee09ec00781bb1f76050c7688ee9019e0c943178cf7176a342c6728d5b013a0a5c7a2823683770044015870115ae01fc1b981dd096a0a0466c81bb03e6291c21f82031a8907ce35e91911ab906ee1d3805b1a7d067e8c283a71615065e3e28d5c80ff0a0401580110e02067c03f819703722e5433c9190837319fc972419f802200ac3808277050209ec3449255172a392c58a817d108e4b943408f611d1638646d58eaf184207cc0cf407f80561c0403f8d5d00561c040cb817d095a003c2d090f323223d1c25e848b035215fc5238f7d0dca10d40dd80570371065e92a8aeb255e3d1a03fd0670a1a109c015870100fe1a1c0cb407f82fa143421384ad00561c0400785790982354c87981a9142634347be84350dca096c02b807e837706ec75a8da11cf61f1417c8e5c869f257415c89ca86831a8c1a0401d803a39a219fc083074a3aa20dcc02b03720ae419f8a7b135211ac4d8433f80560d3c19f846d134d0d3e23b847113450cfe01589af05722a2a180cac715860c04568433d8056226415c88da86532b24562830115a50c865648acf04ba2ad218fd2ff0a390c7629f8f908633129451b4299818e0b5211fd2c1047d015e09484ad048e0a2c02b8298862f1b7424942df8b1a16bc0f885cc84d72c1455f826115e1)) (q (ReplayFast.packedGroup 6 0x17c37d854d25820394879868b015601fc0068539022e048c603800f043a01040b581390539008e02f802b010a03c437d854d25820394879868b015601fc091805f0056021407880e521e61a2408987010cb219b4055800f043a09cc05a80670da20d5c5d585d9036a008c0fd40b599f62e8c5998d2719d200a405a411381e20214015805f0df6153496080e521e61a2c055807f022649dc10d812384ba097a089c0f10d1200ac02f87010cda03ce22b92b881e32ecc02f802b0e0219b4055816901e2017c079834306ea06144678fb31192220415c8fd5070641cc44a40f181e2003402f80f31fc20dcc10d81ba81e3017c07280f3010a00ac37d8701001a3fac0be807f015633bc09b81230cda342408980f11a8d044e07980e519de05f408c805f00560214380866d0df6044c0d290b50679048e2a6800f1fc20dcc2e88259041a17ec523411386d60db40ee82250bb23f8409191bd04e903ce072805f001a003c01581131fd61c040798153041a174465a811c82a7017c01580850e0219642a680ab00fe003435f811f04e645920a8c5930c0e3cbc00140f380be00ac380800d02263fac07980e5001e054c0a8820c82a7003404287f7046a09cc5ae80ab049201fc0b786590c6a16dc2e881bf0e8e009c73a87db016a341a0a8c085001a1fdc139805f00561c0403f811313ce0a8208fc07f035604dc2fd8a128227017c13440f380be02ac015870101e619b411f40f386ae2322072c00d0b3e166c072802b0fa20472072c59b0b3e003408e80e502fa04642cd805f00561bec380866d0baa0dac1b990b51fc2057411f81e081cb166c2cf800d037502ae02f802b24f10216063805f801a00441e5806d049e017c07280ab156e047c120859b0d1643cc509405f849e01b41e58011001a021c17b8250801b3db4006801100da093c02f80f501e5017e006824f00da21c4008401593ce1122006c0c7001a00ac380866d24f23db411f400d801a017c134802b0e021964089866d24f201fc042801520520aa40848135826a08742688136802b0214006805f04d200ac38086590226211c2a68151002a19fc1988178802b211c2a682f105ea1a8c198801482a33bdc0b2817925c9021602f802b0e0219b493c815100561c0432c8269001e0964129805f03b617640068f6d1fc219b493c8153044e03d4054808521ad089e7b6805f1fc2233c015927900fe0ba4867833d044e046413f81af01c9089e02f800d1eda06cc10e816482a700ac380865904d2003c12c825303b63db402f8fe1119e003493c807f05d2054c19e826b044e06bc22a827f86ea0c3489390c684d7087410a92f282a742bc7709088801b3db402f8fe100561c04336826b06d60bbc2ec800d237a054a13acd431a8e2d042048cd684d700ac380865904d20c8c12986bd25ca498a02fc02b0e021964134800f00be0dcc1b6832304b2094a02fcf6d04d201fc01592790e0219b432c826b00be042410e81b280bf18d40d9821d01ea09fc13a83e919f62ccc6938ce917460a04440805f016909d601586d100ce0d5c2ec82d503f509ae31a802b25ca09d42b880e504d6087467781dd0bb2042413f828100ce0d5c14c81fa85030fa467d8d2719d2475c5d1427f82122eac0338d2084eb211c2a6811102fa3b9424942558056297a089c11316da0954772924484d70bf4072426980561bea133cf150485097e121813684bb3c3c09b4257874e016c5834255865e2db2129c6ed248a0baa101c029040509460b7823504ca09261248e2a823f047c5e44235846a2e5a127c3cb0cc2025a126c297160107ae2c68643005a102c55082de823f047c64981eb1776099417d8b8e823f097412f8bf905f2047a124cca905f6387a122c16d17da093457d423597e60bec5fd422380561bf400e4215814603920f0c1a5067906360c682b903c1084e1c192450bb903de07b8538841714f453840a186e21b440508d8284030d5c1ac834b138d07ee7d18479150106460c882ec831b063446f41e1831a22720e9c7b70eea088a0dec571231906967d688ce8183069406041a79c5208b2060c0c11579069684b838320e622020c6c18506ea40e20c2c02b11a102f625684b3258d023610b81c28087010c27084d7011a1d1c10c804117b610b424a852d18fe0c542d580bd03090236021808d0e8d061625884ad0349023602184ad0b5612c427084d703f6023410b8215085a125c24a81a4811b06f4021808d18fe01fc0c2408d811a06f40218185830a1d9411741858a5a1074223408d837a010c02084ad034e14c425884b3031a0a1411a822f011a04ac0c2418d89c2138c0f0818d10c2074c25741fb849e010a0e9c5c10ca609aa0dec043049e12b402184e109ae082c104842d092a125c2d584b1034b1a3499441a38b1a00162d78004831b138425684d7008621d414f81e10ba612ba073c29103de039c0228ca30ea1010e0d281a3092a125c29684e109ae11246f982c3056e00e421582e1008606f404b818c837b16940e98acb095e17c42e981bc83c32b2c0e9c1d31576092455c41d384aa092c577418d90c21c040c641a5834e14c4296844900fe09d4142827d030a00f42988185096212b425984e109ae0c3c09582351dad068e29684448143028412a81fa834306840d181a51b5905ee5ec81e1180904761408d28817b) (ReplayFast.packedGroup 6 0x7dc02e803d022202543a68ee1001e073487a802480cf010402e8051022202f4772802b012a00f48a480350e9a03d477087c50df6153450987010c6a077400780b30412073401280f1014a04241a3806701aa3552059c051006a01740208111007a02f4772802b001a02540dc86fb0a9a284c007822f1c520a72028c02b0df6017405980510d4e16a43a6802b0e0243cc7b4844b00ab11a401a80190082196c27e821301e5014602e80b30b5200f402080bd012a00d400c800f0412014406f834700aa03644ff80d30a9604ac05284bd1426032c11981cf0191032e1d3805b094d014601586fb00a20174065830324fd032e065809500ba082410386a70e9a077401a801900820eec32d8627021203640338d2501ab2ccc6748cfb059630aa065c02b0c6a1c02028c05d0e9a00d4006802b00a218d437f879880a3025402e8209040e1a9c0ee803500320e9c02886e10501014602e82af0196010405e8019074e153404a804100561c04033868900a203fc25e8332819700641d040b380ba02cc06382728167025402e80b30412081c02080bd0e9a077401a8019001e003443880d502fa032c0e781cd01ee0e9c2a68feb0dc21b741068799050214e421b843901ba04041a3806681ef0064065800f005634f402d8feb046649143118700816701743a680b3008200ac1b686fb00ba031c139809501aa00d400c8041001e00340158701050e19d423484fd01e60e0c1098341046613bc0a740f381ca00ac1ba88ed12fa3c744ba40f188763f92059c05d007a010405e8019001e09a42a680cb0d460cdc05986dd086a284a065c5dd074234f2064c1d1074209dc086918880bb025401a8041001a017406484311a5243dc65940c98196003401a809500ba08c401b822900561bec2a68701018e01fc02081cf012602a40be80c90256291c772811d1ed21122064c01b0242044416686890191024e03f813680bb01041b6802b0df6153406580c700fe025401a800d026e017419286dd015208ac5e18a1280bb031c03f8035019604dc0be802b0df601041b686a3068615343808119012a006400680f3024202a40788a4701461b6c772867508d201741088101068e0cf444085030ab61e947e58821112901761b68343005608ac1a0829500ba04b407288ed012625f2079c6a322ae03c612186312259032e020802b0196211c07880bb020e498c37d836d064617dc92240f1818e01fc01a81368197031c03f803503760ca418092c1019604da072c2b91421032e03f926304ba090a05dc1b1036602de08a817e816b211c07b409580320d3c05a8095006a00340ef80b5012a00d40068cd300134a7493f80091cf902d60638095006a0064020800d016a1b448ef834e816b01fc13987471a121b446918d25174633a468f927d1b0d00d601a80c700820eec0c48372806b00ac063803503121c0201ac0b5018e09e411d807f001a02dc01a8d271a4a2e8c6918ce9199a02740188b4e816f0eec063823b00fe003431a865d1746349c68e8d231a4a33a42f2858d013a0a8c79140b580821b4204ac04106e500d601586e114910066020801906da00ac7dd86fa803309a402080191f7610c200cc0b5077618d4007800d211204a4063807f0032064c04c81411a4a348c674858d0471006605a9089018e01fc7dd8ee102e612b42a7800d0dc20c5c00c8279174604746928d231a4e33a4666809d1ed22d3c01a825a80331b841c180c700fe0eec0658041001a19d4234830500320fa404a40b58d1201040b990b5086234a204ac02b06ea23244408f1d11a1014603f800d0056025415d404180a2003401583750e021bec020907302aa1b84063808500fe02d41ab9073070602dc7ea8a3e816f14041ab86990ad625941568d64816b41cc1c1800f005602d405b82b303b2234205bc02b143102d6015837506ae0ecc3b5879f148200ac27c8a748083014402080ab80560ae44c9404180a202ac00781d70d12037c01587010c6a00346a780c700fe0b3c0db8d55176602d479e82731a86010467a40b59a122ecc66b86250e7e1c7400140ab85720dd41ab8a35112a1eb43b7862d12e5024615c80b7130501be063807e80a3003c01586fb00de014405a898b14ba09544eb853f00561bec1ba84f71192155c7cf87a10a4e1ad476c8f1b14b6284404a80bb0426063a028c13b095a049460390310a1e075c915812706ce059c028809080df02d401586fb0e02003407284b50d12031c03780ab0dc2177469e40e58056297c52e80e508d203ca072c53d0a0215543d2879f21e228e205ac02b0df61c0400690731f761b8406380850d1202ac52e806f805601bc52f40ab80fe11a433a818904020dac694406fa21601bc51c408582e646b202fc16d048a09940c5404b84820642020c5e702a1008e011800d04f5008e011800d032d008e00692551eda2bac006c02b001a017c042807f0156008c05a87010cda0424082821d026e01043fb92c109a10106055808500fe008c02f802b0e0219b4084821d020a085402586fb016a0104072800d001e091c34480c90b9e17445ea40c99fd609343fb800f0466047c10640b58082008c055805f00560dcc380822524a101060428023015601fc02f802b0e0219b416780c9021204d40824023810a017c01587010cda01fc86f80f1010a1a2401181130056)))) (q (q (ReplayFast.packedGroup 6 0x1c243ac82c9068a159c0e3401d84120034672401b801600347168df7049601fc09b8e8700720874740864300363d6c3a3856d1cee1f6c14692111b89006e743858d0c86077410480051b89002e00d800b20e6003c76884df09ca13c409e814101ae015c069400b803a0ae400589950046002c00f827300fe08ec00680311d85008e011801b003e01fc00680330d461b9c87985a7216500ce005801d004600cc34484b505720dd40258067009e26f2033c375003a0ae4019804b0036008c344853d003e00440078475024a075c19d818d06861562025c50303321adc4cb403381560072011c01d057200ac4c98091003b012c0198023003a006c00f807f002200341ba853d1472140403386c70fe63f8c2a9855514b211a476d40678d6a41ec983404b8016007c0088a608067002c00f827300fe08ec008800d0d123b0c53080319b5616546108e4b0c8618ec3228ebf1d8a3ad48f48c7b011e026c01881dd084a07d2011c01f0022095200ec01f002200ac52f801d06920524188800b003e09cc03f823b002200341b680231d0e38b4740864314c10076188801f00220074497801b003e09cc008907314ba0494262806c803b0c4400d801f04e6004400684b5006641cc34480cd231e2aac08c801c8067007c008892e8037006c3448054803712b4005801f04e6004405491ff00660e8c1d38173032a291c045801a8067007c00891ff015212b425a800d17ce012c0b987230a4a291c045809901461af4867801f04e601fc11d8011001a0db421880bf035a317c7438bfd0d0e169c07180331ced012e05484ad17ce007c008807f001a285435e804b00a901460528ebd1d7618ec721404b8d0e169c224401b8cf6088a005c01f04e601fc11d8011001e003402884ad0096002c2a680b504ba006c371867304b20dcc0658fe08037002c028804b016a029c0518099001e003400d8270806700cc3df87770159006e2c5801f04e60044006817f024a0dcc0ee801b176a3364018c03103e5006e00f823b001a2efa005c04b00a212b400f8011001a02cc033800b003605d40be80d48037003400f806700220144256804b0166002c02d80a9148e19ec754400b82e641cc292836d0026002c00d81430339019e006801f002202cc0258051095a02a413983a3074e0c8c0b98195148e19ec067404b80a212b400f827300fe08ec008800d004619cc03385f70a9e15342748257009647b404a83a880cf007c11d807f001a09cc01186730c62029c02884ad0a52022c00f827300cd02d62a680a9003e01fc11d8011001a18c41218673244a14bc2fc836b06da284c372822521c501463448051016a029c13340b5801a2c4c064808b815202d429285390d7a41d2028c00d003e09cc3448b130476004400e8b95162a05f4292800b0036028c8ab808b038201440fa8367069d035e00f8273001a3574796806481ab007c1398011001a0e9c02d8ea91e5a32f2069c1730a9e455c29240cd801a0cfa065c68910b60dcc905836b180e04ec2098f6a8097152c274854d003e09cc03f823b001a008c58a81a90ce6479c025401f8b62007a064c00d1629007e00f805480f30494344401f80f2003400f40c3801a035a05fc00d172a3b8492a408380220034041836d024a143c6be8fe1092206f48798e5a81070044007800d06da04942878d7d03ae020c1d28629031902f60068d2a8167153c0cf40a59d82391c31b86431c910236046827c803300640614095874e0cdc025c67d027e408a00cc02b03aa00640088549030e060c1558146803300ac00c81e700210066025857100560062025c04b0b4202fa025c02b03aa0044015854900961d22040c00d1aad01c60f28ce480db00341d085dd1979019e006827a80bf307c3218c1a80bb3ab43218eaa80ab00346ae4051801a0e842ee8ea880970584008404182f61c9456c403d80da00440068073001a004403680350102060c0bb80da806b00d46998d0504c22eba01ac03504da098a01accfd04ca2e9200ccf170305003600c800d00da004401a80870e9a0a0c11e805e806b00d400c800d079601b400880cd054a047404b8667002607e201ac019001a01b400892e5108e1a0403883210095006600683cb00da004400c8035010e014407a8d8c806b06cc8c981b0803300341e5806d002207b4043805101ea083a006c0c70082017404a81dd006a003403f8273007a00646848d4f1aaa190c6848d5519ea34a45d98d3d051e02741d8875b243d006601e805d04e600d400c800d1a12353c67a8bb3013a0e9c36786e105263562028cd29191a0bec68b403d80ba09cc020803d006a006405b805100ce01546748d1d051e03944b94067807a025402e80b7036a010400c800f065a0e84681806680ab00f4020809500ba02dc02a81b50032003c25b85dd0d460bcc033c22d02fd0156020803d00320e9c02d8c891a3a0bec05b8d1080a332041a88cfa808301bc02e803d008231fc00a404180561c0402e827300820254103803d04d2498c02a4041807a437c0bf403d80ba06bc04a803500320104015837502320144174811101ea3b9477087010df600f41a1820704320c8c185805504a61d7c08486271fc603641a3833d2196220201ec05100ba00d43a680f502223b84772802b001a1bec3808067007a3cdc02a86e10ce900f6020805100ce) (q (ReplayFast.packedGroup 6 0x3da402b8115011d02f61bc8050817700444c5835f11dd02de7e280b2816b171c15a80d10be502ce0598007131902ce15c801114b102be00882e4815b1f9c00a40ab8022070a054c3792639029e3dc841a814b046400a4001800203aa01ac0010069010600080408143000405040a3800204ba04fc0011bbd0276000840e80a70004029409b80020c4a04cc0010845025e0008d88812b00046484093800239ca048c0010801023e0009128811700042cb408980022f2a043c0011809020e0008bfe81030004600407f8002318203cc0011d1901ce0008e9880e300046fc406f800238ba036c0011a5d01a60008e9480cf00046e3406580023a5a02fc001181101760008ea280b300040c140578002060202ac0011c6501460008d34809f000458c404d80022e92025c001188900f60008b34807300045ad403380023192018c001170500be0008b5480570004750402780023722011c00116e1004601e800100220df469b40218002031200fc0012269007600080728037197496840158002061a007c0011a6d003601e86f8801714fc3d44009800234ca003c00122b100160008d3080070224000c00b0002000c0008011000e0d0c1e4804d0009001e000801118fe001c157808700120052003c0070012007c00040098002004401082b6800f00740008011001600340158e18800b030c00d8023056d000e07d800e800300345da8003001a00047b48d5c800300346ae800d1a8a0034005806f000e078c002859300020f9c04e8cf680030034001800b00de001c0f180790f8a0004014800f000a102c0048d731bde384417c93171bed002602a8f2a80030034001800b00de001c0f1800500022d5c5598ab116f62d2c04e87c51ed216545b18b7507ce0be408d840316d20774905823716ee01640384007800200345a1800d018e09e480580c7000a002c006803119ed0016037808080070004005800d018e01fc01c82790012013c0018b791c2e391c6eb8033051a07a4023871b0e321c1c3a585690391000e0278009000a031c01c804b04f2002c00680030e8e4a7493f802f004e19f400380ed00a22b946d88dd1019602740578dd480a3031c01c82790012013c00280030e8e00bc025929d004e49fc33e800700160034028805d15d2032a003c00b034200346f38cab1c7e36dc710809d1e560f74023810b000d000e13c800b001a086c001802f0052017c6f380571e55017e005800d01da01746d88dd51ba20274057405d801600340288e0703d63842017c00100160034017400384f20004005800d000600be5ab8b2b16c22d4c146802f1419000e13c800d0006342a02bc00d0016379c02ac7190e963372001c21b001600340018dd500a23842001c0ed0096002c006858d0c86000c6d885e7267600ca001c029036a09e400083390806000c86e404f8012031c01c827900fe0014000800b001a2c6c5f08c1f17de2f340f4804f0436017c0d18c1a809f031c01c8279001a2fbc0008b1b00122f3403f8c1f1582001402587470196303c0f58c1a8013001406380390096081c004404b84f201fc000800b001a38645bd8c211c963b0c04e80330e321d2c0f7831b17ca31ec6ec8e1b1d8900e60068d5d016e0192002c0c7000900ae1258e4a800b00348e2807f017a002c0068279000a00e40cd805700ba012c015804f05f637bc04e80330e321d2c18d8be51b76357c733404f809609e403f800b001a32847078054805707f403f80570016003402782fb194200ac611404f801600346f78c5b0057179c01582b91c6900e605e8005016e09e403f8001001600346628e1916f6392c6108ec30296027401981fd0e361c64389874b00d20c6c5f28c7b1bb2357c762400584f201fc000800b001a00e46628e1916f6392c6108ebf1d860bec04e80330c8639a438c80050e96376490f81db051e3aa201cd2b1001a066c01c804b800200340258b2a807300e403f80570b1a013a02ec00d19560bec7104057801a056a027c03904f2002c006805705f632840278caa80af00e413c800b001a37bc710804f8bce013a01cc00d007232fa02accab19863264028c5e700663cfc8ae404f8066190c99d4033813a080a001c083062200cc001404b800200345b482fb16c500e60068e8105f63982019d31f039500c604e802919163372015c09f01cd008e58885b480430b6c04b40058b1a07fc002401f801600340104001800200760068bb4801f002c0068221012500060058001003a004403f8137003e3a7c005801d00fe000409b801f043e0154008800f06e61a240b184ad231a3cd40bf81070cf2069a00fc001001a09ec02a867d00024b9405d401d801a0004005814c800300740068f75043a00e400d807f00021d1c7ad858b1a16355c6a88d450bce190c7a7401d8016003467b40018016003467b8f75001a0004685401b9be6030a000cf750432006c0ee821d001a092c03f801d003e014400080230c8601fc04040238c6a0a34125807f013a00340158ebb0bce0c6c32282c70e963acc06f80e318f2116c2548f27083a0172000c28d049601fc04e800d068a0b140118ebb06361d3c3a887070e3a071400080ac8047190c6ab401f803a0a34125807f1eea086400d81dd043a003400f8ebb0b5e0d5c1a5872a803f0074146824b1eea086400d81dd06361d3c3a9874b0e0e) (ReplayFast.packedGroup 5 0xdc004822d02ae00bc15b80a08083001c1c380a8807b001c7a8808e8073037c06840238046014201ac49f00a100ce24e805080631224028402f80ea0142005c4fb001500b6069805a8057100c1fb4029885a02ca013c3eb016500861f780b2803f174c059401d87fa02ca00dc2b9014500461528052801f1254059400186ee0002001c01f01350006000806d0005000602680010125001606f80ae8007000c000c01f003a003c002866b0cca0002002c01f003a008400282e100010016234801d055a06bc00785ff000a09bc3aa87cb007a00d40448047003e020401680df01fa00c400d8087004e102c0f8806b0e223d34024864c800b007401e800f000a004400f801d000200a401080fd012900a60598499015d001601e801f01c201440178001000a008e24c80b2800b007c002401b80220072007c03d006a007c01c801d00120004011800f000a00ac040806700d202bc0f88047005202cc06f80fd091e0afc053807f054e019400d8078805702cc05780df01fa123c0158d010ef61c5c0208033009607c46ca40419a021dec38b8e5703ba02aa015c02d0062021c044804503e21d1405382a700be006c0414023803e00e4000801d0cbe19c40048035007a008c04f8073005601740e9841a80730074042802f805e007201ac01d1e72025c00e8205003e02ac160866b000100be10b80aa804302bc00ec0350042110400e80b300da013c020803900de102c017401d803a0082027c021009e007624c801c809f00843318158804301b40108c7f00da0084161906c805f013c125802e80df0204125807080db17c411e401d80a200d404c82e30039015624b80b2800b00f4002840b00d900e601c806f00a9009e04080ef010d008e015802303e2009a04fc01f013d0256019840b00fd0216337800e80df102c037400188520004059407d80fa02ca028c0cd012a033402880cd057202140af889c810b033402880c1019e220400c808520e6233c1c183791f820d147ea88e6819f03047e080f911ce3f041bc853d194a4732060c0d5019e0de407c88c50a7a036446380c10712473206cc0d500a2033a06acfbb019a3f4c1c18095212e235204ac0d511a101461bc809501ae1a24028409586f202547dd845081af049400a40d58daa03e444a408d8a2202ca008c0110119028600880a081a70044087405b8022016a068c01105cd033e00888be819b004446440cb80222972064c0110e01031e0088a38818b004449740c38022297a05fc0111315028e0088a62811f00445304043895a010c79e401f811e31fc00f80bf09621a040518058817f31fc741801e814714ac051408f98fe))) (q (q (ReplayFast.packedGroup 4 0x4643c780cb234a374c0154009800e02fa002c045000e18d400c81490026206405d801100120b14005801d0116015c29a8175000a171c031847b0ca200fc3e94005811a003c22280050042009200ec01902320de403b9340801700ac00b80148013001c0098011003214240a480bb008a18d4004802b01921ef400b87ad24c61dbc0168fdf12e50026019809d002a3c84222800913220f941bd800a80270ae40224011808a001c0088012802f082c00c40138c0617fc02c82b9013a005486f80090062008c015898f016a25ca008c019008a0d7c2ff800701220ae400a8119203e2644013837900750016351854d0026005c0a2801d09e612c42968043088e00440028039051201f400f8028808b001c05f80450056011c00c80491e4200cc03d800e8093046406590210f2e1c3c08c81030031011e02281330055011600c8509000e02fc31a85510a7a03242ab87a51f96010402b81710a6e00b47fc404188a6006201fcf890f02132a00cc03f008200640154041808200fa00dc01b132d010606b8689017a035c05680ca807f031415c800711dd00de030803c805f2a5c015c00713260c7c0614001a606010400389930622052400a809d000200260198f210abe111c222808d026200fc0154001817205dc00a8007103200f41bd80010c06) (ReplayFast.packedGroup 3 0xe006800f0016001401e8017000641b2007c01900120d7c234803500463e0401e85c70f4a029489d400d8016001401e80090032140c3de87ad0ede003402a835f24de005c04d400d80320024031911306561e92004c00900160034002803d00c200ac51a87a51f96010400a400d801a00ac06380f9017e02dc030803d0a8e00641a986990b8e441c82d8033080a3c84065400d952e031a005c007001a002c00d80190056432c3d08fcd057203a44b9400b801600da006c00b007a018405180190a1217f4015400b8c6a003400580070572265c00a8119016226448d2815f0055002e0038635001a006405f80a3002a)) (q (ReplayFast.packedGroup 1 0x1400180068003000c0008007800e260a000c0190012000401e8009003200bc16280f90a120e1c1a6400580c200ba001c0030056018401e80050015) (ReplayFast.packedGroup 0 0x482b90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23459 : (runProg 6 (evenMask 217) (s23459,get4 s23459 0) p23459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h29 h60 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have good : Claims4 f s23459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,Z5477,Z1008,Z1008⟩,⟨Z1833,(R Z7002 u70 70),Z1833,Z1833⟩,⟨(R u62 Z2745 62),(R Z7604 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z179,(R (R Z4740 u29 29) u93 93),Z179,Z179⟩,⟨Z1139,Z5754,Z1139,Z1139⟩,⟨(R Z2075 u38 38),(R (R Z7176 u16 16) u80 80),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u113 Z2937 113),(R Z7762 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4951,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1315 26),(R Z6564 u58 58),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7337 u16 16) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z5234 u87 87),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6888 u70 70),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2516 113),(R Z7433 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4272 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,(R Z5544 u87 87),Z1033,Z1033⟩,⟨Z1879,(R (R (R Z7036 u58 58) u64 64) u70 70),Z1879,Z1879⟩,⟨Z2810,(R Z7642 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4788 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1162,Z5807,Z1162,Z1162⟩,⟨Z2092,(R Z7226 u64 64),Z2092,Z2092⟩,⟨(R u107 Z3042 107),(R Z7790 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z492 78),Z4992,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,Z6735,Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R (R Z7356 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z6920 u16 16) u70 70) u80 80),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2553 113),(R Z7478 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4408 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u93 93),(R (R Z5658 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1981 102),Z7077,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2852,(R Z7680 u58 58),Z2852,Z2852⟩⟩,⟨⟨Z320,Z4840,Z320,Z320⟩,⟨Z1219,(R (R Z6100 u64 64) u70 70),Z1219,Z1219⟩,⟨(R Z2202 u110 110),(R Z7288 u58 58),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7850 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z5015,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R (R (R Z6777 u16 16) u58 58) u80 80),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7379 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5329 u29 29) u87 87) u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1655,(R Z6940 u70 70),Z1655,Z1655⟩,⟨Z2626,Z7528,Z2626,Z2626⟩,Z3813⟩⟩,⟨⟨⟨Z158,(R (R Z4552 u29 29) u93 93),Z158,Z158⟩,⟨Z1109,(R (R Z5713 u29 29) u93 93),Z1109,Z1109⟩,⟨Z2044,Z7138,Z2044,Z2044⟩,⟨Z2877,(R Z7726 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z354,Z4872,Z354,Z354⟩,⟨(R Z1248 u87 87),(R Z6348 u64 64),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2232 107),(R (R Z7316 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3246⟩,⟨⟨Z607,Z5199,Z607,Z607⟩,⟨(R u60 Z1433 60),(R Z6828 u64 64),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7401,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3572⟩,⟨⟨Z991,Z5385,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6970 u64 64) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2679 u124 124),Z7573,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5505,Z1018,Z1018⟩,⟨Z1850,(R Z7006 u70 70),Z1850,Z1850⟩,⟨(R u102 Z2770 102),Z7618,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z185,Z4747,Z185,Z185⟩,⟨(R Z1146 u70 70),Z5760,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u102 Z2079 102),(R (R Z7180 u16 16) u80 80),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7766 u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4962,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u26 Z1324 26),(R Z6626 u64 64),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3328⟩,⟨⟨Z724,Z5257,Z724,Z724⟩,⟨Z1579,(R Z6897 u70 70),Z1579,Z1579⟩,⟨(R u113 Z2521 113),Z7444,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4314 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,(R Z5555 u87 87),Z1037,Z1037⟩,⟨Z1886,(R (R Z7056 u16 16) u80 80),Z1886,Z1886⟩,⟨Z2834,Z7649,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z239 65),Z4798,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5853,Z1167,Z1167⟩,⟨Z2100,(R Z7236 u58 58),Z2100,Z2100⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7817 u58 58) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4997,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1394,Z6743,Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R (R Z7360 u16 16) u58 58) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5281,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1623 u87 87),(R (R (R Z6925 u16 16) u70 70) u80 80),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2557 113),(R Z7485 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4514 u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,Z5665,Z1097,Z1097⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),Z7095,(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨(R Z2861 u64 64),(R Z7686 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4849 u29 29) u93 93),Z330,Z330⟩,⟨Z1223,(R (R Z6236 u16 16) u80 80),Z1223,Z1223⟩,⟨(R u43 Z2213 43),(R (R Z7295 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z565,Z5025,Z565,Z565⟩,⟨(R u26 Z1416 26),Z6788,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3506⟩,⟨⟨Z959,Z5358,Z959,Z959⟩,⟨Z1662,(R (R Z6945 u64 64) u70 70),Z1662,Z1662⟩,⟨(R u60 Z2646 60),(R Z7538 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3826⟩⟩,⟨⟨⟨Z162,Z4574,Z162,Z162⟩,⟨Z1113,(R (R Z5720 u29 29) u93 93),Z1113,Z1113⟩,⟨Z2049,Z7142,Z2049,Z2049⟩,⟨Z2881,(R (R Z7732 u58 58) u64 64),Z2881,Z2881⟩⟩,⟨⟨Z360,Z4900,Z360,Z360⟩,⟨Z1254,(R Z6448 u64 64),Z1254,Z1254⟩,⟨(R u107 Z2236 107),(R (R Z7322 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3261⟩,⟨⟨(R Z614 u80 80),(R Z5208 u87 87),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,(R Z6847 u64 64),Z1456,Z1456⟩,⟨(R u49 Z2495 49),Z7414,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3615⟩,⟨⟨Z995,(R (R (R Z5420 u29 29) u87 87) u93 93),Z995,Z995⟩,⟨(R Z1756 u38 38),(R Z6977 u70 70),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2694 49),Z7579,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4080 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R (R Z5532 u29 29) u87 87) u93 93),Z1023,Z1023⟩,⟨Z1862,(R Z7022 u70 70),Z1862,Z1862⟩,⟨(R u102 Z2779 102),(R Z7626 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z190,(R Z4770 u87 87),Z190,Z190⟩,⟨Z1151,Z5775,Z1151,Z1151⟩,⟨Z2084,Z7190,Z2084,Z2084⟩,⟨Z2999,(R Z7775 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4969 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z6702 u58 58),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R (R Z7345 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩,⟨⟨(R Z749 u16 16),(R (R Z5262 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1589,(R Z6904 u70 70),Z1589,Z1589⟩,⟨(R u49 Z2526 49),(R Z7452 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4328 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z5571 u87 87),Z1041,Z1041⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7064 u16 16) u80 80),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2838 u87 87),Z7654,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z270 u38 38),Z4812,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1204,(R Z6026 u64 64),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7834,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5003 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1399,(R (R Z6767 u16 16) u80 80),Z1399,Z1399⟩,⟨(R u109 Z2324 109),(R (R Z7365 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨(R u26 Z894 26),Z5294,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1630,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1630,Z1630⟩,⟨(R u49 Z2588 49),(R Z7500 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4526 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,Z5693,Z1101,Z1101⟩,⟨Z2017,Z7102,Z2017,Z2017⟩,⟨(R Z2866 u64 64),(R Z7695 u58 58),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z344,(R (R Z4854 u29 29) u93 93),Z344,Z344⟩,⟨Z1240,(R (R Z6250 u16 16) u80 80),Z1240,Z1240⟩,⟨(R u43 Z2223 43),(R (R Z7299 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z588 u16 16),Z5042,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z6801,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2435,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3524⟩,⟨⟨Z972,(R (R Z5368 u29 29) u93 93),Z972,Z972⟩,⟨(R Z1672 u80 80),(R Z6960 u70 70),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2661,(R Z7551 u64 64),Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨Z167,Z4608,Z167,Z167⟩,⟨Z1122,(R (R Z5733 u29 29) u93 93),Z1122,Z1122⟩,⟨Z2057,Z7159,Z2057,Z2057⟩,⟨Z2886,Z7743,Z2886,Z2886⟩⟩,⟨⟨Z369,Z4927,Z369,Z369⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z6490 u64 64),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2240 107),(R (R Z7328 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3299⟩,⟨⟨Z618,Z5221,Z618,Z618⟩,⟨(R Z1464 u124 124),(R Z6855 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2508 113),(R Z7421 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨Z999,(R (R Z5454 u29 29) u93 93),Z999,Z999⟩,⟨Z1772,(R Z6988 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2714 113),Z7588,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4210 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R (R Z5537 u29 29) u87 87) u93 93),Z1029,Z1029⟩,⟨Z1873,(R (R Z7029 u58 58) u70 70),Z1873,Z1873⟩,⟨Z2796,(R (R Z7632 u58 58) u64 64),Z2796,Z2796⟩⟩,⟨⟨Z194,Z4779,Z194,Z194⟩,⟨Z1158,Z5798,Z1158,Z1158⟩,⟨(R u102 Z2088 102),(R Z7214 u64 64),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7781 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z459,(R Z4974 u87 87),Z459,Z459⟩,⟨Z1372,(R Z6722 u70 70),Z1372,Z1372⟩,⟨(R u45 Z2299 45),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3372⟩,⟨⟨(R Z774 u80 80),Z5268,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,(R (R Z6916 u64 64) u70 70),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z7459 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4378 u29 29) u87 87) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1067 u29 29),(R (R Z5653 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1936 109),Z7070,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2843,(R Z7665 u58 58),Z2843,Z2843⟩⟩,⟨⟨Z300,(R Z4822 u87 87),Z300,Z300⟩,⟨Z1212,(R Z6054 u70 70),Z1212,Z1212⟩,⟨(R Z2178 u58 58),Z7257,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7844 u58 58),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5008 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1408,(R (R Z6773 u16 16) u80 80),Z1408,Z1408⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7372 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3467⟩,⟨⟨(R Z930 u90 90),Z5303,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6934 u70 70),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z7513,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4534 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R Z5708 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2022,Z7109,Z2022,Z2022⟩,⟨Z2871,(R Z7704 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z350 u87 87),Z4861,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1244,Z6304,Z1244,Z1244⟩,⟨(R u107 Z2227 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3238⟩,⟨⟨Z593,Z5053,Z593,Z593⟩,⟨(R u60 (R u26 Z1428 26) 60),Z6819,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7395 u16 16) u58 58) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3545⟩,⟨⟨(R Z985 u87 87),Z5375,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1676 u80 80),(R Z6966 u70 70),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2673,(R (R Z7566 u58 58) u64 64),Z2673,Z2673⟩,Z3859⟩⟩,⟨⟨⟨Z175,Z4734,Z175,Z175⟩,⟨Z1130,(R (R Z5742 u29 29) u93 93),Z1130,Z1130⟩,⟨Z2067,(R Z7166 u64 64),Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R Z7757 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z385,Z4933,Z385,Z385⟩,⟨(R u26 Z1309 26),(R Z6532 u64 64),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2244 43),(R (R Z7332 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u109 Z657 109),(R Z5228 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6880 u64 64),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2512 113),Z7425,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨Z1004,(R (R Z5459 u29 29) u93 93),Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z6997 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z7598,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,Z5488,Z1009,Z1009⟩,⟨Z1837,(R Z7003 u70 70),Z1837,Z1837⟩,⟨(R u62 Z2749 62),(R Z7610 u58 58),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z180,Z4741,Z180,Z180⟩,⟨(R Z1142 u70 70),Z5755,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u102 Z2076 102),(R (R Z7177 u16 16) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2942,Z7763,Z2942,Z2942⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4954,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1318 26),(R Z6568 u64 64),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2249 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3317⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R Z5247 u29 29) u93 93),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1572,(R Z6892 u70 70),Z1572,Z1572⟩,⟨(R u113 Z2517 113),Z7440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4280,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,(R Z5545 u87 87),Z1034,Z1034⟩,⟨Z1881,(R Z7052 u64 64),Z1881,Z1881⟩,⟨Z2815,Z7643,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),Z4789,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1163,Z5813,Z1163,Z1163⟩,⟨Z2093,Z7227,Z2093,Z2093⟩,⟨(R u107 Z3044 107),(R Z7795 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z496 78),Z4993,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,Z6736,Z1387,Z1387⟩,⟨(R u45 Z2309 45),(R (R Z7357 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3394⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5278,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z6922 u16 16) u70 70) u80 80),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),Z7480,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4470 u29 29) u93 93),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5659 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R u102 Z1990 102) u110 110),Z7079,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2853,(R Z7681 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z321,Z4842,Z321,Z321⟩,⟨Z1220,(R (R Z6170 u16 16) u80 80),Z1220,Z1220⟩,⟨(R Z2203 u110 110),(R Z7289 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z7851 u58 58) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z5017,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩,⟨⟨Z941,(R Z5330 u87 87),Z941,Z941⟩,⟨Z1656,(R Z6942 u70 70),Z1656,Z1656⟩,⟨Z2628,(R Z7529 u58 58),Z2628,Z2628⟩,Z3816⟩⟩,⟨⟨⟨Z159,Z4554,Z159,Z159⟩,⟨Z1110,(R (R Z5716 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2046,Z7139,Z2046,Z2046⟩,⟨Z2878,(R Z7728 u58 58),Z2878,Z2878⟩⟩,⟨⟨Z356,Z4885,Z356,Z356⟩,⟨(R Z1249 u87 87),(R Z6397 u64 64),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2233 107),(R (R Z7317 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3252⟩,⟨⟨Z611,Z5202,Z611,Z611⟩,⟨Z1444,(R Z6838 u64 64),Z1444,Z1444⟩,⟨(R (R Z2485 u80 80) u110 110),Z7406,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3575⟩,⟨⟨Z992,Z5403,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6971 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2680 u124 124),Z7574,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R (R (R Z5521 u29 29) u87 87) u93 93),Z1019,Z1019⟩,⟨Z1853,(R (R Z7015 u64 64) u70 70),Z1853,Z1853⟩,⟨(R u102 Z2772 102),Z7620,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z186,Z4750,Z186,Z186⟩,⟨(R Z1147 u70 70),Z5769,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2080,(R (R Z7184 u16 16) u80 80),Z2080,Z2080⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7768 u58 58) u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4965,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1328 26),(R Z6628 u64 64),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u107 Z2269 107),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3335⟩,⟨⟨(R Z746 u16 16),(R (R Z5258 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1580,(R Z6898 u70 70),Z1580,Z1580⟩,⟨Z2522,Z7448,Z2522,Z2522⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4325 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5558 u87 87),Z1038,Z1038⟩,⟨Z1887,(R (R Z7058 u16 16) u80 80),Z1887,Z1887⟩,⟨(R Z2835 u87 87),(R Z7650 u58 58),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4802 u29 29) u93 93),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1172,Z5856,Z1172,Z1172⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7237 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7826 u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4998,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1395,(R Z6763 u64 64),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5284,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z6926 u16 16) u70 70) u80 80),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2558 113),(R (R Z7488 u58 58) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4516 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1098,Z5675,Z1098,Z1098⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),Z7097,(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R Z2862 u64 64),(R (R Z7687 u58 58) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z331,(R (R Z4850 u29 29) u93 93),Z331,Z331⟩,⟨Z1224,(R (R Z6242 u16 16) u80 80),Z1224,Z1224⟩,⟨(R u43 Z2214 43),(R (R Z7296 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z579,Z5028,Z579,Z579⟩,⟨(R u60 (R u26 Z1417 26) 60),(R Z6792 u64 64),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7388 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3517⟩,⟨⟨Z960,(R (R Z5363 u29 29) u93 93),Z960,Z960⟩,⟨Z1664,(R Z6950 u70 70),Z1664,Z1664⟩,⟨(R u60 Z2648 60),Z7541,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3827⟩⟩,⟨⟨⟨Z164,Z4576,Z164,Z164⟩,⟨Z1114,(R (R Z5721 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2054,(R Z7143 u58 58),Z2054,Z2054⟩,⟨Z2882,Z7733,Z2882,Z2882⟩⟩,⟨⟨Z363,Z4922,Z363,Z363⟩,⟨Z1270,Z6452,Z1270,Z1270⟩,⟨(R u107 Z2237 107),(R (R Z7323 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3262⟩,⟨⟨Z615,(R (R Z5211 u29 29) u93 93),Z615,Z615⟩,⟨(R (R Z1461 u90 90) u124 124),Z6849,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2505 49),Z7417,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩,⟨⟨Z996,(R (R Z5443 u29 29) u93 93),Z996,Z996⟩,⟨(R u102 Z1768 102),(R Z6978 u70 70),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2708 113),Z7584,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R (R Z5533 u29 29) u87 87) u93 93),Z1026,Z1026⟩,⟨Z1866,(R Z7023 u70 70),Z1866,Z1866⟩,⟨(R Z2782 u126 126),Z7627,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z191,Z4772,Z191,Z191⟩,⟨Z1152,Z5778,Z1152,Z1152⟩,⟨Z2085,Z7198,Z2085,Z2085⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7776,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4970 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z6710 u58 58) u64 64),Z1361,Z1361⟩,⟨(R u107 Z2275 107),(R (R Z7346 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3353⟩,⟨⟨Z750,(R (R Z5263 u29 29) u93 93),Z750,Z750⟩,⟨Z1590,(R Z6905 u70 70),Z1590,Z1590⟩,⟨(R u49 Z2528 49),Z7453,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z5576 u87 87),Z1042,Z1042⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2839 u87 87),Z7655,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4814 u87 87),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1209,(R Z6028 u64 64),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7253,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R Z7836 u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5005 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R (R Z6769 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R (R Z7366 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨Z906,Z5297,Z906,Z906⟩,⟨(R Z1647 u64 64),(R (R (R (R Z6930 u16 16) u58 58) u70 70) u80 80),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2603 113),Z7502,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4528 u29 29) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,Z5697,Z1102,Z1102⟩,⟨Z2018,Z7103,Z2018,Z2018⟩,⟨Z2868,(R Z7696 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4855 u29 29) u93 93),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1241,(R (R Z6252 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u43 Z2224 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z589,Z5043,Z589,Z589⟩,⟨(R u60 Z1423 60),(R Z6805 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2456 u64 64),(R (R Z7392 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3525⟩,⟨⟨Z982,(R (R Z5369 u29 29) u93 93),Z982,Z982⟩,⟨Z1673,(R Z6961 u70 70),Z1673,Z1673⟩,⟨Z2664,(R Z7559 u58 58),Z2664,Z2664⟩,Z3831⟩⟩,⟨⟨⟨Z172,Z4674,Z172,Z172⟩,⟨Z1123,(R (R Z5734 u29 29) u93 93),Z1123,Z1123⟩,⟨Z2058,Z7160,Z2058,Z2058⟩,⟨Z2888,(R Z7746 u58 58),Z2888,Z2888⟩⟩,⟨⟨Z372,Z4928,Z372,Z372⟩,⟨(R Z1304 u90 90),Z6520,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2241 107),(R (R Z7329 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3300⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5224 u29 29) u87 87) u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6862 u64 64),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2509 113),(R Z7422 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨Z1000,(R (R Z5455 u29 29) u93 93),Z1000,Z1000⟩,⟨(R u102 Z1774 102),(R (R Z6990 u58 58) u70 70),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2718 113),Z7593,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4212 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R (R Z5538 u29 29) u87 87) u93 93),Z1030,Z1030⟩,⟨Z1875,(R (R Z7030 u64 64) u70 70),Z1875,Z1875⟩,⟨Z2797,Z7633,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z195 1),Z4780,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1159,Z5802,Z1159,Z1159⟩,⟨(R u102 Z2089 102),Z7215,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u43 Z3018 43),Z7782,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4975 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1381,(R (R Z6730 u64 64) u70 70),Z1381,Z1381⟩,⟨(R u45 Z2300 45),(R (R Z7353 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3375⟩,⟨⟨(R Z775 u80 80),Z5270,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1605,Z1605⟩,⟨(R u113 Z2550 113),(R Z7460 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4379 u29 29) u87 87) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5654 u29 29) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u102 Z1970 102),Z7072,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2844,(R Z7666 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z308,(R Z4825 u87 87),Z308,Z308⟩,⟨Z1214,(R Z6066 u70 70),Z1214,Z1214⟩,⟨Z2196,(R Z7263 u58 58),Z2196,Z2196⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7845 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z5011 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1409,(R (R Z6774 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R (R Z7373 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨(R Z931 u90 90),Z5306,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6935 u70 70),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7521 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4536 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,(R (R Z5710 u29 29) u93 93),Z1106,Z1106⟩,⟨Z2032,(R Z7127 u64 64),Z2032,Z2032⟩,⟨Z2874,(R Z7711 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z351 u87 87),Z4863,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1245,Z6336,Z1245,Z1245⟩,⟨(R u107 Z2228 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3239⟩,⟨⟨Z594,(R Z5194 u87 87),Z594,Z594⟩,⟨(R u60 (R u26 Z1429 26) 60),Z6820,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3546⟩,⟨⟨(R Z988 u87 87),Z5376,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1677 u80 80),(R Z6967 u70 70),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2675 u124 124),Z7567,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3860⟩⟩,⟨⟨⟨Z176,Z4736,Z176,Z176⟩,⟨Z1132,(R (R Z5743 u29 29) u93 93),Z1132,Z1132⟩,⟨Z2068,(R (R Z7172 u58 58) u64 64),Z2068,Z2068⟩,⟨(R u113 Z2924 113),(R Z7758 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z386,Z4936,Z386,Z386⟩,⟨(R u26 Z1310 26),Z6556,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7333 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u109 Z659 109),(R Z5229 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 Z1534 62),(R (R Z6883 u58 58) u64 64),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2513 113),Z7429,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨Z1005,(R (R Z5460 u29 29) u93 93),Z1005,Z1005⟩,⟨(R u107 Z1815 107),(R (R Z6999 u58 58) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),Z7599,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4008 u29 29) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1016,Z5489,Z1016,Z1016⟩,⟨Z1841,(R Z7004 u70 70),Z1841,Z1841⟩,⟨(R u62 Z2752 62),(R Z7611 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z181,Z4744,Z181,Z181⟩,⟨(R Z1144 u70 70),Z5756,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u102 Z2077 102),(R (R Z7178 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7764 u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4955 u29 29) u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1319 26),(R Z6598 u64 64),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7339 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3321⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z5248,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1577,(R Z6895 u70 70),Z1577,Z1577⟩,⟨(R u113 Z2518 113),(R Z7442 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z5550 u87 87),Z1035,Z1035⟩,⟨Z1882,(R (R Z7053 u16 16) u80 80),Z1882,Z1882⟩,⟨Z2818,Z7647,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z233 65),Z4790,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,Z5839,Z1164,Z1164⟩,⟨Z2094,Z7228,Z2094,Z2094⟩,⟨(R u107 Z3045 107),(R (R Z7796 u58 58) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z498 78),Z4995,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1391,Z6738,Z1391,Z1391⟩,⟨(R u45 Z2310 45),(R (R Z7358 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5279,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1621 u93 93),(R (R (R Z6923 u16 16) u70 70) u80 80),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2555 113),(R Z7481 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4472 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5662 u29 29) u93 93),Z1095,Z1095⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),Z7086,(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2856,(R Z7683 u58 58),Z2856,Z2856⟩⟩,⟨⟨Z323,Z4844,Z323,Z323⟩,⟨Z1221,(R (R Z6172 u16 16) u80 80),Z1221,Z1221⟩,⟨(R Z2204 u110 110),(R (R Z7292 u58 58) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z7852 u58 58) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z5020,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1414 26),Z6779,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩,⟨⟨Z957,(R (R Z5352 u29 29) u93 93),Z957,Z957⟩,⟨Z1658,(R Z6943 u70 70),Z1658,Z1658⟩,⟨(R u60 Z2633 60),(R Z7530 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3817⟩⟩,⟨⟨⟨Z160,Z4556,Z160,Z160⟩,⟨Z1111,(R (R Z5718 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2047,Z7140,Z2047,Z2047⟩,⟨Z2879,(R Z7729 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z357,Z4894,Z357,Z357⟩,⟨(R Z1251 u87 87),(R Z6400 u64 64),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2234 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3258⟩,⟨⟨(R Z612 u80 80),Z5204,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,Z6843,Z1445,Z1445⟩,⟨(R Z2486 u80 80),Z7411,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3613⟩,⟨⟨Z993,Z5404,Z993,Z993⟩,⟨Z1731,(R Z6972 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2682 49),(R Z7576 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1020,(R Z5522 u87 87),Z1020,Z1020⟩,⟨Z1856,(R Z7018 u70 70),Z1856,Z1856⟩,⟨Z2773,Z7624,Z2773,Z2773⟩⟩,⟨⟨Z187,Z4768,Z187,Z187⟩,⟨Z1149,Z5770,Z1149,Z1149⟩,⟨Z2081,(R (R (R Z7186 u16 16) u58 58) u80 80),Z2081,Z2081⟩,⟨(R (R Z2997 u90 90) u126 126),Z7769,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4967 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u26 Z1332 26) u58 58),(R Z6682 u58 58),(R (R u26 Z1332 26) u58 58),(R (R u26 Z1332 26) u58 58)⟩,⟨(R u107 Z2270 107),(R (R Z7343 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3337⟩,⟨⟨(R Z747 u16 16),(R (R Z5259 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1581,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1581,Z1581⟩,⟨(R u49 Z2523 49),Z7449,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4326 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R Z5567 u87 87),Z1039,Z1039⟩,⟨Z1888,(R (R Z7062 u16 16) u80 80),Z1888,Z1888⟩,⟨(R Z2836 u87 87),(R Z7651 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z268 u14 14),Z4806,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1201,Z5859,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7244,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7829 u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z512,Z5001,Z512,Z512⟩,⟨Z1397,(R (R Z6765 u16 16) u80 80),Z1397,Z1397⟩,⟨(R u109 Z2322 109),(R (R Z7362 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5292,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1625,Z1625⟩,⟨(R u49 Z2576 49),Z7490,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4518 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1099,Z5679,Z1099,Z1099⟩,⟨Z1996,Z7098,Z1996,Z1996⟩,⟨(R Z2864 u64 64),Z7688,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z335,(R (R Z4852 u29 29) u93 93),Z335,Z335⟩,⟨Z1238,(R (R Z6246 u16 16) u80 80),Z1238,Z1238⟩,⟨(R u43 Z2221 43),(R (R Z7297 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z586 u16 16),Z5038,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),Z6794,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7389 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3519⟩,⟨⟨Z970,(R (R Z5364 u29 29) u93 93),Z970,Z970⟩,⟨Z1666,(R (R Z6958 u64 64) u70 70),Z1666,Z1666⟩,⟨Z2651,(R Z7544 u58 58),Z2651,Z2651⟩,Z3828⟩⟩,⟨⟨⟨Z165,Z4602,Z165,Z165⟩,⟨Z1115,(R (R Z5724 u29 29) u93 93),Z1115,Z1115⟩,⟨Z2055,(R Z7150 u58 58),Z2055,Z2055⟩,⟨Z2883,(R Z7739 u58 58),Z2883,Z2883⟩⟩,⟨⟨Z365,(R Z4923 u87 87),Z365,Z365⟩,⟨Z1296,Z6456,Z1296,Z1296⟩,⟨(R u107 Z2238 107),(R (R Z7325 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3263⟩,⟨⟨(R Z616 u80 80),Z5213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6850,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u113 Z2506 113),Z7419,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩,⟨⟨Z997,Z5447,Z997,Z997⟩,⟨(R u102 Z1769 102),(R (R Z6980 u58 58) u70 70),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2712 113),(R Z7586 u58 58),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R (R (R Z5535 u29 29) u87 87) u93 93),Z1027,Z1027⟩,⟨Z1867,(R Z7024 u70 70),Z1867,Z1867⟩,⟨Z2787,(R Z7628 u58 58),Z2787,Z2787⟩⟩,⟨⟨Z192,(R (R Z4773 u29 29) u93 93),Z192,Z192⟩,⟨Z1154,Z5779,Z1154,Z1154⟩,⟨(R u102 Z2086 102),(R Z7200 u58 58),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7777,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4972 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R (R Z6712 u58 58) u64 64),Z1362,Z1362⟩,⟨(R u107 Z2277 107),(R (R Z7349 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨(R Z772 u80 80),(R (R Z5264 u29 29) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z6913 u70 70),Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z7455,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1045,(R Z5580 u87 87),Z1045,Z1045⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2840,Z7656,Z2840,Z2840⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z4815 u29 29) u87 87) u93 93),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1210,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1210,Z1210⟩,⟨Z2155,(R Z7255 u58 58),Z2155,Z2155⟩,⟨Z3105,(R (R Z7842 u58 58) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5006 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,(R (R Z6770 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u109 Z2326 109),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨Z921,Z5298,Z921,Z921⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z7507,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4530 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1103,Z5701,Z1103,Z1103⟩,⟨Z2020,Z7104,Z2020,Z2020⟩,⟨Z2869,Z7697,Z2869,Z2869⟩⟩,⟨⟨Z348,(R (R Z4858 u29 29) u93 93),Z348,Z348⟩,⟨Z1242,(R (R Z6264 u16 16) u80 80),Z1242,Z1242⟩,⟨(R u43 Z2225 43),(R (R Z7303 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z590 u16 16),Z5046,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1425 26),Z6809,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R Z2457 u16 16),(R (R (R Z7393 u16 16) u58 58) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3528⟩,⟨⟨(R Z983 u87 87),(R (R Z5372 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1674 u80 80),(R Z6962 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2667,(R Z7560 u64 64),Z2667,Z2667⟩,Z3854⟩⟩,⟨⟨⟨Z173,Z4696,Z173,Z173⟩,⟨Z1126,(R (R Z5738 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2059,Z7163,Z2059,Z2059⟩,⟨Z2889,(R Z7752 u58 58),Z2889,Z2889⟩⟩,⟨⟨(R Z377 u16 16),Z4930,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z6526 u58 58),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2242,(R (R (R Z7330 u16 16) u58 58) u80 80),Z2242,Z2242⟩,Z3310⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5225 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,(R Z6868 u64 64),Z1519,Z1519⟩,⟨(R u113 Z2510 113),Z7423,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨Z1001,(R (R Z5457 u29 29) u93 93),Z1001,Z1001⟩,⟨(R u102 Z1775 102),(R (R Z6991 u64 64) u70 70),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2719 113),(R Z7595 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R (R Z5541 u29 29) u87 87) u93 93),Z1031,Z1031⟩,⟨Z1876,(R (R Z7032 u58 58) u70 70),Z1876,Z1876⟩,⟨Z2807,Z7639,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z200 1),Z4783,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z5803,Z1160,Z1160⟩,⟨(R u102 Z2090 102),Z7223,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u107 Z3037 107),Z7783,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4978 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1382,(R (R Z6732 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u45 Z2301 45),(R (R Z7354 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3378⟩,⟨⟨Z776,Z5271,Z776,Z776⟩,⟨Z1608,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1608,Z1608⟩,⟨(R u113 Z2551 113),(R Z7467 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4380 u29 29) u87 87) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5656 u29 29) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u102 Z1972 102),Z7073,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2847,(R Z7671 u58 58),Z2847,Z2847⟩⟩,⟨⟨Z309,(R (R Z4838 u29 29) u93 93),Z309,Z309⟩,⟨Z1215,(R (R Z6094 u58 58) u70 70),Z1215,Z1215⟩,⟨Z2197,(R Z7271 u64 64),Z2197,Z2197⟩,⟨(R u109 Z3143 109),(R Z7847 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),Z5012,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1410,(R (R Z6775 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3491⟩,⟨⟨Z932,Z5309,Z932,Z932⟩,⟨Z1652,(R Z6936 u70 70),Z1652,Z1652⟩,⟨(R u113 Z2616 113),Z7522,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R (R Z4540 u29 29) u93 93),Z141,Z141⟩,⟨Z1107,(R (R Z5711 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2035,Z7128,Z2035,Z2035⟩,⟨Z2875,(R Z7722 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z352 u87 87),Z4864,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1246,(R Z6342 u58 58),Z1246,Z1246⟩,⟨(R u107 Z2229 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3241⟩,⟨⟨Z605,(R (R Z5197 u29 29) u93 93),Z605,Z605⟩,⟨(R u60 Z1431 60),Z6824,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2482 u110 110),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3566⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6968 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2676 u124 124),Z7568,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3861⟩⟩,⟨⟨⟨Z177,(R Z4737 u87 87),Z177,Z177⟩,⟨Z1134,(R (R Z5746 u29 29) u93 93),Z1134,Z1134⟩,⟨Z2069,(R (R Z7173 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u113 Z2928 113),Z7759,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z389,(R (R Z4941 u29 29) u93 93),Z389,Z389⟩,⟨(R u26 Z1312 26),(R Z6561 u58 58),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2246 43),(R (R Z7334 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u78 Z703 78),(R Z5230 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2514 113),Z7430,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3654⟩,⟨⟨Z1006,(R (R Z5463 u29 29) u93 93),Z1006,Z1006⟩,⟨(R u107 Z1819 107),(R (R Z7000 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2731,Z7600,Z2731,Z2731⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,Z5493,Z1017,Z1017⟩,⟨Z1849,(R Z7005 u70 70),Z1849,Z1849⟩,⟨(R Z2757 u38 38),(R Z7617 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z184,Z4746,Z184,Z184⟩,⟨(R Z1145 u70 70),Z5757,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u102 Z2078 102),(R (R Z7179 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7765 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4959,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1321 26),(R Z6624 u58 58),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2251 43),(R (R Z7340 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z5253,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1578,(R Z6896 u70 70),Z1578,Z1578⟩,⟨(R u113 Z2519 113),(R Z7443 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4300,Z35,Z35⟩,⟨Z1036,(R Z5554 u87 87),Z1036,Z1036⟩,⟨Z1885,(R (R Z7054 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2821,Z7648,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z237 65),Z4792,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1165,Z5849,Z1165,Z1165⟩,⟨Z2095,Z7234,Z2095,Z2095⟩,⟨(R Z3047 u124 124),(R Z7813 u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z500,Z4996,Z500,Z500⟩,⟨Z1393,Z6739,Z1393,Z1393⟩,⟨(R u45 Z2311 45),(R (R Z7359 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5280,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z6924 u16 16) u70 70) u80 80),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),(R Z7484 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4474,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5663,Z1096,Z1096⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),Z7090,(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2859,(R Z7684 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z328,Z4848,Z328,Z328⟩,⟨Z1222,(R (R Z6234 u16 16) u80 80),Z1222,Z1222⟩,⟨(R Z2206 u110 110),(R (R Z7294 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z559,Z5023,Z559,Z559⟩,⟨(R u26 Z1415 26),Z6781,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7386 u16 16) u58 58) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩,⟨⟨Z958,Z5353,Z958,Z958⟩,⟨Z1660,(R (R Z6944 u58 58) u70 70),Z1660,Z1660⟩,⟨(R u60 Z2645 60),Z7532,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3825⟩⟩,⟨⟨⟨Z161,Z4566,Z161,Z161⟩,⟨Z1112,(R (R Z5719 u29 29) u93 93),Z1112,Z1112⟩,⟨Z2048,Z7141,Z2048,Z2048⟩,⟨Z2880,(R Z7731 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z359,Z4897,Z359,Z359⟩,⟨(R Z1252 u87 87),(R Z6442 u58 58),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2235 107),(R (R Z7320 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3260⟩,⟨⟨(R Z613 u80 80),Z5207,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,(R Z6846 u58 58),Z1447,Z1447⟩,⟨(R u49 Z2490 49),Z7413,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨Z994,Z5408,Z994,Z994⟩,⟨(R Z1754 u38 38),(R Z6973 u70 70),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2688 49),(R Z7577 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4078 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R Z5527 u87 87),Z1021,Z1021⟩,⟨Z1858,(R (R Z7021 u64 64) u70 70),Z1858,Z1858⟩,⟨(R u102 Z2776 102),(R Z7625 u58 58),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z189,Z4769,Z189,Z189⟩,⟨Z1150,Z5773,Z1150,Z1150⟩,⟨Z2082,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2082,Z2082⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7774 u58 58),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4968 u29 29) u87 87) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z6694 u58 58),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u107 Z2272 107),(R (R Z7344 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3339⟩,⟨⟨(R Z748 u16 16),(R (R Z5261 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,(R Z6902 u70 70),Z1582,Z1582⟩,⟨(R u49 Z2525 49),(R Z7451 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4327 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1040,(R Z5568 u87 87),Z1040,Z1040⟩,⟨Z1889,(R (R Z7063 u16 16) u80 80),Z1889,Z1889⟩,⟨(R Z2837 u87 87),Z7653,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4809,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1203,Z5865,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7246 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R Z3076 u58 58) 60),(R (R Z7832 u58 58) u64 64),(R u60 (R Z3076 u58 58) 60),(R u60 (R Z3076 u58 58) 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5002 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,(R (R Z6766 u16 16) u80 80),Z1398,Z1398⟩,⟨(R u109 Z2323 109),(R (R Z7363 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨Z1626,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1626,Z1626⟩,⟨(R u49 Z2579 49),Z7496,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4520 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,Z5692,Z1100,Z1100⟩,⟨Z2006,Z7101,Z2006,Z2006⟩,⟨(R Z2865 u64 64),Z7693,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z341,(R (R Z4853 u29 29) u93 93),Z341,Z341⟩,⟨Z1239,(R (R Z6248 u16 16) u80 80),Z1239,Z1239⟩,⟨(R u43 Z2222 43),(R (R Z7298 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩,⟨⟨(R Z587 u16 16),Z5041,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,Z6796,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩,⟨⟨Z971,(R (R Z5367 u29 29) u93 93),Z971,Z971⟩,⟨Z1669,(R Z6959 u70 70),Z1669,Z1669⟩,⟨Z2660,(R Z7545 u64 64),Z2660,Z2660⟩,Z3829⟩⟩,⟨⟨⟨Z166,Z4604,Z166,Z166⟩,⟨Z1121,(R (R Z5732 u29 29) u93 93),Z1121,Z1121⟩,⟨Z2056,Z7158,Z2056,Z2056⟩,⟨Z2884,(R Z7740 u64 64),Z2884,Z2884⟩⟩,⟨⟨Z366,(R (R Z4926 u29 29) u93 93),Z366,Z366⟩,⟨(R (R Z1301 u90 90) u93 93),Z6458,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2239 107),(R (R Z7327 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3298⟩,⟨⟨(R Z617 u80 80),Z5218,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6851,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2507 113),Z7420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩,⟨⟨Z998,Z5453,Z998,Z998⟩,⟨(R u102 Z1770 102),(R (R Z6981 u64 64) u70 70),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2713 113),(R Z7587 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,(R (R (R Z5536 u29 29) u87 87) u93 93),Z1028,Z1028⟩,⟨Z1870,(R Z7028 u70 70),Z1870,Z1870⟩,⟨Z2795,(R Z7629 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z193,Z4774,Z193,Z193⟩,⟨Z1155,Z5796,Z1155,Z1155⟩,⟨(R u102 Z2087 102),(R Z7201 u64 64),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7779,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z455,(R Z4973 u87 87),Z455,Z455⟩,⟨Z1371,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1371,Z1371⟩,⟨(R Z2294 u124 124),(R (R (R Z7351 u16 16) u58 58) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3359⟩,⟨⟨(R Z773 u80 80),(R (R Z5267 u29 29) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(R (R Z6915 u58 58) u70 70),Z1592,Z1592⟩,⟨(R u49 Z2532 49),Z7457,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4377 u29 29) u87 87) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z5583 u87 87),Z1065,Z1065⟩,⟨(R u109 Z1930 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2841,(R Z7659 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4816 u87 87),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1211,(R Z6044 u70 70),Z1211,Z1211⟩,⟨(R Z2176 u58 58),(R Z7256 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7843,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5007 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1407,(R (R Z6771 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2327 109),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3465⟩,⟨⟨Z922,Z5299,Z922,Z922⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6933 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7511 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4532 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,Z5704,Z1104,Z1104⟩,⟨Z2021,Z7108,Z2021,Z2021⟩,⟨Z2870,(R Z7703 u58 58),Z2870,Z2870⟩⟩,⟨⟨(R Z349 u87 87),Z4859,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1243,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1243,Z1243⟩,⟨(R u107 Z2226 107),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z591 u16 16),Z5050,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z6817 u64 64),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3540⟩,⟨⟨(R Z984 u87 87),Z5373,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1675 u80 80),(R Z6965 u70 70),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2670,(R Z7563 u64 64),Z2670,Z2670⟩,Z3858⟩⟩,⟨⟨⟨Z174,Z4718,Z174,Z174⟩,⟨Z1128,(R (R Z5739 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2066,Z7164,Z2066,Z2066⟩,⟨Z2892,(R Z7753 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z378 u16 16),Z4932,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1308 26),(R Z6528 u58 58),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2243 43),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5226 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1530 26),(R Z6877 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2511 113),Z7424,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨Z1002,(R (R Z5458 u29 29) u93 93),Z1002,Z1002⟩,⟨Z1781,(R Z6992 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R Z7596 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4270 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5542 u87 87),Z1032,Z1032⟩,⟨Z1878,(R (R Z7033 u64 64) u70 70),Z1878,Z1878⟩,⟨Z2809,(R Z7641 u58 58),Z2809,Z2809⟩⟩,⟨⟨(R u1 Z206 1),(R Z4785 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5806,Z1161,Z1161⟩,⟨(R u102 Z2091 102),(R Z7225 u58 58),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u107 Z3041 107),(R Z7789 u58 58),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z489,(R (R Z4991 u29 29) u93 93),Z489,Z489⟩,⟨Z1383,Z6733,Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R (R Z7355 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5273,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1617,Z1617⟩,⟨(R u113 Z2552 113),Z7476,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4384 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),(R (R Z5657 u29 29) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1975 102),Z7076,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2850,(R Z7672 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z310,Z4839,Z310,Z310⟩,⟨Z1217,(R (R Z6098 u64 64) u70 70),Z1217,Z1217⟩,⟨Z2201,(R Z7286 u64 64),Z2201,Z2201⟩,⟨(R u109 Z3145 109),(R (R Z7848 u58 58) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z554 107),Z5014,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,(R (R Z6776 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3495⟩,⟨⟨(R Z933 u90 90),(R (R Z5316 u29 29) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1653,(R Z6937 u70 70),Z1653,Z1653⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3811⟩⟩,⟨⟨⟨Z155,(R (R Z4550 u29 29) u93 93),Z155,Z155⟩,⟨Z1108,(R (R Z5712 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2043,(R Z7136 u64 64),Z2043,Z2043⟩,⟨Z2876,(R Z7725 u58 58),Z2876,Z2876⟩⟩,⟨⟨Z353,Z4867,Z353,Z353⟩,⟨Z1247,(R Z6344 u58 58),Z1247,Z1247⟩,⟨(R u107 Z2230 107),(R (R Z7310 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3244⟩,⟨⟨Z606,Z5198,Z606,Z606⟩,⟨(R u60 Z1432 60),(R Z6827 u58 58),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7399,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3569⟩,⟨⟨Z990,Z5384,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6969 u58 58) u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2678 u124 124),Z7569,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3862⟩⟩,⟨⟨⟨Z178,Z4739,Z178,Z178⟩,⟨Z1136,(R (R Z5749 u29 29) u93 93),Z1136,Z1136⟩,⟨(R Z2073 u38 38),(R (R Z7175 u16 16) u80 80),(R Z2073 u38 38),(R Z2073 u38 38)⟩,⟨(R u113 Z2934 113),(R Z7761 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z398,Z4942,Z398,Z398⟩,⟨(R u26 Z1313 26),(R Z6562 u58 58),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2247 43),(R (R Z7335 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z5231 u87 87),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1559 78),(R Z6886 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2515 113),(R Z7432 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨Z1007,Z5476,Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R Z7001 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,Z7601,Z2734,Z2734⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23459 ok23459)
