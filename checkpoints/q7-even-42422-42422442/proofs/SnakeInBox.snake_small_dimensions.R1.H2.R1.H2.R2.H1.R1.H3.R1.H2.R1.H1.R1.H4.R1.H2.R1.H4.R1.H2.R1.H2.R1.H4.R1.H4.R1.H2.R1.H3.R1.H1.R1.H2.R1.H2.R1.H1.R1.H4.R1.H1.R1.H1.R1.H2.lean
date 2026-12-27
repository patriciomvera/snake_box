import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s22393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971124496269356) (lf 936856487249707076) (lf 57349)) (node (lf 128104984289445) (lf 8855446054063609479208) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 140746615259144) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 17181261866) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 110512261111941) (lf 684626312090026000) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468971) (lf 8855446061760190873654) (lf 7449468971) (lf 7449468971)) (node (lf 8855378520966094717072) (lf 140747017928716) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023667) (lf 1153014974101405732) (lf 2023667) (lf 2023667))) (node (node (lf 96766755192968) (lf 711652312464211992) (lf 96766755192968) (lf 96766755192968)) (node (lf 135802102669491) (lf 1004384089891045384) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 828760191729549324) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 7231952430489609371686) (lf 3227941) (lf 3227941))) (node (node (lf 10551960965571011592206) (lf 86869874688030) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1099000915631702052) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413)) (node (lf 3211625) (lf 8560118009296671146032) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 878307492667850806) (lf 1153055658985029712) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 864785694911365164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 6125057697579801018376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 134152364916786) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 8264898028930557345808) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 1080976068271767610) (lf 62125695639569) (lf 62125695639569)) (node (lf 729111) (lf 11811553292) (lf 729111) (lf 729111)) (node (lf 17248755897) (lf 8781451909986754379812) (lf 17248755897) (lf 17248755897))) (node (node (lf 5704458261) (lf 7527091320773662916632) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 1728524) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 127555966140428) (lf 1843421) (lf 1843421)) (node (lf 3506485) (lf 9003083055948826001446) (lf 3506485) (lf 3506485))) (node (node (lf 88255274378863047984037892) (lf 864777995511398430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1098994319367241776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 6567833605142233874452) (lf 15503777959) (lf 15503777959)) (node (lf 3441021) (lf 1153049059767681072) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 918839888039215168) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1008911876090232878) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 8781415865796572561416) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 17181474884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 43433863667727) (lf 864770297587777552) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564863656) (lf 8265060184905422045248) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 882795691481792524) (lf 2023623) (lf 2023623)) (node (lf 208914994790492) (lf 9002893903664964468772) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31337759285257) (lf 7527172385566955733016) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362559535) (lf 950367283447365652) (lf 4362559535) (lf 4362559535)) (node (lf 1153045214564942040) (lf 140753461166092) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3539273) (lf 1153019372550635562) (lf 3539273) (lf 3539273))) (node (node (lf 1035920284480454790) (lf 1008893186406088734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 950367285863284792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 1153022669609173012) (lf 16175145189) (lf 16175145189)) (node (lf 107212584632344) (lf 8560172053591711318066) (lf 107212584632344) (lf 107212584632344)))) (node (node (node (lf 40133852274697) (lf 112161125810252) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693907620) (lf 1008906378532044854) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595529) (lf 1153022668803866632) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464106941382832) (lf 846768000416923684) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 26939175854093) (lf 8855355968876922372112) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852204083) (lf 8855446071655795523656) (lf 7852204083) (lf 7852204083)) (node (lf 761931) (lf 801734195516096524) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 9002776811174164250662) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850651272) (lf 756691601904173086) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523276335) (lf 2097375) (lf 8523276335) (lf 8523276335)) (node (lf 1990851) (lf 8560090969007209201678) (lf 1990851) (lf 1990851)) (node (lf 3490135) (lf 1153029268155433002) (lf 3490135) (lf 3490135))) (node (node (lf 31338833158153) (lf 819747499614322728) (lf 31338833158153) (lf 31338833158153)) (node (lf 7181295691) (lf 1099005867393450088) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 134151425392676) (lf 16040943787) (lf 16040943787)) (node (lf 927848736225869854) (lf 1098981675520393272) (lf 927848736225869854) (lf 927848736225869854))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939220014) (lf 140750643232836) (lf 77978150488493595035746308)) (node (lf 101716705222793) (lf 900814488306303020) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062963875027697860) (lf 6493920521460625080328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 107763951239216) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 8855121781696298680336) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 918839882200645690) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 792714901499052044) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 7231916400593078714404) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845489248256136) (lf 7084306412609045069848) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 828762948696850582) (lf 950356287525617672) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728667) (lf 1062947375842476044) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 882808892198256678) (lf 3211559) (lf 3211559))) (node (node (lf 122056462221454) (lf 819742002056183838) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 1004403883113906214) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 846766899831537684) (lf 16443547813) (lf 16443547813)) (node (lf 3375473) (lf 882808892869345328) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 100066497904694) (lf 1153055660595642472) (lf 1089541)) (node (lf 94569476931722) (lf 864791188308672558) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092016033906830) (lf 8560027915313891016712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 114361557975096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42332338626571) (lf 819734300642885648) (lf 42332338626571) (lf 42332338626571)) (node (lf 91882494582086001678942224) (lf 123151745450042) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038938879508502) (lf 13959299084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153056760913395896) (lf 7674674287159932289060) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1237015) (lf 864774695634288664) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 116010825220108) (lf 101717107875993) (lf 101717107875993)) (node (lf 1040479) (lf 17181409292) (lf 1040479) (lf 1040479)) (node (lf 3440961) (lf 6789194546121779052586) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284316102818) (lf 7600959365160463040542) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 116011094655026) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 8560081965106489327636) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473791) (lf 1153052358302613552) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617368583) (lf 1008913531800387648) (lf 2617368583) (lf 2617368583)) (node (lf 11068532859376786243596) (lf 112158642372654) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395921) (lf 8560081958509419560968) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 17181573200) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113809185431687) (lf 1080943082922786832) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959873587) (lf 8855365002464456196160) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1098968476816801804) (lf 6510288981) (lf 6510288981)) (node (lf 17248821441) (lf 9002947946860493013028) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560988168) (lf 900803496814116888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362526751) (lf 1062965520469164052) (lf 4362526751) (lf 4362526751)) (node (lf 106994141370981130044981282) (lf 96766553096206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359055) (lf 8560118005998136262698) (lf 3359055) (lf 3359055))) (node (node (lf 26940786663461) (lf 774711503340535848) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 1062965522885083192) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145129) (lf 9002947938064399990804) (lf 16175145129) (lf 16175145129)) (node (lf 918841536568459288) (lf 8781587025672157134898) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 79791760605869319544422404) (lf 113262784921678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 7527136373262611120182) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595473) (lf 140750105935880) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 8781397866791225835556) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 79173293604880) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825508373) (lf 8855365009061525962828) (lf 3825508373) (lf 3825508373)) (node (lf 680011) (lf 1044928579017981964) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 7674638259462424887334) (lf 3375377) (lf 3375377))) (node (node (lf 1269899) (lf 756691604454309918) (lf 1269899) (lf 1269899)) (node (lf 4362543153) (lf 950357388916310052) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 8781587005880947834894) (lf 7315726437) (lf 7315726437)) (node (lf 3408225) (lf 9003074050948594499626) (lf 3408225) (lf 3408225))) (node (node (lf 57728186064937) (lf 92367432925224) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 1099008066416705644) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 12617826342) (lf 1941613) (lf 1941613)) (node (lf 89620801896478) (lf 8560226100085774745656) (lf 89620801896478) (lf 89620801896478))))) (node (node (node (node (lf 1335429) (lf 109964249595950) (lf 140753059151976) (lf 1335429)) (node (lf 8560118009301034123428) (lf 1080958476085477420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 130853695766576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7379454317793297612932) (lf 711647909854298128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 1080969471201902650) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990867) (lf 882786895388639244) (lf 1990867) (lf 1990867)) (node (lf 17249001657) (lf 8781442902787499622436) (lf 17249001657) (lf 17249001657))) (node (node (lf 10134659219) (lf 864774695634190360) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 950360685572194312) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956932425629850) (lf 103366441500684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162411) (lf 8781532975879558823974) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 927828389891883038) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 950357389721616432) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 6494019607249497178132) (lf 7047274535) (lf 7047274535)) (node (lf 3506545) (lf 1098981674983522352) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483134469) (lf 109964249595962) (lf 2483134469) (lf 2483134469)) (node (lf 128654337392778) (lf 105557411708974) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434573) (lf 846767998537875464) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 13154877508) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000834017446539126980612) (lf 1008885487811018768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 131949851967546) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 16375513100) (lf 2023641) (lf 2023641)) (node (lf 1040507) (lf 9002839860469435924516) (lf 1040507) (lf 1040507))) (node (node (lf 10671562903) (lf 83571339903000) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 129756532932620) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 140750642249740) (lf 1826975) (lf 1826975)) (node (lf 3195205) (lf 9002803834970951778346) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952419553314) (lf 918821191039942686) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1044957721042681906) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 6789203541226405904404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 107212047761424) (lf 8560118010396182773810) (lf 107212047761424) (lf 107212047761424)))) (node (node (node (lf 13355786375) (lf 918844288233209928) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 8456405038) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843385361) (lf 1153018270757289992) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347121) (lf 17181769832) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 711647915559436422) (lf 8855301925681393827856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225610002451) (lf 105561572671552) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510288921) (lf 828753594659684364) (lf 6510288921) (lf 6510288921)) (node (lf 3252619) (lf 9003074047650059616292) (lf 3252619) (lf 3252619))) (node (node (lf 101715094446217) (lf 918817895323631640) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358239) (lf 14161477688) (lf 8523358239) (lf 8523358239)) (node (lf 1876163) (lf 130851414065166) (lf 1876163) (lf 1876163)) (node (lf 3539279) (lf 882808892466692138) (lf 3539279) (lf 3539279))) (node (node (lf 31339370061863) (lf 918826688060964904) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769540) (lf 140752455139384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 93469494558756) (lf 7315742763) (lf 7315742763)) (node (lf 107212585287704) (lf 8781695112063214223410) (lf 107212585287704) (lf 107212585287704)))) (node (node (node (lf 92918464454791) (lf 13087260756) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060967) (lf 8855301946572114755638) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556881) (lf 9003056017858387312648) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 6789167521225479897124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 6198817661073102192664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1387172460663029780) (lf 1080976069211586636) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 104576584825608356753915930) (lf 801737494051029004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 9002803832771928522790) (lf 3408153) (lf 3408153))) (node (node (lf 14832607381) (lf 8264916051025648255006) (lf 14832607381) (lf 14832607381)) (node (lf 141300197728433) (lf 950373881590972452) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 93468420816916) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 846774598292095024) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 8855301938875533361192) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 140753864745076) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 96768432144426) (lf 7315497005) (lf 7315497005)) (node (lf 107213658472488) (lf 8707908139066776682552) (lf 107213658472488) (lf 107213658472488))))) (node (node (node (node (lf 1335431) (lf 131954482479150) (lf 1153035866970128452) (lf 1335431)) (node (lf 8560118009301034107016) (lf 864785690750566444) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929432590) (lf 114358336749576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796814) (lf 12617924658) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885787659) (lf 756683905322778640) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446957) (lf 1008916274136809530) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762089264516544363790356) (lf 140747420631052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443580601) (lf 846774597486788644) (lf 16443580601) (lf 16443580601))) (node (node (lf 7748434236364146507923) (lf 83571339804696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 1098994316682887176) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 1098979471933243404) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 1153035864956862502) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 86869874786334) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 1004410480854859824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 8560054943508725055508) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8560226095687728234544) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 131954482479162) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 8456192046) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523123217) (lf 6494019600652427411464) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363565) (lf 15973449838) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 7084369458605781860368) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 8265042170506912530496) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 792723697592205324) (lf 1728663) (lf 1728663)) (node (lf 1711434936395595868) (lf 1062952877159186468) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10671546503) (lf 864774696976515096) (lf 10671546503) (lf 10671546503)) (node (lf 3959840811) (lf 950356287928270862) (lf 3959840811) (lf 3959840811)) (node (lf 1585320401457348696) (lf 1099005860212703244) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293511) (lf 7231925411090868355114) (lf 3293511) (lf 3293511))) (node (node (lf 127004935774343) (lf 927828393113272350) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 1099000916571226162) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1153019371074240532) (lf 132506789404873) (lf 132506789404873)) (node (lf 900827137522073616) (lf 1062952878098710578) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 11208417415) (lf 109962102554696) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 864791188308705334) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 8781451894593591590920) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506789224625) (lf 17181868148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927828394321764486) (lf 8855337954478412857360) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133052920774802) (lf 8265060189303468556360) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272217) (lf 1071947978161569804) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 1153055656032239652) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 8855446045267516456984) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3959808031) (lf 15570985064) (lf 3959808031) (lf 3959808031)) (node (lf 1892547) (lf 6789167509130851991566) (lf 1892547) (lf 1892547)) (node (lf 3473749) (lf 1071960076816597034) (lf 3473749) (lf 3473749))) (node (node (lf 57727112241161) (lf 819747495050919976) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 1098994320709419076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 12617809956) (lf 15906726091) (lf 15906726091)) (node (lf 878301993499017246) (lf 1153051258925187122) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 110512261111943) (lf 131954482593904) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154468903) (lf 918834385179476022) (lf 3154468903) (lf 3154468903)) (node (lf 132505178546321) (lf 1153055654153191432) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 8560054952304818077732) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 7084261376612771282968) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655831) (lf 123153758814292) (lf 3825655831) (lf 3825655831)) (node (lf 2056413) (lf 1044931877552914444) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 8560090982201348735014) (lf 3473695) (lf 3473695))) (node (node (lf 14765490330) (lf 900806791724908574) (lf 14765490330) (lf 14765490330)) (node (lf 140750441873584) (lf 1062965521542905892) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906709733) (lf 12617678868) (lf 15906709733) (lf 15906709733)) (node (lf 3228003) (lf 8781451916583824146480) (lf 3228003) (lf 3228003))) (node (node (lf 128105521160359) (lf 900812292907139112) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 801715503818178568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 107763548586026) (lf 132507057823917) (lf 132507057823917)) (node (lf 107213926907948) (lf 9003074058645175894072) (lf 107213926907948) (lf 107213926907948)))))) (node (node (node (node (node (lf 90117) (lf 107213927465004) (lf 1044942878306795588) (lf 90117)) (node (lf 101716168319113) (lf 1008898683964227624) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960662733) (lf 78074452492296) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218401956012) (lf 97868346441776) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 92919001391241) (lf 7379382255796850196496) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449468967) (lf 1008906380545622070) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 9932275724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023655) (lf 6567833613938326896676) (lf 2023655) (lf 2023655))) (node (node (lf 114358941237384) (lf 756688303369289752) (lf 114358941237384) (lf 114358941237384)) (node (lf 101717107859607) (lf 14161084424) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 882803388063301644) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 999886538786652302) (lf 819741997492781086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 140751649669156) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6493992585651732906004) (lf 15906676933) (lf 15906676933)) (node (lf 3309929) (lf 8707691961886615994416) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 927848737836482614) (lf 1153051262549065832) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 94566456393772) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8191291231262545068174) (lf 6493992579054663139336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 17181327410) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 8855193839290336739344) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 112158642372666) (lf 62126769446929) (lf 62126769446929)) (node (lf 974919) (lf 12348489740) (lf 974919) (lf 974919)) (node (lf 15638143161) (lf 9002812838871671652388) (lf 15638143161) (lf 15638143161))) (node (node (lf 10268876947) (lf 819738700702728216) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 116009482878988) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 129754989428748) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 1153052357631524902) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 140751649767472) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 6789194534027151147028) (lf 1908841) (lf 1908841)) (node (lf 3506557) (lf 9003074054247129382960) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 918841539252813888) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1080969471201902638) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418185) (lf 6567833598545164107784) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 127557308317776) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87420906365067) (lf 918813493921529872) (lf 87420906365067) (lf 87420906365067)) (node (lf 1080961228892078224) (lf 918839885556187200) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1630359) (lf 1044925280483049484) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529118) (lf 1153029267752779812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330428896601853558792) (lf 7600959361861928157208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362559519) (lf 1004410478975811604) (lf 4362559519) (lf 4362559519)) (node (lf 1153045214564909264) (lf 140753863868428) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375437) (lf 846777896424374314) (lf 3375437) (lf 3375437))) (node (node (lf 8486322021408760414342) (lf 1080950780444147742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 1004417078461595704) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241449) (lf 1062952876085444628) (lf 15638241449) (lf 15638241449)) (node (lf 107212584730648) (lf 8707746006181656166450) (lf 107212584730648) (lf 107212584730648)))) (node (node (node (lf 40134926016521) (lf 112163273293900) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025450) (lf 1080963973643714614) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 114912858284177) (lf 882808890184990728) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 7231871364596804927524) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44531361898509) (lf 918813497277120528) (lf 44531361898509) (lf 44531361898509)) (node (lf 3422855189) (lf 1008916276150272072) (lf 3422855189) (lf 3422855189)) (node (lf 1007709) (lf 828755793682972684) (lf 1007709) (lf 1007709)) (node (lf 3195149) (lf 6567833615037838524454) (lf 3195149) (lf 3195149))) (node (node (lf 3959676955) (lf 6715371534432717832222) (lf 3959676955) (lf 3959676955)) (node (lf 8523276319) (lf 1004393987374891044) (lf 8523276319) (lf 8523276319)) (node (lf 1990819) (lf 882808890587643918) (lf 1990819) (lf 1990819)) (node (lf 3490139) (lf 1153035865225297962) (lf 3490139) (lf 3490139))) (node (node (lf 57728185999397) (lf 864783491727310888) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893214411) (lf 140753059340392) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 17181212708) (lf 16846250155) (lf 16846250155)) (node (lf 107212987596830) (lf 8560172056890246201400) (lf 107212987596830) (lf 107212987596830))))) (node (node (node (node (lf 1106053) (lf 13086703662) (lf 1044949475376562256) (lf 1106053)) (node (lf 128104984289417) (lf 918828887084220460) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298815690) (lf 6789068426640514777096) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856929871) (lf 114361021104176) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6198790635083801870468) (lf 684626316653428752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189333009) (lf 927847081589604410) (lf 26941189333009) (lf 26941189333009)) (node (lf 942163) (lf 801722100888010764) (lf 942163) (lf 942163)) (node (lf 17249001717) (lf 7674638258362913259556) (lf 17249001717) (lf 17249001717))) (node (node (lf 114361021636744) (lf 756688308737998872) (lf 114361021636744) (lf 114361021636744)) (node (lf 1107986675685277862) (lf 1004399483054063624) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2056395) (lf 1071954575231434764) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 1044938478783889446) (lf 3227943) (lf 3227943))) (node (node (lf 999886538786652302) (lf 864777994169171998) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 1044951123167608870) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 8707601874500905631764) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 936852088397889584) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 107214598553654) (lf 1153052362329145452) (lf 872488965)) (node (lf 128654404575394) (lf 100061195714606) (lf 128654404575394) (lf 128654404575394)) (node (lf 1712209) (lf 1153011673687425032) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 129754720993336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217707533) (lf 79168729890832) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751766697) (lf 8456405050) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777875) (lf 15570108428) (lf 1777875) (lf 1777875)) (node (lf 1108019664322756792) (lf 8560118002699601379364) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2080579607) (lf 83568521330712) (lf 2080579607) (lf 2080579607)) (node (lf 12416639145) (lf 122607894986764) (lf 12416639145) (lf 12416639145)) (node (lf 778271) (lf 1044942872669356044) (lf 778271) (lf 778271)) (node (lf 3522881) (lf 846773498377797674) (lf 3522881) (lf 3522881))) (node (node (lf 8412490009117514285188) (lf 8265042151815214858270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 950367285460631602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 8707655917696434176020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506559) (lf 1153055656837546032) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9597689991) (lf 1080971125838446656) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 113258154016814) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 8707655911099364409352) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 129757942218856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113810124972175) (lf 79173293391888) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691405331) (lf 927847084810944576) (lf 3691405331) (lf 3691405331)) (node (lf 5973385289) (lf 140748494503948) (lf 5973385289) (lf 5973385289)) (node (lf 141303352131776) (lf 1153035864822644772) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10330573028832560971784) (lf 7600977376260437671960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358263) (lf 14161362986) (lf 8523358263) (lf 8523358263)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581)) (node (lf 3408207) (lf 8707691958588081111082) (lf 3408207) (lf 3408207))) (node (node (lf 31338833174565) (lf 819747494782418984) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 1062972119954849848) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 8707908119275567382548) (lf 15638012073) (lf 15638012073)) (node (lf 927848735823216664) (lf 9002947954557074407474) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 79791760605869320014209030) (lf 123158389325908) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 7600923349557583544374) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 1153029265873731592) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 1153012775078117412) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 8855446040869469945872) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204069) (lf 927853681880711244) (lf 7852204069) (lf 7852204069)) (node (lf 1007691) (lf 1062942977795899404) (lf 1007691) (lf 1007691)) (node (lf 3457297) (lf 8560081975002093977638) (lf 3457297) (lf 3457297))) (node (node (lf 10671579283) (lf 8264898036627138740254) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 1004400584444756004) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 1153049057485979662) (lf 7852597349) (lf 7852597349)) (node (lf 3440993) (lf 1153051258388316202) (lf 3440993) (lf 3440993))) (node (node (lf 57727649128457) (lf 7600923341861002149928) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 140753327775852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 129753513033766) (lf 7584194637) (lf 7584194637)) (node (lf 107212987940894) (lf 8781587028970692018232) (lf 107212987940894) (lf 107212987940894))))) (node (node (node (node (lf 1597573) (lf 112163272884270) (lf 1099008064067895404) (lf 1597573)) (node (lf 8560081976655523119240) (lf 94566456082476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 101164197019656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 134152230699056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7379454317793767399558) (lf 7084261372214724771856) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695688721) (lf 105561572507706) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728659) (lf 1044916484389896204) (lf 1728659) (lf 1728659)) (node (lf 17248985321) (lf 9002803831672416895012) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013707411) (lf 918817891967942680) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1004403881100640264) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321749) (lf 882806686598234124) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 8560226090190170095654) (lf 3195179) (lf 3195179))) (node (node (lf 417827) (lf 86867056214046) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 950360688256548912) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 6567806583544469602324) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 140750106263600) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 112163272884282) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 112155286781998) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 8560036922513145774088) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488242360368) (lf 13960183888) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887797121270329483274) (lf 1080943082922688528) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 132504104607917) (lf 7527172407557188288576) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 2097164) (lf 1777815) (lf 1777815)) (node (lf 1007675) (lf 1153022670682914852) (lf 1007675) (lf 1007675))) (node (node (lf 10268893319) (lf 7379562404179991855128) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 134154579509260) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1098992666072973324) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 1153018273038991402) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 918821193858514974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1062965522482430002) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960348811304) (lf 7674647256766074994708) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 878301992559493136) (lf 8707691962986127622194) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 10134610055) (lf 109964249694280) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 1080987063388209198) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 7231925392399170682888) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 130857722298476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600770206283894702214) (lf 864770301748576272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100067571941522) (lf 8855446067257749012544) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973286937) (lf 103365233393676) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 1153051257985663012) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 8855364980474223640600) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873583) (lf 1728700) (lf 3959873583) (lf 3959873583)) (node (lf 1876131) (lf 17181032462) (lf 1876131) (lf 1876131)) (node (lf 3211601) (lf 936852087995236394) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663433) (lf 1008898681950552104) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 134154580099188) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 96768029491236) (lf 7449960491) (lf 7449960491)) (node (lf 878294296917508126) (lf 9003056040948131495986) (lf 878294296917508126) (lf 878294296917508126)))) (node (node (node (lf 110510650499207) (lf 1080987068958376032) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719375) (lf 864791192469504054) (lf 3288719375) (lf 3288719375)) (node (lf 132505178579089) (lf 1153049057083326472) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 846770199440212004) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 711652307095502872) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 113258154065998) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 828759092217905164) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 1153018272770555942) (lf 3424537) (lf 3424537))) (node (node (lf 12617728148) (lf 774706005782396958) (lf 12617728148) (lf 12617728148)) (node (lf 141300197695665) (lf 1004417077119418404) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 96766955749396) (lf 7315693605) (lf 7315693605)) (node (lf 3539297) (lf 7231925414389403238448) (lf 3539297) (lf 3539297))) (node (node (lf 92919941079177) (lf 864783495888109608) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 666607512983797768) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 97867943788586) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 918841537642201128) (lf 8781695115361749106744) (lf 918841537642201128) (lf 918841537642201128))))) (node (node (node (node (lf 1597575) (lf 13087260718) (lf 1153052359644790852) (lf 1597575)) (node (lf 32438747504683) (lf 94563637608492) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 129751499767816) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957436268750) (lf 107764085456946) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2885804043) (lf 7084306408210998558736) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 1080973869248479290) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632852) (lf 11006148620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443449529) (lf 7231925407792333471780) (lf 16443449529) (lf 16443449529))) (node (node (lf 1220629) (lf 819738698957897752) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 140751649439752) (lf 3825655833) (lf 3825655833)) (node (lf 761941) (lf 140749836845068) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 9003056034351061729318) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 7379562407478526738462) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1044951123838697520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 8707628896098669903892) (lf 15638257831) (lf 15638257831)) (node (lf 3375485) (lf 1153035865627951152) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074084997) (lf 10939777082) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 918839882200645678) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 6567806576947399835656) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 16376103028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 25840603766799) (lf 7527091316375616405520) (lf 25840603766799) (lf 25840603766799)) (node (lf 132503030800529) (lf 8855337980866691924032) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 801730896981164044) (lf 1827015) (lf 1827015)) (node (lf 208915397509228) (lf 1098981674178215972) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12282224791) (lf 8265006119719660945432) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 950350790772703252) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 140753058463756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408201) (lf 8560090984400371990570) (lf 3408201) (lf 3408201))) (node (node (lf 127005875298439) (lf 1080950779504394270) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 140751649783858) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 846777894947979284) (lf 15638257865) (lf 15638257865)) (node (lf 1008913528579162128) (lf 1098981675117740082) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 13356032135) (lf 109964250038344) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 918834384642457654) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595533) (lf 1153019370268934152) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419117745) (lf 6272640672762163413028) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 927828394254614662) (lf 900799098767605776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089971177395601554) (lf 8855355999663247949896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777865) (lf 1098969576328445964) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 6567806593440074252326) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 1008889887871205400) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523309103) (lf 15839420524) (lf 8523309103) (lf 8523309103)) (node (lf 1990891) (lf 846770197963816974) (lf 1990891) (lf 1990891)) (node (lf 3490133) (lf 140750106214442) (lf 3490133) (lf 3490133))) (node (node (lf 31339370061861) (lf 7084369471799921393704) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443753096) (lf 140751649931332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 114360215797796) (lf 15906726059) (lf 15906726059)) (node (lf 107212987383838) (lf 1153052358436831282) (lf 107212987383838) (lf 107212987383838)))) (node (node (node (lf 84122371432581) (lf 5829855753602429288464) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841409253391) (lf 918834387998048310) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353681) (lf 9529573388) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800691) (lf 8707628904894762926116) (lf 8523800691) (lf 8523800691))) (node (node (lf 114908697059465) (lf 711652309645639704) (lf 114908697059465) (lf 114908697059465)) (node (lf 3691405351) (lf 131949851967572) (lf 3691405351) (lf 3691405351)) (node (lf 1810587) (lf 1062946276330831884) (lf 1810587) (lf 1810587)) (node (lf 3522847) (lf 8781451911086266007590) (lf 3522847) (lf 3522847))) (node (node (lf 120958896783508) (lf 86867056115742) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620096901296) (lf 1062972118612672548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 127553281785876) (lf 16443580645) (lf 16443580645)) (node (lf 3309923) (lf 9002812845468741419056) (lf 3309923) (lf 3309923))) (node (node (lf 128104447402121) (lf 8855355982071061905448) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 828737101985054728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 127554758180906) (lf 132507057627309) (lf 132507057627309)) (node (lf 918841537910636588) (lf 1153051259327840312) (lf 918841537910636588) (lf 918841537910636588)))))) (node (node (node (node (node (lf 90119) (lf 100066497314862) (lf 1062957276816310340) (lf 90119)) (node (lf 128105521160357) (lf 1080956278002286632) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132676) (lf 1152999579059339272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 101166881374256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110511187435657) (lf 7526956208386795044880) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 1080963974583681078) (lf 61026049777679) (lf 61026049777679)) (node (lf 8855446076609906933904) (lf 738671705165299724) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023607) (lf 6789194542823244169252) (lf 2023607) (lf 2023607))) (node (node (lf 936845489248256136) (lf 6715371531134182948888) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669479) (lf 950349690455752712) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 936846584397053964) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 8707691956389057855526) (lf 3326245) (lf 3326245))) (node (node (lf 122056462254230) (lf 7084369466302363254814) (lf 122056462254230) (lf 122056462254230)) (node (lf 1630403) (lf 140752454975524) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901)) (node (lf 3342697) (lf 9002839867066505691184) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 107214598209590) (lf 9003083092232709718120) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1008900882987483180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 6789140484234552836104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 12617973816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 756683910691487760) (lf 13624500363) (lf 13624500363)) (node (lf 91880723694654925561987088) (lf 1080977167783411770) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 581655) (lf 1540108) (lf 581655) (lf 581655)) (node (lf 1153056760913527000) (lf 1153019372147982372) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 3825541145) (lf 122606552645644) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 130854501072908) (lf 794719) (lf 794719)) (node (lf 3375425) (lf 1153055656166457382) (lf 3375425) (lf 3375425))) (node (node (lf 125905692598437) (lf 8855301933377975222302) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 950360688390766642) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243913) (lf 846773496901402644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359103) (lf 1153051258790969392) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006706695) (lf 927848738507571264) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 105561572507694) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388905489) (lf 6789194527430081380360) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363505) (lf 129756331606096) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113809185431691) (lf 79170474819600) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863632) (lf 927847081992372288) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 1062939679260966924) (lf 2023575) (lf 2023575)) (node (lf 17248952545) (lf 8560226089090658467876) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573011789929414664) (lf 8265042148516679974936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523358267) (lf 1044951121959649300) (lf 8523358267) (lf 8523358267)) (node (lf 843877) (lf 8707529813608332689422) (lf 843877) (lf 843877)) (node (lf 3391821) (lf 7231952432688632627242) (lf 3391821) (lf 3391821))) (node (node (lf 1035927981061849222) (lf 774711497971826728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 1044951124375568440) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 1098981673104474132) (lf 128108474212521) (lf 128108474212521)) (node (lf 878307490654584856) (lf 1153029268692303922) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 40134926082057) (lf 113262784577614) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 100064014319670) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132506252353743) (lf 936852085713534984) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 7674593222366639472676) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 8265069165716397735952) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852154917) (lf 1080973870188331080) (lf 7852154917) (lf 7852154917)) (node (lf 761883) (lf 103365501861900) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 756691602709479454) (lf 1302683) (lf 1302683)) (node (lf 8523210783) (lf 950356289404665892) (lf 8523210783) (lf 8523210783)) (node (lf 8929278100447367282850) (lf 1044938477173276686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 9003056036550084984874) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 92364614352936) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 140753059438696) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 93469628776486) (lf 15772246187) (lf 15772246187)) (node (lf 1008913529518686238) (lf 8707746009480191049784) (lf 1008913529518686238) (lf 1008913529518686238))))) (node (node (node (node (lf 1138821) (lf 105564055535662) (lf 1062963873886077008) (lf 1138821)) (node (lf 128105521160329) (lf 927836086473179180) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464516) (lf 8707529810309797806088) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856897103) (lf 127555160834096) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7379382255801213173892) (lf 711647909048991760) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695688745) (lf 105558753935418) (lf 62125695688745) (lf 62125695688745)) (node (lf 679955) (lf 828743699054886924) (lf 679955) (lf 679955)) (node (lf 16577896681) (lf 8560081973902582349860) (lf 16577896681) (lf 16577896681))) (node (node (lf 3422724115) (lf 819738698689396760) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277846) (lf 950357387037261832) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1663131) (lf 1098976173398310924) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 140750106181670) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 900806791725006878) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1044957720237375526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9002749779680795328532) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 1044938479454978096) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 105564055535674) (lf 1153055660998295662) (lf 2483101701)) (node (lf 1053936882281627786) (lf 1008906378532012078) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 134152767569976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887652990688889487364) (lf 864770297587679248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390276241) (lf 1080987063388209210) (lf 97318390276241) (lf 97318390276241)) (node (lf 1827033) (lf 15838576652) (lf 1827033) (lf 1827033)) (node (lf 1153056760108089528) (lf 8707691955289546227748) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 3691192343) (lf 1008889885857628184) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 116011630624780) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 1071964470836232204) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 7231916403891613597738) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 8855337962174994251806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 1004417078058942514) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040680) (lf 9002803822876323872788) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 13086703651) (lf 846777896961245234) (lf 13086703651) (lf 13086703651)))) (node (node (node (lf 10134560903) (lf 105564056043584) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511147) (lf 123151745450030) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 8781442887394336833544) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 130857453863016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113810124955787) (lf 7600923328666862616592) (lf 113810124955787) (lf 113810124955787)) (node (lf 7717969971) (lf 1008911876090396736) (lf 7717969971) (lf 7717969971)) (node (lf 5973385241) (lf 792724797103849484) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 8781695104366632828964) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 8265060162915189489688) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362461215) (lf 14161412144) (lf 4362461215) (lf 4362461215)) (node (lf 1925349) (lf 12617629710) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 9002839863767970807850) (lf 3457359) (lf 3457359))) (node (node (lf 22542605918217) (lf 92362869424168) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1098994319904112696) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 9003074038853966594068) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 107212584943640) (lf 1153035865762168882) (lf 107212584943640) (lf 107212584943640)))) (node (node (node (lf 79791760605869320014209028) (lf 131954482479188) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026184060971) (lf 864791189650931766) (lf 61026184060971) (lf 61026184060971)) (node (lf 132505178579145) (lf 8560226073697495678984) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 6494019616045590200356) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 1008885489824694288) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852204053) (lf 112158642438220) (lf 7852204053) (lf 7852204053)) (node (lf 614427) (lf 1098971775351734284) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 8707655927592038826022) (lf 3522833) (lf 3522833))) (node (node (lf 10671579275) (lf 756691607272882206) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171377) (lf 950360687451242532) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 1153051256509267982) (lf 7047258181) (lf 7047258181)) (node (lf 3473761) (lf 1153055656434892842) (lf 3473761) (lf 3473761))) (node (node (lf 57728185999369) (lf 864783493069537320) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 140753462091886) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 130853024677926) (lf 7584194605) (lf 7584194605)) (node (lf 107213658374184) (lf 9002947957855609290808) (lf 107213658374184) (lf 107213658374184))))) (node (node (node (node (lf 1138823) (lf 13086916654) (lf 140753327587436) (lf 1138823)) (node (lf 8560118005452542083208) (lf 819749695819005996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 12617580552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 17181311024) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7379454317793767399556) (lf 8264852992934283558928) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055115281) (lf 927851479636181050) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 1062930883167813644) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 1153018272636338212) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013723795) (lf 83568521232408) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1044951121154342920) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1044936275599491084) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 8781587019075087368230) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 1008893184392511518) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 1004403883784994864) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 6789167512429386874900) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 8560172052492199690288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 13086916666) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 5637619758) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 8781397851398063046664) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 15570796648) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9887797121270128132100) (lf 79173293293584) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030833297) (lf 7600959383852160712768) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 747687700647411724) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 936852087592583204) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282175639) (lf 7527136356769936703512) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 17181597708) (lf 12416524441) (lf 12416524441)) (node (lf 12986944728738600517712) (lf 140751447654412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293509) (lf 6789203553321033809962) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120682653817520134) (lf 8265069173412979130398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1062972119552196658) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960214593576) (lf 8707664924895688933396) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 107212047859728) (lf 9002839868166017318962) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 11208351879) (lf 1008916280780783688) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 123153758814254) (lf 130304812884139) (lf 130304812884139)) (node (lf 101553901283135817486237712) (lf 8560090965708674318344) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314385) (lf 134156257230956) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 927820697673220230) (lf 7527172381168909221904) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133053122240674) (lf 1008911878103760960) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101272265) (lf 882796790993436684) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 9003083054849314373668) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 927825094578389016) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959873567) (lf 1827004) (lf 3959873567) (lf 3959873567)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351)) (node (lf 3391829) (lf 1044938479052324906) (lf 3391829) (lf 3391829))) (node (node (lf 57727649128487) (lf 1080956277062221864) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 950373883738456132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 97867541135396) (lf 16040960235) (lf 16040960235)) (node (lf 107212987285534) (lf 1153049059901898802) (lf 107212987285534) (lf 107212987285534)))) (node (node (node (lf 92919001325703) (lf 123158389571680) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449485359) (lf 7527172402059630149686) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353737) (lf 1153051256106614792) (lf 132506252353737) (lf 132506252353737)) (node (lf 958549) (lf 7231889378995314442276) (lf 958549) (lf 958549))) (node (node (lf 10035389090457605750792) (lf 6715326495137909162008) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825655859) (lf 8855446074954330406990) (lf 3825655859) (lf 3825655859)) (node (lf 1810643) (lf 103365904564236) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 846774597621006374) (lf 3522841) (lf 3522841))) (node (node (lf 14765211796) (lf 86865311285278) (lf 14765211796) (lf 14765211796)) (node (lf 106115490054320) (lf 1044951123033391140) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852564517) (lf 97866467393556) (lf 7852564517) (lf 7852564517)) (node (lf 3162467) (lf 8560090987698906873904) (lf 3162467) (lf 3162467))) (node (node (lf 128104447402149) (lf 7527172394363048755240) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 9126903816) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 101166478721066) (lf 132507057873069) (lf 132507057873069)) (node (lf 107213659029544) (lf 9003056044246666379320) (lf 107213659029544) (lf 107213659029544))))) (node (node (node (node (lf 1204363) (lf 100066497347638) (lf 9003056057440805912656) (lf 1204363)) (node (lf 25841543503883) (lf 1008900880973905964) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405666967695) (lf 130851011411976) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436235982) (lf 114361155321906) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10403045515) (lf 7379454313390888255504) (lf 10403045515) (lf 10403045515)) (node (lf 35737416572945) (lf 109959619084346) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 11140382732) (lf 729159) (lf 729159)) (node (lf 17248887001) (lf 7674647265562168016932) (lf 17248887001) (lf 17248887001))) (node (node (lf 46730922074131) (lf 7084369463003828371480) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 140752454746120) (lf 35737953558553) (lf 35737953558553)) (node (lf 761933) (lf 107764756545548) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 1153049059096592422) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 7527136360068471586846) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1044957720908464176) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9002776801278559600660) (lf 16040911047) (lf 16040911047)) (node (lf 3391869) (lf 8707908134668730171440) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221568645) (lf 13087260730) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 927847081589604398) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 6789167505832317108232) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107185) (lf 2097340) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43432789811215) (lf 8264961079325340647440) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607889) (lf 900825487046672448) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 828752495148040204) (lf 2023647) (lf 2023647)) (node (lf 208915397509212) (lf 140750106165284) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12282159239) (lf 8855301930079440338968) (lf 12282159239) (lf 12282159239)) (node (lf 12886450348) (lf 950356288330924052) (lf 12886450348) (lf 12886450348)) (node (lf 1585320401457315920) (lf 1099008059235991564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424585) (lf 8707664936990316838954) (lf 3424585) (lf 3424585))) (node (node (lf 819747502366670982) (lf 86869874999326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614661) (lf 140752455090226) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257833) (lf 8707691946493453205524) (lf 15638257833) (lf 15638257833)) (node (lf 1080971122617221136) (lf 140750106279986) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 1122313) (lf 1008918479804039244) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 927841584031416374) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858316945) (lf 8560117987306438590472) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107210014896) (lf 6494001601647080685604) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187857) (lf 7600977371862391160848) (lf 1187857) (lf 1187857)) (node (lf 3825623077) (lf 918844283602698312) (lf 3825623077) (lf 3825623077)) (node (lf 14564270233) (lf 140748628738060) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 6789167522324991524902) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 1080947481909264408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523309087) (lf 15839518828) (lf 8523309087) (lf 8523309087)) (node (lf 1925315) (lf 8560054940210190172174) (lf 1925315) (lf 1925315)) (node (lf 3539285) (lf 8560172049193664806954) (lf 3539285) (lf 3539285))) (node (node (lf 26940786647049) (lf 7527091329569755938856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1062965524495695952) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 127554355527716) (lf 16846282987) (lf 16846282987)) (node (lf 878307491057238046) (lf 1153055656971763762) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 92918464454789) (lf 684626311284719632) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810471) (lf 1008906378532257846) (lf 61026049810471) (lf 61026049810471)) (node (lf 8855446076609906966728) (lf 801718802353078284) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7986896951) (lf 8781415881189735350308) (lf 7986896951) (lf 7986896951))) (node (node (lf 114910844559503) (lf 8264852997332330070040) (lf 114910844559503) (lf 114910844559503)) (node (lf 101717107957927) (lf 1080987064327864416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1098975073886666764) (lf 1827027) (lf 1827027)) (node (lf 3178789) (lf 1153019372282200102) (lf 3178789) (lf 3178789))) (node (node (lf 14765490324) (lf 1008893184392413214) (lf 14765490324) (lf 14765490324)) (node (lf 1597507) (lf 1071972720797663268) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 129752305074196) (lf 15638241477) (lf 15638241477)) (node (lf 3342691) (lf 1153019372953288752) (lf 3342691) (lf 3342691))) (node (node (lf 101716705222821) (lf 918826691416653864) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306155323595) (lf 103363219914760) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152652) (lf 129753781469226) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 107213927120940) (lf 1153052358839484472) (lf 107213927120940) (lf 107213927120940)))))) (node (node (node (node (node (lf 548871) (lf 107214597963822) (lf 1071964476071067716) (lf 548871)) (node (lf 128104447385737) (lf 864785690750468140) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769924) (lf 6272559592575707807752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994217999302828) (lf 12617908272) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 110512261177481) (lf 8264825971336519286800) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 900825483422728250) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 765693303332175884) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577880247) (lf 846773497975144484) (lf 16577880247) (lf 16577880247))) (node (node (lf 114361021636750) (lf 756688304174596120) (lf 114361021636750) (lf 114361021636750)) (node (lf 135801968418983) (lf 1004392885984198664) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1044932977064558604) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 1153022670817132582) (lf 3162407) (lf 3162407))) (node (node (lf 122056462254222) (lf 819741999237611550) (lf 122056462254222) (lf 122056462254222)) (node (lf 1663171) (lf 1004399485067329574) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 6789140490831622602772) (lf 16443547845) (lf 16443547845)) (node (lf 3309933) (lf 1153022671488221232) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7158066364012550996100) (lf 1008913531129298998) (lf 1153052362060709992) (lf 7158066364012550996100)) (node (lf 129204227498123) (lf 100059450884142) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125265038) (lf 846766899026231304) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 107764488110136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 909820593553129611) (lf 774698303832293392) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 91882494649641645491191848) (lf 113258154016826) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 974871) (lf 13153894412) (lf 974871) (lf 974871)) (node (lf 1153056760913526968) (lf 846777896021721124) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 83572884127876) (lf 819738703521300504) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526455) (lf 116010422517772) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 134153036005388) (lf 778319) (lf 778319)) (node (lf 3408193) (lf 6567833617236861780010) (lf 3408193) (lf 3408193))) (node (node (lf 774711505958748292) (lf 864777998329970718) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 1004403883919212594) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 7231916391796985692180) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 9003083061446384140336) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 107215269298240) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 109959619084334) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 7674638242969750470664) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 134154378182736) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87420906365063) (lf 1008885487811117072) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564830864) (lf 8265069192104676802624) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798002143725928598) (lf 1071946878649925644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248952513) (lf 8781587017975575740452) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573028832560988180) (lf 8855337958876459368472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362526767) (lf 1044957719029415956) (lf 4362526767) (lf 4362526767)) (node (lf 876645) (lf 91268994875406) (lf 876645) (lf 876645)) (node (lf 3457357) (lf 7674674290458467172394) (lf 3457357) (lf 3457357))) (node (node (lf 1384489) (lf 6715389554328785485864) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 1044957721445335096) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 8707745989688981749780) (lf 16175145161) (lf 16175145161)) (node (lf 900827138058944536) (lf 8560226096787239862322) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 79791760605864921497911300) (lf 1008919579315667022) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877965025444) (lf 7379562420672666271798) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 123709085573265) (lf 1044938476770623496) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 8560036937906308562980) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398543) (lf 8855364976076177129488) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852154901) (lf 8265069198701746569292) (lf 7852154901) (lf 7852154901)) (node (lf 778267) (lf 882798990016725004) (lf 778267) (lf 778267)) (node (lf 3293453) (lf 7231916401692590342182) (lf 3293453) (lf 3293453))) (node (node (lf 1269907) (lf 7084306415907579953182) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1004399484933111844) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1071960074937548814) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 1153049059365027882) (lf 3375457) (lf 3375457))) (node (node (lf 31339370061833) (lf 1008898681950650408) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 1099008065611399276) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 96768163708966) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 1080971123556745246) (lf 1153029269094957112) (lf 1080971123556745246) (lf 1080971123556745246))))) (node (node (node (node (lf 1204357) (lf 107215269134382) (lf 140751448539216) (lf 1204357)) (node (lf 6789194545579406164104) (lf 1008900880973807660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1062970472298815684) (lf 93467615510536) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826572574799) (lf 129754184122416) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454313395251101828) (lf 6715326490739862650896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622097) (lf 1008911876090232890) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728707) (lf 103364025286668) (lf 1728707) (lf 1728707)) (node (lf 17249001705) (lf 8707655926492527198244) (lf 17249001705) (lf 17249001705))) (node (node (lf 82814444134824463330082835) (lf 83566776401944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076626847213796245654) (lf 1004400582565707784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056347) (lf 140749434142732) (lf 2056347) (lf 2056347)) (node (lf 3326247) (lf 8560172046994641551398) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 918821190502924318) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1098994318696153126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1153011674492731412) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1062952877964492848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 107215269134394) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 100064014286894) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412365) (lf 6789149491433807593480) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 17181376568) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 79170474721296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833321) (lf 123153758814266) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 15972810764) (lf 1777863) (lf 1777863)) (node (lf 1153055660596461752) (lf 8781478931584518651940) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10268893331) (lf 1080947480969297944) (lf 10268893331) (lf 10268893331)) (node (lf 106115288604825) (lf 116012436029452) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 1098986069003108364) (lf 1827023) (lf 1827023)) (node (lf 3178821) (lf 8707655929791062081578) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 900806795349000222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1044951123972915250) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 1153018271562596372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 878288798419763216) (lf 7674674294856513683506) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 11208302727) (lf 107215269642304) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 131948912214062) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 9002803816279254106120) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347153) (lf 134155988795496) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 113810124955783) (lf 8265006115321614434320) (lf 113810124955783) (lf 113810124955783)) (node (lf 7718002739) (lf 1080969471202066496) (lf 7718002739) (lf 7718002739)) (node (lf 6510288969) (lf 801731996492808204) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 1153049058962374692) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 8855355973274968883224) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358255) (lf 14966718512) (lf 8523358255) (lf 8523358255)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (node (lf 3490127) (lf 1153022671085568042) (lf 3490127) (lf 3490127))) (node (node (lf 57727112241189) (lf 864783491727212584) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1099000916973879352) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1153055654958497812) (lf 7449976939) (lf 7449976939)) (node (lf 1008913529116033048) (lf 8707908135768241799218) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 84122371432583) (lf 10939777108) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189316623) (lf 8265006136212335362102) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724066449) (lf 1153035862943596552) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 6567806592340562624548) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 1080943083862753296) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852040213) (lf 8855446073854818779212) (lf 7852040213) (lf 7852040213)) (node (lf 1007643) (lf 140748897206284) (lf 1007643) (lf 1007643)) (node (lf 3358995) (lf 8781442903887011250214) (lf 3358995) (lf 3358995))) (node (node (lf 12684845205) (lf 774706002963824670) (lf 12684845205) (lf 12684845205)) (node (lf 141300197728441) (lf 1004403882979688484) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149)) (node (lf 3490145) (lf 6789203556619568693296) (lf 3490145) (lf 3490145))) (node (node (lf 97318121824421) (lf 8265006128515753967656) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 140753864646772) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 17181229094) (lf 62129722466349) (lf 62129722466349)) (node (lf 819747502097350696) (lf 1153035866164822072) (lf 819747502097350696) (lf 819747502097350696))))) (node (node (node (node (lf 1204359) (lf 123158389325870) (lf 140753461805166) (lf 1204359)) (node (lf 8560118009301034123400) (lf 8264961094718503436332) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465358) (lf 107761266884616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268774) (lf 101167015591986) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1006739467) (lf 711647914417700880) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 109956800512058) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 1098959680723648524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443580633) (lf 6789203550022498926628) (lf 16443580633) (lf 16443580633))) (node (node (lf 12013756563) (lf 1008889885857529880) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 1044957718224109576) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 1062950674377408524) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 9002947947960004640806) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 1080950779504181278) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 950367285326413872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 7231889370199221420052) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 8707746005082144538672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 123158389325882) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 123151745237038) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1153012773199069192) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 15839232108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797121270329483268) (lf 819734300911386640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751733905) (lf 900825484228100160) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023635) (lf 765702099425329164) (lf 2023635) (lf 2023635)) (node (lf 16846307562) (lf 1044938478649671716) (lf 16846307562) (lf 16846307562))) (node (node (lf 10671546515) (lf 7600923333064909127704) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 14966439950) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944728738600517712) (lf 1071984262045827084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342661) (lf 846774597889441834) (lf 3342661) (lf 3342661))) (node (node (lf 100616656707719) (lf 8855364983772758523934) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135164195684672269221896) (lf 1098994319501459506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 9002812830075578630164) (lf 16175145191) (lf 16175145191)) (node (lf 878307490117713936) (lf 1153022671622438962) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13355835527) (lf 1080973874818842696) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 131949851967534) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 8707664918298619166728) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419314353) (lf 17181802604) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 927828394321764490) (lf 8265042144118633463824) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089971177395601554) (lf 1080969472141819968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843417) (lf 1044926379994693644) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 1153052357497307172) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 83571340115992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523309111) (lf 14161576004) (lf 8523309111) (lf 8523309111)) (node (lf 1990887) (lf 846767998940528654) (lf 1990887) (lf 1990887)) (node (lf 3424597) (lf 1062952877561839658) (lf 3424597) (lf 3424597))) (node (node (lf 57728185999399) (lf 92367432826920) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 1062965523690389572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 101166076067876) (lf 16846266603) (lf 16846266603)) (node (lf 819744752982736926) (lf 9003074055346641010738) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 110511187370119) (lf 131952335110256) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060943) (lf 900819989488533558) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085524113) (lf 1153052355618258952) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443654372) (lf 7674611236765148987428) (lf 16443654372) (lf 16443654372))) (node (node (lf 10035389090457605734408) (lf 711652307900809240) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 1080977168723214414) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 882802288551657484) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 7674647266661679644710) (lf 3359007) (lf 3359007))) (node (node (lf 120958896783508) (lf 864777994169073694) (lf 120958896783508) (lf 120958896783508)) (node (lf 140750441906352) (lf 1044957720103157796) (lf 140750441906352) (lf 140750441906352)) (node (lf 6778560549) (lf 101165002326036) (lf 6778560549) (lf 6778560549)) (node (lf 3195235) (lf 8707664940288851722288) (lf 3195235) (lf 3195235))) (node (node (lf 101716168335497) (lf 8265042157312772997160) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 792708304429219848) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 12617859114) (lf 130307900154029) (lf 130307900154029)) (node (lf 107213926809644) (lf 1153049060304551992) (lf 107213926809644) (lf 107213926809644))))) (node (node (node (node (lf 1335435) (lf 107214597996598) (lf 1153052360450097232) (lf 1335435)) (node (lf 58827026571307) (lf 94566456180780) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532717199) (lf 17180983304) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 129754318340146) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476787339) (lf 7527028265980833103888) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 112155823800378) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 11408850956) (lf 974937) (lf 974937)) (node (lf 17248886969) (lf 8707664933691781955620) (lf 17248886969) (lf 17248886969))) (node (node (lf 5704425491) (lf 7379517368183718068248) (lf 5704425491) (lf 5704425491)) (node (lf 31339772715033) (lf 116008409006092) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 114361826410508) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 1153051258119880742) (lf 3326257) (lf 3326257))) (node (node (lf 3020234789) (lf 7600923336363444011038) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 1071979318672736304) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1153014973027663892) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 9003056039848619868208) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 900827140743299136) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 105558753935406) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 846770197561163784) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 129755526299716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43433863553039) (lf 819734305474789392) (lf 43433863553039) (lf 43433863553039)) (node (lf 864788446778294416) (lf 7600977398250670227520) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826967) (lf 103365099159564) (lf 1826967) (lf 1826967)) (node (lf 208915397443676) (lf 8781532974780047196196) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1253401) (lf 864774699795087384) (lf 1253401) (lf 1253401)) (node (lf 4362559543) (lf 950360686377500692) (lf 4362559543) (lf 4362559543)) (node (lf 1013431976714764496) (lf 140753326931980) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490121) (lf 9002812842170206535722) (lf 3490121) (lf 3490121))) (node (node (lf 1035927981128999074) (lf 8855446048566051340318) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147973) (lf 116011094704184) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 9002839851673342902292) (lf 128108608430249) (lf 128108608430249)) (node (lf 107212048416784) (lf 7674728338052042227762) (lf 107212048416784) (lf 107212048416784)))) (node (node (node (lf 22541666230281) (lf 1080976073842098252) (lf 22541666230281) (lf 22541666230281)) (node (lf 846773498580123812) (lf 100061195747382) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573321) (lf 8707691939896383438856) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 6789149506826970382372) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9346855575561) (lf 8265060158517142978576) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825623061) (lf 109959619182664) (lf 3825623061) (lf 3825623061)) (node (lf 1777817) (lf 792726996127137804) (lf 1777817) (lf 1777817)) (node (lf 3293449) (lf 8560054953404329705510) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667656) (lf 6346436652957855711262) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3691372575) (lf 16376389748) (lf 3691372575) (lf 3691372575)) (node (lf 1925283) (lf 846773496498749454) (lf 1925283) (lf 1925283)) (node (lf 3473751) (lf 8707746001783609655338) (lf 3473751) (lf 3473751))) (node (node (lf 57727649128485) (lf 8264961092519480180776) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 1099005866588143720) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 129753378816036) (lf 16040943819) (lf 16040943819)) (node (lf 900827138461597726) (lf 1062952878501363768) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 92919001325701) (lf 6715299469142098378768) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154468879) (lf 1080963973643927606) (lf 3154468879) (lf 3154468879)) (node (lf 8265082710607389065360) (lf 103363622584332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800631) (lf 9002776810074652622884) (lf 8523800631) (lf 8523800631))) (node (node (lf 114910844559497) (lf 8855148807692109463576) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 950340894362599432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 140749299908620) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 846777896155938854) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1080950779504082974) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1098994318561935396) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445)) (node (lf 3178857) (lf 846777896827027504) (lf 3178857) (lf 3178857))) (node (node (lf 97318121808009) (lf 92367433138216) (lf 97318121808009) (lf 97318121808009)) (node (lf 121510062301381) (lf 1098953083653816328) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152620) (lf 134151828045866) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 1008913530458210348) (lf 1153055657374416952) (lf 1008913530458210348) (lf 1008913530458210348)))))))
set_option maxRecDepth 524288 in
private def p22393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7060cb81c0837f065c0df41bd832e06f21f5c38707d50e561c18394872f0e0c1cb44238a5e108a2a1c52d0a850eae1c283aa84630664118422b833208aa116c199045910962978424884314bc21044278a5e109a214c52f08510b660cd82d885af066c16b42d383360b4a16ac19b05a940c60cd903082c304d40b041898a6206220c2c5310309061e2988186a2231354888422f833208ba839c24b20e541162989044a24b00f4203512389b6171c355418b8a62062a81ec531207944860908146a23f148c0ba511d82ca05d288dc18109da105288cc3a308c60f6288bc017024d40de0968a2189a214940a490f1206d28661f1840a940f28845038a18a22b14bc1d184c6a2270bb41778ea6830714c40c151118a5a147c235853ea21f14b426d86c508ea150a886c72d0f45031e09a815c8187030c06380268a73149429c4795886a1b4a39ec7950e79442e87881429ee30b247b8462f8d0a0cb435643dd8c5e104c2f483dca1d714c41d1846321d512662448498940f0d6c50346d3873e0ee2004c0090eca1b4a834c19920d144260958146a103017c0a4475b83da30aa396c7710eb503de07b86ed8e5a1bb23a4c7a70e91052e0cc90808287052c2508142a20f1dcc882c72b06d50e461c884088f1b1e3c3c651038966440626286a886170f8c28843098612131418550ffa0aa05d286cc6b30ea92726244838b092d271e298813120791cae396872a8e9b1e3c3a649c580c205224afc9c9138e257c1b289c4938f272486c89c721bb059486e4535899e113429a50fd8a2619d486350d18a5a135c86850fb88d2109a87cc061028943de267844f0a6d1bee39686faa1eb389471d82eb1bb143ce28f84710a7d43c63b586f38f2a1bca877c6830d021592876c41d0c3143ae0658422a1d319d486250e78a4611741f18406a1cb15e42ff43dd87ba10323b7c7710edd025608982d28127024c0058094a1c70b247de50e18d661af286fc4df02b54376298813b030942f626f90bca0b704e482d418382da030c0c150c1899a122486050db89b6171c35650cd8a5a135c86647a58f4e1e9286cc3611389435e19b86aca1ab0d9c19e50d3824a048c01350d18a421502867d04f0d791e763cf879ca18b1334244851302424312866c5210d9215023aac75b0ee21e8c35e473b8eaa1e7c39d50cb8d7a413c81f50c989be0ccc85f47578f2a1d5a863c4890992431624d90c38b6a40fa860c49b028e1bc63aa879f0de142fe098815aa09f413c3ce50bd826a056a85dc0bd01e9068601b81a08e0f019c38387970db542e62f08616a15b065c85c8305098e168485650b9832e06fc37bc6830ded31062ad855f188142de2c086048147028c28850b58bb608aa859c55b0bfd42c6262815ca0df066c837405380a6131a04dc09b04f60892857c4db0b961aaa856c05b038142ae04f822ca1531c4437e50a7833619b416b47358eca1cd2852c0dd0159428e0cd854f05ad42862cb8564a0af0dfc24a838e85b7066c00b82da8e2b15ec2e646f78b42131a357c04120ad1a9e35384b10d5d1b8e3cc86e28da31c5436886f6a13f156c30b46cd8d9a0022367c6cf001142762c285fea137163c31485aca067065481946f582921b6636c86f4a133142c20541ad832a15fc0d650978b0a42560ca81ac87370e0c1cd509380b6131a2cac5950b99424602a81c0a11f16240d4c195035141ae0ca906a8efb1e5c383470b832a010c2c581ac8da31b4438546d58a921b543be508d8bfa422e2eb85d90a2142260b88510a10f1c1c3cb8718a10b159401381bb0aca009c344813d062106be0ca85890cda06bc00782d68443026411b8220a1071c24389c7990e2541ce0f78195210606ac2a5854d20e5420e005800d0382155411650818bb608b283fc6510bfd41f60ca800d035d41ee0ca81ae8c0f065430350798706010c2c58396a0ef0e0c021858b073141d60ca857f03511c463cb8710a0e7070400a822c881f12cc1884409881e13dc20447878f0e1b9e3b286e68f271b94399c7930e65069e0ca81a6a0e30654021858b03551c063c98700845f1794052822ea0df044c836c66d05b141ae2c4866d05b2003c0d747798da21de42a450698bc208b2303c2d305aa003c2a781ae8c07180c2a68606a0cf096c2ff46f78322012413d81b281b31e9c37b40d781ae005406c4c4d833631060b382d89873011c2c881b284eb09d41358281189909d661c82751881027625684ab013a02842885065813e176c11850638a5a135423b853ea0b7031c82d50618cb60b1a82fc1d5039230a282ec52d09ae1b142a0505b82ca060a825c52f20952e662f08618972f2e645cb84c6a0b3178c11643db82da009a1eac3db095e0f5282bc3830b0e0e6a2efc1950b1606ba2eec5df0bba144282ac16702d2009a829c4dd02bd16d63b485b38f3e1d522a2c5b50a8a16ca828c16d014d413e3cf87688e9f0f9c21446d78dae1d3a826c52f07460f8c22b8422a0970e8c213504987c6101230ec5e10461186e30e85550c35058619684df02bd055e0b084b302ad411e051822e8ea71cc43cc8752a08b04dc0b5818aa0871304258904181120f5a178c2c905e140fe29284c90a2614e281ec165030940ee292845309a214f281cc5150a4a112481bc4d10a6940d62af854d206700fc0d7503182260b5a817c18d0341) (ReplayFast.packedGroup 6 0x332476882451d2548a674a8ccb048a3b4a913c3391c01489616e8de2a44717841154fb583b23972751c1ff034d36de6db8ea31eee08d474f4ea3847208f47414db79e7a3c9c1218e6e9b0b1614819494f929e36c475182ed1b0936c617582e91b6d253e7da8db105de3a5a444c58503512216442844908a6253a442c889088e2212910c417243f138429b521d8a2a14da90dc515088e14da6f6c0cf019a009a6a9c0e51aa518663c185ae87d715642ae861887b70f9c013426f8bb20faa0bec26f1bd9030e0b2817880fb482406192090312061c09c83da80e301f4038802682e705cc27d817ca43311bc085521789a214e290ac0cb020d484e2d792118e461c12907c52302ed483670c8d7905c637628a0c513228146968d2838ca41711e408550f782d643da904c1372079481e178849aa40b09041238daaa40716bc900c06723ff1b7c3c151fd883a120a8fdc3df082d430609090c0a27304e489c51f98bd647de35986bea37704848dd51f582ce0fac28844f189e21e8a860c51b21811d563aa849aa3e740847e682e51d9547c638086e4a3df13348f6c51b0cea43648ac51eb8be21afa38dc25f20ca099a178c71b05e147968f291ed23d63caa8f6c235048233928f5c23b19e9479674391e51ce547a611a82431ead479e11e8f8ea3cb08dc65f51178016445a8f1c03f23c3162483d51df86be0d4c1b08998a3bb003400e8126a38b47140a3459980820e6a2cbc5990b2e131a8edc5130935476622b8406a3af064411a81a0a39f473c71d51d58226049a8e9c38b093147463369030a377146c8dd51cf9c320b946ec47218a4605e238dc72d0e411c4e389871aa39b31ec60180e91a91472e229852aa3930224194813520a5471e02f8142a38b1bcc3b5903ea387136c2e383d0a37704b433a91baa383166c0e251bf801a023289fc4cb227d46f604f8026a13b176c84e51bb863643028dcc1210636051a8dbc3870a2146d63b986ed01e946ce2898536a36302ec07a51af8cea43822dfc5bf0b8a15928d6c793071913b605e84ed082d46ae2e586ac81e302f407851a98356002c0e051a783ba3e1a3cbc05f0f2d469639b8704a3471724353416d82da03340c551a18756131a8b7d16f0301467e1f2840ca33b04d40af519b874610821fdc4eb07f545e603a813322f146660428156a32f13140ad51958a1a102a8c9c5870731464626f85c9066a1ab28c7c513099211041c58790a31b03240135141a282126a8c5c3990b06102a8c4c055038945561cf9154a093116c82451878efe16b28c2c3352307020c0ab51818262060c82d90d2a2ff12bc261815ca2fb170c2b2517b87c610a28bcc4df066a05728bbc58b073545d60988188a2e713140af51718262057a8b7c4a5082945b63078419082e1294276c4ed030145ae1d18482a2d31e943a486b10c1e1b0c25184188ddf1754300467fa21a1ae2294c529025a19fc37787ab0d85459e290905ca2cb033c0c451638a4205e28b0c13b0311431e09090c722b1457e307861b1ca5456628d812122b14576285840ca2b71a1435651598cea126a8abc04b0119455605e877a8de31bc40a1515389d61b0a8a8c0390119453e04f90688bbb12941db441f8bba107c1f5514d8746108a6b4c613017e35a28a5c12d063605228a4c3e5080d451e1cf84148e7316b439c8780a28b16042ff454389ae1b142a150638a42418a8a1c4d721e516d62da8496a1ff148c87f5119810e136c2e59118a28316cc3b485388dab1b54152513f871612641fc913d8e8e1d623c8c4990b661da429b46d78dae1e4289dc52121fd44e609b8026a26f17ac318513589a214ea899c4d72263148429f511b8ade40ba87dc5370b6a126a87bc1370231432e004875ea18f1bc40a250b58256448236ac6d50e3d177e02185dea0cf1d9c29d505f87be104a81bc4c10d5530e602083968f4f0ff4288479f8d0a1aaa3ccc3a307a11e5e18f90368f1f04f43c2c051098d1d0e21885eb07f2104c3a4874287bb149c1ee477b8a4e446a3bbc51721951dd628990c68ee314bc87d45258a4a43da0d0c57703411d960cc90b48137063c04d47638bae419a3b0c1d320bd14f60ec8c3884430644110453b8a4a14f20d9c18f036506c60c781b0844b064411242238322088a1c6c37f07190e3e1bf838e882b149c20a449b8912126a24bc489092d14ae292853a830314ac0c046c38a521b0a20cc5270831104e2938412882f149c20b44f18ee213c2377c7710ddd1cfe3b8873e8e731e6439c46cf8f321b3a398c7990e611bfe3cc86fe8e8f1e3c3a346eb8f1e1baa3a2c79f0e891c5e3cf8716821f1e9c08747238e461e1239bc7230e6d0e863b283a08dbf1d9436f45498f2e1522366c7970d9915263ba85488ebf1dec2a447398eee1522278c76309e112a63af84a88ddf1d8425443a18e720e82087c6ef021d44be2c881b5831e06d229ac5250a6944b626885378a4a14da895c22b0ab608a4894c01d05b1449e0988184a1e714b4879462f89be18ba85ec32d217902560cd8094a15706648555091832e424282dc53120b541960cc9064a0db066c8364b998b3e2e6282cc19920b11d3e297874e8c3b066430e439987060e62338c4910ce1411e0cc90468233124c08c41ab832a06aa0e1c197038507160cb81c48453066411445418a5a150229fc52d0a7d)) (q (ReplayFast.packedGroup 6 0x257e1a4834314c91b5e93a89891331138e30984e30dae18c2271c61323f50a6614f829912bd0fee27183faa4db17ac35d524b82d205e27dccf5706723ee2921c385091e131a8fac01d092647d291ed23d1f42192c7d2523d8caa193c7ce4f5f9a860b946874f2d9e5a091411b8f5e9e5b3e5c11f8f2c823304bc08c51978962465a642cc95190a090c64451f98336065c1874f91896e124416c830e9b4b3e247c884951b4926261a1898891cb0f641e9857d8afa0e6a036c44b088e10c4472406b80d6000403647d9826a020c194815e8faf1f5c3ec8026a27701ec037913aa29b118c8a644d589aa117c29f51e788ce14fc25784b3084614340c551d38a32474a4c4c33f068a26225b1c19716c5430633a90c0a33314748fc50c7899a431a20fc4f7083d1dde33a8776a2b3176c94b5149a4f649b2880c237247931160f18c44a1f7144c87d50518bb6490a6d8c2ed2495123616e8db0874308d48f3410f891a043a1c0c38107413a8e1f3905097d300ec7514791813e08a2213c523229106862669158831b06340d0424f849e1d921edc4c90a261e421d4c427084a0ea41ed4bb58a6a11343b6878d0c69104e21a839f0825107e050841e8e870f7c28e87428d7b1af4407835310411af61a0833f100d17361aa8359100d0dee2b085590aa219dc26f837b2332460c35e815b0b9a131435546bd89be1b1c880437b80260e1c2ae8561091e0094010855105b21af4119822d20f60ccc26f86b70ffe18141bd92ab256614443fd8bb516f60b945f452b382e248b2955c16f2459200604185cc86f70e1c24782bd0d8e0dec354816f02e212f428847ff8aba154495485ff0ffb0e0c1c3852308e6101a3aac6750ea91af608d87ff10021ff43fc86b30cea1af2400c7ff0aba008411880130aa20cec40082b104be4254041810b0c9e17f4158833b0706148c87380c325551ffe2ae80210462004c2a887ff06760ac41bd825f065e42523ffd24f02361ff43fc87ff2563144c26490d98cea436424d46bd8a361af43d1872d0936132436487fe9003157401082b1067608c413147fb8ff617ac2f888008ff7217c2f687faa553148c95452a7870e15741c2855908ce4a9a880d10121bd4abe23792a0a55b1adc28852ab802615740108551003608c406d825f0202020c84a52a987060e1c20652a78c2e1082952c46f080d4a764a78dbf05ba3632619c617085130860ff81aa8ec3308494e87611cce077461952a387060e1426e83d69443017c51052a187060e1404284dd07a54a7e6798d170472338a94ecc2118923a340e68eeaa3870e0c1c291c2a537137c24783850d0a04d426352998666437a94bc24f0c014a566ba82e51add4a4e83d82ab21294a46421838b108d4a3e431885b071621c2946c0c507ce108a33fc51b0cfe126a89bc44b226d1e662308798a2fb16f48be46c185364a3235dc6bb09c61b02946c5ed0c61493e290924ea5172e745835079880241e28d4c59b03de15fc8d45285845208ac00692848bcf179c2b2453d831e14f2585c04f01152c1e5838b0aa51348442d65287833208b42ae8026a50b15340d55283a20e40fa5e5c3cf01212e565ca824517952e762cd81be83f715fc103803b0355070e0fd81c296ef0d144c74b17846e484a583cb07162e07745bb4b0783be2c1a585cb67161607945ce5281912e0d0c4654b37817a2cda0e1c59b009e070a93dc531171249ec1b2835b131549ee29889a706b22a4a583c1eb160d49a602a81bc971349a45c4527386ca2a4a5e3ca3d017a22b25c4c531171228e41a88974971314c41a1834513012e1e01c808e96c7166c9394b13978e2d8c5898b95039607845c34b63978e071c5b38b6f03a2079c5b1927b160d2c4e0e381c903b607745c4927b16252e1e0e38bc7170e49ec585527f809e070293ec04f037949ee02792798b36070293bd27712da0d7c4f0527786ca0d844b1527586a20d2c1a28982a4e349c438152738382006c2b252718dce02b2937c35d13e549b62988a3112ee0d745225259808e4962935c59f038149a6298834f069a0d044cc5267808e06d2932c0dd01ad498e297853124c3012c06d525f8ba6089292ec58f0b5d0126024828524b1496e4e689d706ba258292cc5930365495e321861aa4ab027c30e40f180ba03c28d9c4c92365494e2d792518e461c3a924c59f21212f1e9248bc7172a077c5b7524f89b21502926c4df0d59492e1748ebaa49349245ce81e316cd49260ed81e916ed3fd67588ff503be3e12622c1df03ca3112923c4db09be0242922c033071a1e4c05752438b0a094c30252418bb6093c85550ed8b1e43b2909c0990e2543b62b79213247d17562ea859f0c7643b291fc031205d1c4e2e9826d05521c4c112523d813209a4112523ba4760ba416f8e9ea4773ab41718fb2a47301340a69234a0a3033482843cd879a15f401e839881e310cc0785237899e10d429b47ab899e14ea3d4c7a90f561d343b78413093a14da729ccf51d0e091c7c74e4d9ca638443168e4c9f6b1e343b64c2d84f22022610cc2d03be07540f58c20985b3ed40f281cf18593ed67da8c22a46b00e40485233898212c423183d0a45b48cc9168ce5047a32fa916c23f245948ce6918eb904763d5a918c44d0882217a87dc4c921f548be75a8d1f04823e2a916c2471ce548ae11b8d009da3) (q (ReplayFast.packedGroup 6 0x4e1e27786bea5174a2c97153858e1642542bf83d6a12f425c13181a68edf1e8c3b791b2a633065498c9094a70719b416a53138a460f8c22d9312a703011401580df00cd4dfe2b48591076a18ac2d753578ada14f41c687310e114d0e38d803f212e4254131854d1f77027c1184e53887a257a65fce53197d3aee7dd8ebb05ba3f8225fc15702be049425c84bf02664d0a949c19526ae4a4a8dbc53102ca46da9bec2c9033e3a629bdc12502e51b3e3a487a50d9d4de626f86a8a5c300ec0d652df83be48fa965ce851d56075472f4d879b0e0b9c758418782ca061a729d2cb1ca6090469152cb848e090c67a4cbf9d7232fc72951a18dee468290fc5e30455479e33592e70ced457e28a84490a55446696589509b9f373c7ff82e91db1391624886768e1b113c90f46cf8832105c251915289cb032c8f384f709f6108c252c4c30315128621e84a50ece139425040a986fe1c2438687310d9e1b7c1c680a900cd2836007800d04a208b42ad82d8941700ac2b483f714130ecc1c6429994160d9c96f8a110c0617ac8af8e45088610c45048a0d22320b0414c8e0ea5bf11ec2a1515f9422282c2f58a13114e119c8af8a0c914f0d9c50588a71422180c16285eb0546383a8e5c2a3220e472a910c8a7058a11641518a0d0c36183c70851db8bb642aa87dc3090aae1a1c97046f9826a1a1437c474d8cea43ea37cc32d23f112963a480d90949127637c92210e9a127420c44a18a5614ec27084a092bf145c29546d792be1b5a20fc50d083d474e26491daa2f713248bd51498996474a5c4cb89229117962f292dea2ab10e48aa440f881e1ab2870c51721c24c429bbc05d26eb172c1eb53738cda19da85cc5172679420619290809537167c85c44a189422a6a272c4e50a552a6e05e8a9b082d4dc62fd840ca6df0f3401e83990b0e1aaa9b6c44f0f554dae08d90fca6d30c841b553678caa1924204477b8bf611b42054415887a02f42678525073e1d9c20a87490ef54d962e486aca6c7162433b4bb58b522ed29b0c263212e097a65fc245197d4d7e34186aca6bb145c2648754a6b71d9c2955359804a004c0935357802615929aac57f206543c68788144a6a7160433b53518d621afa1c8c46f07212b262e48336956b2ad45648aba956b113455a414980be05229a7c4530f2d49d62e383d4863f134493a4149863e05229a6c4d126214d2e1ac880ea6930d6452c5347851603d28dbc48f236d4d16229853aa68741542885341881a10241f18484a67f1acc28b9311267b413c35f517b8a26125a185c52f061545be21e80bd0e92036427784eb22dd0e76304839d22f545b605e916c91030d7444044ed8e621e02252c0bd09da129420c533b8bda0a6c31a43b980c60ee290fc06101e9105637c80d90e9a1d9c90f8414a673060427684e50e921d9c89652218df203643a6876724414be697c8406959311345644c6d98da3b140e68f12956b10ec55a51738a1a05d2258c4b122e5486604382ad24312b2621a8ac8a66f160c1cd53358082464a999c2471c1d4cc6226853aa65f1d9c3d5532d807e069a995cc1f1bc607346f753298202042c23180daa64f040408580b9085610524afc35112bd4c967da8632a6470da47034aa5807e18621dbc39f085a0eda54dc7510df606022aac5550bfd2a5654a844d086a2a9254aca9508762a6a823c5db208d4496291850d224a4152980c50d02f13ca62f4929f047e091479440578a364c02029c05700a54c862178a8aa63f194430152758a2e49d298ec4730215462e8c58406a6370a3c07a53198aa2009a983d3070ed14c5e88b9150a3630a3c8d8531588b214fa989c5fb08154c4628b85388ebb1d741b551eb8546384a3aec72b0eb90fee2f880ab07f647aa987c51d0d7e13ac1fc466388f2198a986ce15183e07746f1530b851e0a744e948e58746118c47251eb8a3a47aa984c2a306d54c1e3ce86baa60b0d64522530386ca28c2980c1210ea94bfe11a8ebca5fb1ac43598a92a5f70a4448b52b98a3a4ae2383c53d008e1c1a500ca0114a60a7c4e94a0185120a445004a5586a2295297cc50d02f529561a68a54a5ef021c1ec52f5856a0984327810aa55b15842ae838725590f9e1c383e721a54bce0b48509026a47e4921878f21a530ce2ac83850aba0e1c61952f18852190c21152ef80960342188c31106121a1c16c520b810a482a8bbc04322ed4bb61ca804102e54bae0308c1ea5d300fc84a52e78a9a153c35b52e582260b62971c1bd037e016437b52e18382016418652df814a08c296ec1950332097a96dc33b0c054b6696c835d06aa2a0a96ccaaf06c6298296bc4b109660c3a96ac33b0c063952969c03f024d4b4660f8d531c2906de25984b1061e47e40db52cf8cd61ada966c04b01154b2e4ab838b12914b1e9638e2aa5931acc35889e8a58f35f40a08c1aa52f084494b8218a58b1acc3588ab0a5873e1c7fe86291fed4b062568510a57f153c2ad85fca3f7185405f91faa57b161483d518d818a463230cc589212906de0db802687030e0430c48838882112444152bb867605ca870d04f21c14ae635991eaa56f17d42b252b5819606228b5c3d722d60f52959c5830b3103de3b9844901ed16d6220838b0b6a14da955c42508520e8c2435297809e071293dc4492439236622088d8a4eb44244c4d0f1242d) (ReplayFast.packedGroup 6 0x47602283b300ce47fc2a2410f8ada0ebc31382d1071901a611985e900d248b419e8deb00d217a49168567047204746e9406980d2159c11f8a0b194d03ce1768de080d337ac07980690ace08fc6558567047e17a411993a1276901a664f8567047e08e46f580690766326c650905f17e901a62b3823f047232840348c9f0ace043c11f823304fe069c82f81a900162fd42a581c1193a0a060ec8c8284ff08fc13c828104fe3274657924918f50b4639a87830b5504761b88de280d3159c11f8deb00d200bc64d811d047e07fc5fa411d847e08e465040699bd6159c11c823f00d2328464d8591023901a62b3823f047232840348567047e043c08ec1ef1939043e6f580f38ace08fc64d4069838e01a46418567047e08e46f58bf501e63282034c1c70ae2159c11f85d1047206446f5821d04f609f40348bf5021e16bc3c08731071a0fb40798d72821f188431580f31a9238449d28e0a81e707fc64d40698ae20dfc0238d710efe1e043c1877d0a921b3439886df24ce122c8568593071e01a4033812d05a219f42f783ef099a047407986e90dd61d24087841709ce0e042544d718ae216c264fc5e92789320e2c883b3005e15c49ab853d0bde494a607c233034d00d601a9056941708cc2ef45679bd6374411985670bbe37e22b3c5e91bd6374470f93c7141607f46078389190637fc9e48567193d282e9e38deb1ba208cc50593a11bf5282e6f58dd104664cb470f8c0f1bd6374411990711bf235c464f8a0b0e5e1df40d3800f211e06a46ff854f27920b9c6f982d705e60bf46f281b5808e16440ec81b4a7934f246b853c78bd24ee270fc5e91c3e4ee29dbc233258f00ec0d34e1f9bd637446fac23317d137ae11e8247193d320e119908f23c647840e38029008600ec64193b727a64e840f781fd1bea37f46be8e3f278e392c9638deb032202641bf8591008e01a436d877d0d9a499c08682f3035e387a6fac23f1ae237e46fd8df51bca0ecc5058141008e1cdc37080689907071c1198c83276a32b46538bf5274207bc0fe85711956327465183b30b22011c0a080690dba1b843988723071a17bc2d753c5a78a3292928c59124a14f4e60d823f181d308601d8c20a7a34b946268174a79f130435253cd87e603ac46a539d9bee08ec6ec4567846640cc2b3858527394f2e1198d8502e54e7611993a1005600fc0d381c703de4e7411f8e4b1c7e4f1c6f58591008e16c43c087830e621b7c1c680ab00cd4e766fe8dfb1bf2379450583b30b224e729e4c2ed1be94f1e72583b31c7d4f1671b823f1bed4f0e9e18c9f046a326a9e1c241046e37426b9d3b91be23284119823b1ba616148198d730c0a4f04709855b20f6222400782e705da380c702832b05ad4f062ad867689db13b42a253bf8ab618129dec3ad01194eee6ed864f1bc54ee69da93b7a76e091411f8df0a76f37f411b8e0ea76b32846568239193d4ece57689c712a213348f68aa2a7630a3c60853af8d661dda02bc4cd00ad46ae26d8685065646aa8a8d15102e94eb689c84c6a753137c9d453ab856e020c08053a9866a057a8a9c48f25592a168a9841294ff00ec0ab47558a36132c3aa4a7189ae14fa531ca63150a29fc1a28a709fc33f843b4538f89b64452540c11b26b929fe53f90cd1502132498887690f3a146c8d78a62a1bf148c9c7412f825e437a9d3c4db07b14e9620e861aa7474e8c1ac835b12d94e8e4b2836513d128260cd81970611164e2b68a08800b164c2e9827d000931b69d18e6503b231b29d1c19d03ca31b2928c1b324a216b22bcc5790bf94c3e342832d09be18bc354857b26e5442e09991648eb3442c29c40a3845e176c051822c8e8f0b747eb44978a3a132c1c584970eb21d5c3a387a1261d4886098818aa3d3328406f8c108f270cfc1a38974816b1e4c05a51138766491275cc1330f09284e1fb9244941f283c6e94a11847e39b22aac54b0aa9283e6f8823b1941281e518897706aa28a22a0c33904f20bec513451f8cb60b1214cca0f0532147c50384d70a81281e75c8a110532147c26b86c90a7e43cc5099221140d3f862d981a09d730a64743c51f20b90a668b38299114f433450342998532229a1d0ce8723d20e847954e879d0e3ae411c8e729b773f846dd4ea79d4e0b841758e989d4f3a9c1728fac9fc3444c7f053a1840241d29cfc4df066a46aa9cec4ed0b61417e12b8be89a8f351c97145738ae6091c91f47898c1e10fc35891370f12128e3a487a520be128c361539b826a0c3298ac51f26294e662a5859b272f19dc35552b9899e110495c921da09e4872462c4d10646441c98848af915e2312474c05b038122be45788e8a72b13648985053826601dc82948af86b622ba9c9d1dd222e0352991c5790d4d1b469918e2481371b4404d45e7891e124428285070bcd4e466bc8e3b05da3892856c3f107620e326a8c2e305ce37826a3c303215909de2fd840882fb09dc708817d1aa109de6a38277050a379a6a3cd4904e2351a071c0e3194100160d980050449271626989c4a71f0cec06150d98a364362271c5eb0522138a0b5c16b03151bc609086f10341139623384e4a44f489c7114db99b720ba41718fb69b73370416e8db8a71b07340ee8ef2a71736041718e22948731a41d99008916722cc14e82a1148522ce459829f11594e26314862d2055)))) (q (q (ReplayFast.packedGroup 6 0x45c83644a38486091464d449f893e128c74581d51d89128e0e781c91f31127e7898ee903be399224dcead048a32f20ebc49b093e4b2c0e881d71d19126e251849b03b6078c77544a39cbe39740f48e66893f07240e786ea893b176c85b448f8a9a4f02246c42f11cd1066442888712b2112c4a644159f96372416f8fec8827220c443844512890fae6468c9705c2322a1eece4d07ba18943148e4a87bb383c3118e0c86f7041c5e5810085c70b8c43442a782760c420d8c2a7210e06c217cc3ad07550b2626f9170817b0be416487db017a0b2436a40bd817a4334164882e817b02f4164883685f302f41648845106d02f605e82c9107902f605e837b091a0b2421782f90c2a202a1bec6cf26b50dee164883286d307a40f18c2285f31ac4152c51507be1ea425186c30ece127c29b40d389b60f5a05ec2a5059212343da843d017a20e4069883112be1dac37982f90f860da43ed861309390da626884db07060e14772881f02921fc42e5868907ad0be624682c9054a1ed405e8839087a257c3b3883d0e9203648b6837c81a714cc164848d0f6a10f41d68485059220e43da848d0042006c40580d507d635a205ec2a505921ed42468013091e006c1b488310a460dec41780bd0f86023403080d30a62208a069c2c90f6a1234010801b01a6149c3ed40bd891a0b243da802100360ccc3eb80d30fb620d459b80bd0a264a6c6a5841505f2207a1bdc5f10ff20da441882971ca60dec3e186d506fb271c3ed437b8ee61bb438680bf10150da623691c2854b1ff416482a5216a20c2152c48d059220e421d836906f61f0c41e82a50e924cba152d2a90bd2148c1cf861308760d9c26887ad01ba0e0c1be8419082602e427584e109d214a429b881f0ece1dac3b691610f4a1cf43c687db0da60f7431887ff06ca19ec2d3823305490da61648369105d184e309880a8da7183c542436985920dec3e184d10ffa42d44188a950f561dac3b686f30f1a0da409587db02ca42b21b4c2c9091a0da4890883486d34aa42f487fd107220f430783690c610dee164848d0da60dec41746d38da6207c1a5883c8da720d428984df1dca1b4c36ac35110791b4e1c1838709be4abc94d81610fb21f7c279805d0fa6133c21a9237080e1dac239873d0fce18362d486d2893b04ac05e843d093a4ce2293c0bd180513c6359852707be13c2305c237196509de23982768be3148c1c1838726e116d6268914a89cf02fc9a343e1899216d2164c48d10ca139c16483e10be2219430590dd06ae209a305c86506ba1f922f8c43d0a2e0d742f8912d06ae1da43ce860b0ede1f8a305d0dd1d7517c63b787cc87c31f4443a843d0a2e44b43b485b3034221c2164d0890f7e0f8484484e7059217c4158833b06e917c62b0855d0d6e154440187ff0c0a218c2f888030aba008411680130ac200942a882d920f648ec6be8b5d20ae48b2164c0130aba158401280210aa20c9c19882d710561fd484a82c90c1608b4401937d06da1ffc3028db68c17004c0128127257516965af894f05c20b946c343e1a1121f2c42742a587c2182c30686290ef21e5438e806505490f8621a839f08260f741f085a90b4a1b5285ac383070e148c95250ad8a62123c29192aca1130d6c1ae83570faa43744034ebb8a2e46bc412486781d22c5a273c4e710ce1f5c8444ea79d4e3aea844c35506ae1faa82bc387091e3ac60b7908889cf219c26f87cb091a008400d84e70f6e208494d8ee50fba034c59b45cd8112172c95144e78666219c2b080250fae173409a868509cd1f5e010801b0262424a2e6c013004a008400d85cd0fad219e43287cb091a0dec433486985d2385a433c84910ce210c957883f086a1dbc42348679092211c217876e90cb1f2c43290cd108a1f723a1c60f0e8521963e590cd26952116298848f0a42208e0b292ac8f970d141a0881a880b0e0c1c385230809123643488650d62123402b87ca891b219c4118869091a0d2c42248679d62219c296929a9d6321a44328dbf8d621dda5afc94f253a0b7c1718eb08fc3156400d9056891b1f8441188650ac2154433b8675091a4d645af929a891b1f84411848d217a1f2a6c6c20725c112362a885610cee219433a8013024212346c692bb20f512363f08823064e219433a85510ac219dc0908dbf004a0b64246509381aa06223f0c7e1219a219a3f0c86910ca132484987cb0cea0d8c8a087e102364322849c86509920484096831b2389415e15b81c09dcb1a14298813b24850dee199837a8a03141c28084c68f2b133c3ca4e1f997a338c11e8d169bf70d0c5584df984ae423a6f5c5f9256d00d62b583b300691d0e1cf838b0e8537962c493729ae7080c30c476f8a2e1dbc8d74d7181c22fd26aed39302e9329e1688174993f19d48e94c83817206223cbc1db1de51cd635386810ced1bc610791c104311bae0e58f808cfb1a14195867c8d9b01748b5429d853a4da2344c05d229519f626b86c526c918ae21885eb0d624d44307862789461e6a278c4f1233116ae19190b484e7134c87c426b84e609ac6ae4593a12646822b3c685098d105e28d84168a93155c34484e785b20c32254c02f0b250bc633a812103420c6c178449b9e06077c772448b86461bc220bc4cb09350fbe237840a870300e409342d180820e520a4c4d1025a052213fc4490f2d) (q (ReplayFast.packedGroup 6 0x33ae6758d9d05be3cfa675c2ed05c2364a662c2e119373cc467682451ed1325e1768d1a991b323411b823f1b553236644823919292f76819854f25c9283611582290a9a41f23fecbdd141a41ea3fcc7fd0ff1322e11a824119dd2d7e6458e9494232d7c64682471421323665c823d19bd253e6dc894f1b1d2dee5bd824516cd322e799823b19fd321e7d2824719fd2da61708b689867332c74a82371d0130c61228b928937126c7424c21848a3ab2601cdcf18060bac1768d8e980737041778eb297bb15342a7912904592f5e2a6822a97ab0a1c9148243048234fa153c2a706e9278622991b5207518d622986348a932f542a490f520de27822a4c54917ab389470c82dd05c20b7c71d8dd9154a35e23a7c0cd0e9d28162ab909e93f727f42f58a0493c338946ec82e91af1227e4f088a3088e227a4f0c453089227ea4ebcddb1c520b7470e454985564e44836800f0c310aae01f92e50a9e4252153cbd5055627344e59209027606241538549212127369d1925a939727844e589cd06ae275a5eac37306da38f24f0cbd506b60d4c4f04bd593b20d844f44865a4ee21944e54bcb80f6055a5bccb7903c2079c7464b799f0207747554b75857a4c720acc13102b12d7e3fb8e8f1e5e08ec67d4b5d85ba0b8476c45c58b8a410a59bc6d70f9b1f3459b835306be262a59bd34913092c5670f823f048e39c256dcadb162a3dec16e8e92962b0bac1708e82961733c41708cfc95b73e1474282e51edd2b662b8803307192a567058c1901d232a24bcc33721b51b8e1a7835112f11b762c282591842100454a40af8dba1b8c0574a9584b241dc838820107b12a162b781e5205d089604c81cd04760892383c02b0e0d283e72286a4941301a46568dfd0476377a503c9d508a622624e4c58504ba40ca3e0c7c125ca3a9a4b0cf5b04f23c324accfbd06723d6a4a7ceb305be3a924a6c447128b48748cc47e78fce30c2473c5411bdd14de99e8536910f12cc881857b0d591f9e3f38f0a910b23dc1a088f291071aac6c687c090eb00fc0d647e783ca39821fac3f50fce2f72438c50909ea05d2434c2550ec921964eb836312c1218e07682a8908b21140ef81dd1629211658281eb16e90fd61f983f4906b107492b483384da497a418c49126c5208e0af8126903f142427a8178903708140d6481983ee2c2a40bc03d266d20562b781cf0b2216ba409c3ad01252046249880f82a20e02405c50909ea05ea403c49109260b623a9c4ab258111561c6875308a9200e11982392066321a3ffcf8f19ea08fc79547fd9e524a7c11b8f4a8ff33ca47c147f78fee090412282371cf51fde3fa8cc5046a33aa3fac239048632da3f8c241048a2de23a3c2eb0e8d1fb62c0908c8cff133433f47e787ee2f523f1c5811c891f7e2a5854d0c2d0fd61fa8bd68fb7113c2298ada8fb3132c4e447d78a46462a225c7d70896111c46b47d791aa114c56c47d587624f323e0cdbb1b6236241758dc48f634d0424342258ba609f411246c18ba609f404c8225a4b2420c11246878d0e428235ed0b90a7516d69e18a0e8293206c35e880f02921b1c05e85b508d21ec423088110026006c3eb87c1011a4baa2dac81b0b6a203c35ec0bd0a5e1ac41a5880725361f0402b88148b6b206c05e8387070a108c2da80cb0faa0d7440545b5829216d48e188108b6b1ec42da88170292113c3638e488b6b05242a1c0bd08cb11942a14149829213be36a829b80360084375884501a105260a48819102e02f41c3838505361f5406590eb08462044215845d0f5613bc409429b829202f41c1829b21ce204a14dc819102e052414d8811089a1eac277c7690f3a4664405429b8a2e02f41c1838708c6453495080b90f8204ac90b876701b2439c0c0881309de17ac85c4149903216d435e85cd1032205c3d881491022149c3b6878d0ee61bb422986c101720a6a3ebc0bd0a5e4a6c403835710150a6e86f89c70fee1f0414d870c8d83206405e8387070a10a430486c10fb11736010801b01a21baa0a4c819017a008400d814901a241342dac7d71025052640c87b102920a6c3fb86bd102e16d42e647d78bd61f5a2e6d15f21be204a2dac8190f62052415087ed102e0e0c1c2876b0de6136c2e585cd1dca0f5c3e0880700ba16d23ecd0df0fed05263d888190042006c3ec814901a11f6640b87b1103202f4826881322be1db43c687d88293136c40b845307060e1486e8187138e201c05c87c120761dac3b986f30dda052407a93770fd91f6605e8387070a10a48268609226e204a35ec80b102e1ec440c84530fb21af48d988148d7b136c010801b0fb6034477286bc8fb71da43ce8819017a41348cc88128fb3205c3d887d31032204429387730dda205c40780bd0a5e1af41a1929b0faa1f0409d8c830e191f5e3d8881708a6145c3eb87690f3a205c28b91f710151f5e29588168fa71f4c425880f05261eda3e9c7d310320a3c3de47d385220a8c3d8438f87660e3a3e6c6d7140d138601b84e08f6b0944942427f8a2a09fa3c9c3490f251eb612092de87c314541f045f1892617c23d4c25321391de612d931e8dd730cc05e46d5a54e02f220fc505083d1b4e01d8d728d130954823467b94124212309c50325e517c625c8f908b4f146489f45298a3646ba293c4cf266113a6268910889c315dc8d2818c822f) (ReplayFast.packedGroup 6 0x3d561d684869a9b329406f8d4c9e1701343c246198076186275bc0471ea93ad6023908489f313e484c4c6789f24572631c4fb2329112e228844a984f002c4704a85950a400c1da8c62950b0ebc1d88c669487111422489f693e3054492649d58222053c09348b38b2215bc2d69211247d1f9e3f388b3039e076461348d18ade07949448a8491673adc63381cd1e15228e8068eb5048e347a04bc09701be290a05ac3f70169138e45184e311660a2c46848a3914627544f850b3846608aa856c35706c6265a537ca6f23762b32850c5312759427e89c8188a13b44e40c540b78656456a059c0b3000602da84ac685066d422688b9246a10f445c04550858056019a841c0ed1831059e0b38126a0fb1c440025047875a12021cbc3ad072d410e06e80d08a8f151c8804fff82a248d2057c02b012e02bc9c041b384d206ca016c02d24e22a127eec71110653f2e2b88a129f7b077c1348fb78ade164440a877f0f021df437f81b3000240ba377c63b0ddd3eb618284c691ab23543edc4490fb523862a581c0891b12344704f918c4649722b9c1cf102a48442b94f8f806603b41f991ad016d02d601980b50719236611992bc91ab235422388d89f0b13dc9804c4182a205ca5e3c3af07e615b49224a438ad20fdc8894a018466180a46ac8e1089a2352271c36709c511fe1d6847e8b5713342d5431d863a04b4860428d940227bc569828d1481233652190108887178c7dd40c18886237a05dcc41178e02ec06088cc9883224c4cf80bf12ed13c6620851082c7058c2784f7f8a3a4d425bbcb7713653d6e7bf8f5b1bf62b5a7bfc9a512fe270a7adc35106ba2a427abc62d1eab15a49284f2b8a9e42ca794cdff1c2608dc6584f1386ba4c0a77fc0691af9177603084d30e7a1bcc2ee4eeb8482376270cce371c323762162c23305893b66358805683a7074c7354c21848230820d3d2c7034e00fc0ab4ebb962623a2756c54f277d2a1e1ae8a86915b0d944564eab86c228c26e2c3731c7917762ee8272885b02fc2164a5594aa25f64be89c083a302f406581d10dd522ae4558dc49d4f08dc6524921801a3a9a144d30b11620a3c14488a0923f247c1c5892093ab0a3c4ea4a579bfa23bc1478a569d4f0f948c544e3851222ca218c06100c6242a217c43109c50a9621782a48c571474315415382a2054a1d4cd890751399e2598e668feb09143fa438f8ada0e3a6b8c1d926fd2a160168a8495b30fdc56c4887898a221a24ec25509391eb62b787ac883f13fc20f40a9805602a2309c5572731054e0a9861298db017463645938a5a444498a859281cb47348f480e51ae13a7e4988343120130160708c0491570cfc1a388aa9d2f106c263442d87be10b2515c385070e28aa6fec2a31bf925fe1a7897e9d1f380c70982e51ba510b62169146949f0a8c1478a4e9cf70d3c5134071a51a01c2733c4c5220607e43524e61884602f26dbc5eb1b6d05ae0b580709cbf0d3c1a289749bbf1a0c3408dea92fb0d3c1a8897c945f377c5328341145d377e1a38dde9ca7110446d4e19848e32924e2c1310a6205b44e28e19004d01ae2a291ff00d5393619582188f33171c26d87989c970cac8d14e29869e243a70fc68527351bc601c86f09c3b04cc037815e9c33370475c48e9898e1bdc4744dfd852222d26efc33f14711c5635487150d59376e2d483ba9b9f10ec1ed410f8b1e043a6e4d0cf2621371645b834111510bee7d682fb1dfd3706284818a928f10d44a34dbb89b61a92212c437084936e614884470c6536de2238630938b05b40678026894f129c4e246f5884a019437a87409b63137404288e49b3b04cc0af4d95864a471a6c0d2ab090514de28b86b30a6d2bb6196868526f12a7e01e840c900302144004a7981d238124bcc34b12f117862bf85890d5516762f0859d0c3d28ae21480bc93630d8451f4979869e28aa306caed153e25e44d890dd0c1925e654f835d15d918361ab8a78894b0c8c1b5442589a6019430641098072040a038c0cb031204c406584a508d225e408381890276131425984250c8a190486b81d1057601c40844c5f847e317a672cce506460c5c4824ce593b60c6c4844b159b463e141738f6e8eb313443ac4979894a032c234842512f2042415d86410c8a062425984c5027604c486b4979884a004400c84a5019611a408382bb0c8a0624262813b026225e40484771962a3d2c70f823b1d5912960658469057a041a212c0cb08d210943b8850d09491d1e6c08ce504861d1a6c0c2dd05c23b423cbc7971f6e3a941758fdc99cb32ec74182451d3d0cbe197918296bb39641778d808f2f2d7475982e51ffd079e023859124050476017811c83a30e1c67241cb846e3d520e1c1d11b26070c0e58f8703923c1a0e5c1cb0f2d07467598e9503ce074461581c31cd5364e6c98c6103b631426c9c1e1234d363e7ad92ff1f2536261c28387084202f26c3cf7f1a2209147ef4d23870a0e1c05e84690fb31f6421044af895e4f3a3ecd14f045e108a28cc5190fb133961c28d8701791ffe3ff8ce51b1208dc6914d899eae3396122823919c9361e23484229ae73dbc74b82431f6528460348e2a894728442518ddf048232b2508cdd3266632823fbc7f7142135a601d81fb23c21a9a6a5c2371b4236b41708da299ff09147934ceb99d636547a682e71e69))) (q (ReplayFast.packedGroup 6 0xc74568433d8d9201341cf812b067a050a1cfc519134d0cf602e90c6853f148488889e8809b14840a1852d0a7e1b14026906309ae1b5453890f3085603fc233833d01060e7c1db811b02a205bc1ef85eb07f213ac4ff829f064216a45c98f831f02422c2bc43f993f20a7c1908e0487bf183456e89fd0cea0a7c190875d082d0ede831913b10c22164392886e873f418c36a805d15ca21dc57d8af115ee44ec28d838b0996046c24c873b076d0cf629f86c5009a0cf426b90f30a4229c4215846720c625744a889550bd60f7c4a8851d2232255c1fc913d073d0cf629f8143067a01742b3834309162aaa2b3c48b13790dae88f8a7b0a1a002c3eb433d828601340b2813f0a4229c407d817514ba0622026c6c50a7e295c02686c506d60cf49ca84d90a42050c29688e10902022403b83cf07861b5c20dc1350835013636486c506d60cf40a184d90a5a164c026805100ea0b1c5a685670dad164e8888593066a22440a6812306221b5a2c9cb871121106e19685f086d7271c19ec6c50a7e0cf41b58c1a867b164c290814313d21354888853f0836164c0a1852113d2444429f833c8b271b146ae853f93221b1429f85930a421b2453884670c5526468a185928c570d441a28f5b16ee18ac4c84a7ba23e143489280110fad14fe2c9853f028529e69ca80fb22e929de59e8b9105ce2e82470c6d70df31a1409a86f9217a0cb453c83e702de0c344038a768be31a1435584c71c8a23842f84891a17a1b5a2c9c89114cd0c4626c86851c3e0c44403859294f3013c2f88eb894ef144433792e4865304d4194815a9123271c53381430a4227a488784d522220d2c890834521ba2242533c3511cbd297609b838093d305944f4801b22a127a60b291512192002c00c804b213d24f6362893c937310fc85d453f830e03ec29f47a1807247523abd2870fed189e3a8860f0bd60484313460f95a21ac4307462789d63b6455e45a78c4e2b42275c51d2292169c3ab84eb0f421afa480c9011579183e568860d0c1e2b12499c93f126a24cc49c8743126d26be49e898d884a2b3a47bc92911ee24fa4b3ca8906aa29a2480c36314cd189e53683631341183e3078627131923de1ad8910915b437419b4779a27240f23a8c4250c191d2e6a88e2105de375224bc675092d1cfe4b3926f13c5146676c89a08287146486e90cd02861cfc5498a7306a6291239fd0dd0e7e3aac52c473f86b60d5c514472986ae29b2393cc1314f2328a37dc92906ae2472253c4a711a51bd61ae90da8a3343340a18519219a050c78990ea8a332a4c272d305134d129e4568892885f2b4449f8425a5fa015a18ec9a106ba2a32063c32d018d06061a08980828706040a184e520c62ac42539143276640f4098818701721094579842f14a1050e0c089c70a42060453881651562129c18e846b02ea046c28c86f50286317a37ac927067e24c20a1c32326121ca4379814300c22a7419f8a768a33135c98a816514b90c760c08ab1094e148418e84d5067a106e4a889551262106c19f89268837059409d818b0172146219ec32318be4c2439385b30f3a068455591990c190c7686a818102ca2ac425385210d8a106c18e851d0bd60cf43bc825d257e05d4972811b0dea249c4a4895712620c5c2658675240d1bd61918c5f26120a8c3938dd31c061e7417286ba883706040b28521194e1b14538848109ae2ac4253852d02761a140c58dfd0836131c37a895122320cf43bc8b968deb0c8c62f8b0316a2017c1958c648a3310bc48c433d8bd60cf4212c675073e4434936439f8cea068428c8948867b255c45790f915bd0c764a8860d063a29ea0c0c8f71bf6129c0c0890112620d6448c418186ce148453884670856135c87990631562129c19e8f7f030226644d789b923320e7c1ef879b0f461d2439f9327084a0ab44b641818bd61474191834302562a7455384d3073e0f7c37a89e9055a4c9c080874b0ea202e43ce86fb270e060274fc1a1115d37ee55884a706d73a7c191836b0e4e16cc0d08dfa86d70dac15192809eff26cc1a18aa29bf726f41a18aaa9563129c3628dfb1562271c4e14ab182c2298c1aa8ab09bf7129c3628d5d92ba4b1402b8afa983737ec4e1498d8bd63dfa253c4a721ba263252ec13b031614846ae498d868a0d2c73d44a7894e23de0b086d69123296c3158a5c8e4b19d42f58496894f444c26b84a7226243cc233834506a22644315898e894f135c29084a709aa4c541a28351112223dc4c6898f054601842f58c110ef2306a253c3450d6243d4191835111222644151862b0c1e0dac4c787250e5244443d286f3131a129c36151138d8a444c890c34b21ba298a889c6c506ce3d6a884c43f22d14406119833c990704a464150f980c2306a87ac35111ed43ae4c590db86b625da805cc111c120ecc7064fad80ae22ba62fc8af23de232a61ec51d0c192fee5fd8c5f187914fe290903d096614fa632c43113f12276224889c950b2a14632430386063eb2800c48d11d50e3e017838e822b04541694c65a01631941d99000a1af08dc68f50cf8a464be2730c385070e3982864c015237d349e88b8ffe811f17242e3808e991f323c68e84951a4d42e625c815ca16f160499150b5a73a3292843c039210d42661238d288007000c4194d4d9a9a3052806c233045913b61d984ed0951) (q (ReplayFast.packedGroup 6 0x288c1ae8a1a87830f041e584c69123293c457488f80b60c0a0e6cc73039a3c72446cb8517ca079458e487798da3062392c7251aed182e3058e0090df0b946eb485985d63962152c6b10549200e11f8f328fb717b45da47d79bc6395c1238cb28f473194452475582361d5239ac73512591e260d0860c8e6b0d6c48b46d7817a118c6c4444b8706439c05e4327810e4ca2060c44b11aa235c06088ea816b15c405a42b385660c9a225c7db08962b842228aee8d7f0d7447f467f8cea048433f433b950222ba153c7690b66327a13fc33b054e0cec13f81c70a910a9e13f82a6863b354c18e468381322f1a2dec5570b7a1a0c9cb45a78422169c94b453f8b7a4d7a20cc7350d590dde1c2838307a10d4e03a8d9c85670acc44683610f110c9e45f87a3112d07867678ff703c231ca18fd2bf26a50ace1b1878885631454289860c84ff09fc36382b306760dda13fc315064e0ccc198827f063e437c15883530832433429f8a6313be2774268889f128914fe35f84d1113e0d5c4fd853688332414485836112050d4e4ec8907025a43044f2431f84fe43341988333064e0c5495d811b06a6106429f831f13be0d5c501453f92c60d5c4b64419900624121a9c86f120d09fe1a9827f05630cc4199833b05624aec96e935923ba106401c9343213d106695d82b106620cec36b427f86a6437c13f84190a7d1e6e1ab8afc8833433419384190d7e2a0c1ad8a2c8d7f43341ab82f115f11066866833308320d5c4ad453f84fe43341938a61219a2abc1b08a3684ff0d4c86f8333064e0cec18a827f14c614fc20c84d1129a1afc45d4419864e433419984188a7f22dc48d8a5b0cc6320c3cd427f86a6437c13f87d710b20d5c29f88ee90b3145c9a784d106ae253447147d7866609fc19387d706ae25723ebc33b24120b4c3eb82a110b20dcc871485986763dc213fc51721be21dc268827f269e2164441c7690b663a7a43bc33312620d84487435390ee4aec08d90cd064e0c541a98883063e4b62441c88313050d4e1a9888f132a0d8c557435382360c5418f889106ae0d4c4c04891862a046c18f899906c225d243bc327066621da13fcaa104fe2322447c35706aa2702441d1ef130d106620c8923124a1dbc48d487790ee23d4493835d123521de8ef890f06aa23ca437c9e7063e259242cc8c92436230a401c35511e1074e42c8803271a074a430c1bf173a4b8c2a58683141d21664018c2b039230da401cc51271a3a5216dc1bf037a155c16d47f5a41e4d8401f825e8faf21fc445836110f91f367da8db68f3714543cd44e9931213a23d1c35f11691e6e2248a208f1322a41b2888e8ebb49f494546bf85421afa3aac4d1025643c490b47519baa0b7c6eb4747848a3e2a3a2c4d109111c961758d6e8c2f0a8439245598ab2157430b8d888e87018c6ed473b80c6139a1bec0bf06f905ae15a816a8e5b19cc08d888302b91c9614989ce8e0f14d422685a926491be69128e228deb38bc71182f71bdd1b7629892691b824b8a36bd34302011b5660f8e1501d232ca362c32500be302a331c05f054227821bec43d0c2a0df20c1c1830876251a0c1c953089a250a0b5c5c70cc501c6234816b098604dc038416b8196060c0b546bf9b8a381a315c1cf116502be06f80ae8c4f073c7db4235846a3ef22eec2450bb9184e0268e2488970374225460f8ad23e422f8c2870e8d079e0ec81e68bbb200c3fa45a78d06184a2c9c04d1c0d15e60ec87068acf1b748bb453f84fe2bc2294c3710b69146e11984eb0eca14665ea8c87245113ae5af8c8b186513561a286f489970d5c1ad890c892f0cfc1a0890c8913145c6e443fba2be413c8af84490ed21d141fd44819c020dc46f8447b80d2395a233c2371ed5106e10486ac882f23fc4cb91ef13750f7e0908da6876f0a4c51f433d97b62fac1fb8b34863b30146004311839e30da026c04d21a10a7e88681a082c70e242ee4143826a0cb4187404d82861b24290804d063a0a7c188906308364e5453c842b08f6119c1db8417067a183c24483df15862b2c0b18a9287bf183c97e841707be42f408d84810bd613ac54344818eaa2aca20bc99d134e266c4cf874313410ede20b83b68837418c290893d14e2119c499431186224e5426c829f009a148436481430a5a1b1420d8481138e1be43e643df87be132c21785eb0b4e125c48044cb9336268439289a488370c449ca84d9009a1b240a1852d011201dc1e783c3138e106c3e6442f95220d5453143f985421e221efc96713390c46026831d0d9223da14fd143053e0134364814307f24e54235842f0236048c18884cb157a0f7c56844cb8d6224043aa8a8d06aa29b2188c14d02a20c42217c6c9009a0a7c1fc817f217a1f3220bcad715762b3c358875502360d8c85e8a6287f30a7c18e804d0d9224fc1ae8928853f050c364804d063a0a7c9ca845908d61b1429083b7138e224c4d3898b133e2684294879b017644221efd2fd0ea90ede56b8abb159e269435887550236447214fc29f11f10c7618e86c90a421b14538846708560edc831804d0c4e26321dbd143063b0edc18e86c5009a1b2419e8751131a17ac09f92fd085e1afc3d1835d0e5a068454643b7863a1b1409f804d0a421b240a1839f13d229c426a842b131a1094307433d8a3630f218ec143027e0a7c02686c9067a) (ReplayFast.packedGroup 6 0x3f647fd82dd1da50526009855f0046004400f85530ac60db433d827f01860ae43f7819f100a09fc0618199032a207410d8dd0825b03441b6819703361bd2068c27f018606640cd855f032a154c107814901a204b44ac8e99047a41fc7dc41498026066c2b1855f0046004400f81970aa60524404827906e619ec40e82f505f509e60cc819712c1083e13f80c3033206546c78199032a09fc06183a10aa6157c0e8c6c70bfd05260cc819b032e3cdc6168ef4825b0ce4068c199032a066c79b8e7305ba3d0c1b98958817b3ae40af408f802606648de408d83ae186435540258026013444f8173024a4152010c21726aa083a00dc27f018604b41b887d68027008400d8013011a112c047860d10da214c26781488043006c068886a8037023422580d1011e0e0c2ae85510026006c42a887310ba0e2c2fe85eb1c7d006e00980250c12023400d82870896023c289802110a2217c91885350e0e1db43f9878d055a1fec31840218992004c04781490dd6215a009c01b011a112c05e8013070e00820a4c0250c12006c14387cd2435009600d808d1b1203f4515402189b6453407c88e480370744046844b01a202f4297838300261584012802100360524424884304f21f1494d82d71b62211c41f9291231e0f8408d82ef05ce461498c8e9a84f303440e88149109213440a4808d0896074442180d11092023c425894d105d05260a48279011e0d0441c427984f20524046844b05220a6c1bb88c50f910dde148851d06ee14d43b9872b094a0d3c3e84377888e147429582910ee61db4395878d06ee12943e34377811a02f426d84630dae0ddc30485a31b710a6e0a4829101a209e4046844b017a21743e7832326b221ac14d812110aa36bc6d184db08c61a7c1bb429b8f9e0e0c9ac886b07160f7a13cc08d089602f400983831b620524047834f10f24a3c1488e0883a3023c046844b0aba154413f8601002600840e887e1056e052411681ab112e0dc43fd8f6b04f23c7a0e8c08f011a112c2ae855104fe18040108820825b09fc25180c281a313bc047c0d1011e02340a481d1025a0d943ee412d811a112c2ae855104fe0af4691860507950346046814903a21fac1ac883c811f05241a7808d029207441a687ea811b02f4009801b011e0344096829b0a4a02341c2848b0a4e215442480610a86116c2028d89029218f49d84543870a149c42e852709160a6c1c280d1025a149442a808f0026006c04692eb1092018422285430cb64ec40a445439b1231bc3228149051e311a293c5430259122e1c2812d017a11943dd4385853613441c2888326210e16096852501a20e1441f844f0536018404780130036023405e8383182e306422d9290870b122c068812d0a4a0a6c05e8387070a216c3df884f00c2113c3d587730dda149c97880b926360522293c7bf025a149442d844f0536018404780130036023405e838318d631bc22d928e8a4b02f41c1879889170d3c0a4412d825a0a6e04780d10f8a1f2c3e1412d85360344096848b10e614943e985268a4b1124227885f0a4a215a293c48b10e60344425895f0ee60c8c882448b825a149c266848b1fc24d12245c0d11092122c413833f106d122e068884909163b943f28343106d149e435812d01a2149c292884705461562293c0d1025a149c42185170646472a293c12d09a24d143b6878d0ee61bb4229848b01a20e0c2f58847054618d431885a30c1228ac05c80f50d9a1562096c48b0f7622bc26880d10f6e40fc3b586f30b5604b43d78ee50f65149605e8383070e148c8ec448b89b6122c3dc87bd0f76220c293448b89b603442458849108e149441f448b89b6122c42b886d10e614962898fe10a49122e26d82a30ab2122c87488548917136c151855900c2122a2acc0bd070e0e14429886b00c2114481d89e10eda02e43c684291cc2182424386310bd24aa2068c27f01a243342ae85610eae1adc2ac8659058617342e591b70a46121a2accd890c8215623abc55104fe004c83d80d1011e15849ac867702e61d5c1b686a681a309fc2ae802101a2208611683cb84fe030c009855120f61fda068c27f017a14bc2ae80210aa2006c3028523079603440b29152811f1544410827f002641ec19984df017a14bc2ae8561003619dc41587570832440c04790e5104a4a623abc27f0186004c2ae80250042154400d86c70bfe225c1b88756905715442b0867704fe004c83d833309be02f4297855d02ae057c25891030d561b1c8728825912e1adc82b4821938e02f4297929b1042213c3f58349105520864e380bd0a5e4a6c41084650b99208645288250fba0d8c41048259b7e0d2c41248a5904e0d2c424489f809a458a44bc55d004208b413247ff89be42c492642638ffe098c06146eb8cea0f82158c2b10a550f2e05e86eb08b639821b5cdf71d4e381a132c265245a030a0c0c18112ea28e41a88a30830306041a69272830326641a7898a828f0d0c0c040c387960dac06184c90cea438450f4129a07a04a40a3412d825a46e21b5c36b079511ce9c58de286d736fc06142998a4611cc5ba892100de434c1b540c3912e229c14c834f112e14840268a1f0686030c4b94897943a225c4b890dd142e0d5c5124897943a0d7451246cf887a134436790669127148402680c28797286c51183cb12de43741ab8a148797))))) (q (q (q (ReplayFast.packedGroup 6 0x9340614227844e030a0d4c233035106ae11981aa857f08cc15f42c184660b021d4c5f501850ad615a80c2855f0abc06143758bf6030a1a4c2330c09099e13380c284c3098406141a5834a030a161c5f90185097e12f80c2845308cc11442ad855a030a14dc29b0456224c7ad40218042493a14dd0cd045708ac5318aad21ba26fc1ac8a5284571e6c556402180421604115842f02a71484026815284571484026834914c6054e3428161217a054c0bc402180424a64099833302ae05cc00f822d0916148c0ba850d153e029a010c6c90666008413f84df058608b4245852304560a6c99690330bbe17842e293408457007c092921f045608bc15e854d081a102c1e483988587007c09181250666008413f80c309be0dd47c282c306a6029c3908603278a1e4491183851b020ea403688a28b03271c2c089a50b5643344df45ab938626ec358935d023642f48568a628b0316ac1b38581138516d600f81a68b5725fc1b3858191261b2a2b2c4f90d55052613f814888f711ec7378e7f05c239c22b1c77d20f912566d28c8f048a370c80284952025004e0098dec8ac3004c850455d8026427a28cc0132139143e00989c48a17004c6ef44f9802643ba25fc0130d0d12760098dea865f004c8c64309802644e215ec013097d0a66009917c80fb004c03e41d1802616fa0dbc0132301069e00990d2814f004c82a409d80261592013c013004d0086199801304fe0cbc0918125003e008404e90550e42029c30181b7056e069c132822b0a9a156c33b87c0836f09fc0db80c2814f0af41ba409d89be3872010c32f04fe030c04e801500420adc15e830904524cb45044021813a01bc00a832f04fe030c080822900aa008499681d10fed0276053809d03a309fc0e880c30eca16d204ec013053208b4053832f003e434c092827f018612749d5809f0fee0274819449d865e029c091827f01864cb43fb822b0a9a156c16c867704350a6600980a7065e007c86983e5093a482c14c449d865e05c4092827f0186122c1f7840d20ee0e645eb87f6814f004c197801f21a605c40b78125024609fc15e822d0612029c1f283ef0ea6462c07f84be865f004c5e5815700de0cbc15e8173045a007c87f432f8026055c037919717960cbc13f80c3003e069c87f8173045a1b1c9bc844b093a14620dbccbf04c6069c04793aa813b004c2a7854b0106460c09182bd25ca13e48ce81b725ce4eac1318171013913e68c18083057a09fc01091892755078e13f8be883c3078427c81e303ca318227cc75b1d65029e009801f0a16143c27c8c6701fa0104013921f014d08f611e8ed08ab340c46014325809a1b2a18ccce506320c84192891c89cb135427242e9956a2ae4563843715a503ce2ac855d05d203ca2aece2d05de375a171c55d05c61d422aecd751aee0b746b745598e4a35fa2aac58126e5154610c81c08a874b0c7fb8eb31e9e346c7fe8fef03be14d60768b168a573a547c382dd1ef914a62948b6d179a0b945d245298a522da45bf452985ba0bac5db452797a22e1416e8bbc8a4b3b2c1759020894b38bc42c8de2891721a413f80c3094a14a424544f189be1aaa252c27f1e5608b429193d110d20c2406189c926c6067e7948ceb033e1292246c48d1a320b94680448d85ba0bac686448b84fe122c184851b0185122e18487a904fe030c19cc60b1c290c2613f85551e5608b41b8935309e21ea44448585139207bc94987630bb20ce42468309091614764738e2289e309fc795935309df0dc43cb92e518051206009877884770dc4143827f018632cc6f1823b0901067e17682e7033d12966a583ea891b148c40384f08917148c5a585111d623134675447b88f63d3416e8f3e88f70bac1728f34889709fc2da80c2888f3af484c9014849f386412790b4887f1fe42028239047e2c2a17ac2e71c5908b617a827f141a09fc061806904590f7e1ef840505be17746c8440599fe33821efcc8d047208fc16f8cf087970ecc2bc438387961fe2116d2db1cae09fc17a92db01860dc41b783830b12478c8f0906b001a4f0411683878ff20e8416f8372867f0cfc1c38fb305ce3fe21c1c36f25b638ac1c192db25aa0bb46be4387867e0bb416f8fd687070dc417a92db04fe030c5ee8383070e0f2e1d082e11f4634f411b8f6887433ddc68482371e790e1e17a838584fe28321c1c36f25b638aa1bbc2df1a110dce6468d9a867f37346da82e11b79091e9028c8484832e54595423d847a091c7d1824104790ce6279850302e90bee7588b7b16490bd696d801a853709fc50480c284f32dc45b9851084872d943f88b22847b34f41218cfc84372b6c2f88d73184234641728cbc841f3a7476482e11d5107464e48a7f2579067e9158f6e80db01b40cf81d1086610f457741d1a00201b603681d1087610fc46f41d180da23742298ae6833f2bd4246844915d106667a78ffb047e346a0a4c47b018504b650485b50ca238046f1823b196503466f18e2305ca396200fc01f01a2213441d833f068620a486e87e881a3007c068882d06b62032068c34f068a2022011c199032a4b748f280c2803f157c00f855304fe0744068801f06e209fc0618199032a1fda00fc01f04fe030c0cc819509d5007e00980d104fe030c2b1855f032a008c008801f0aa6066c1b6867b025a05242ff8a630bda) (q (ReplayFast.packedGroup 6 0x3e82058c31f052202f41ba825504ba096c00f827f04462e2c5c68ef919ae3b7c17282dd006203b404c8f1b1e061abc787857707e60dec05881c70ec21b940a88733066e0e34285869b0f1e0eb47ff4223863e0a4405e82c306ea188412a81c9064a03b41bd87c504d20aa438e87190e021c44111437b81da0fcc3e8818c864b072414880bd06ea09546838ce905ca34e43578d2b23ae1bf42b18d370c7234ea18fc31f017a096c32586491f363c6405e86490c6e192c148837504aa09740e491f3203e3d8c357856320321bf48eb431f817a39443278e4285e30034093429f875e0a7a171c56f205e1c1439185ad0a8a16441d78cd4853f15b47c74289851227ba148c25d05220a7c17142db89e6131a14fc69508e50a4612e822a81b7060427284d5028d02f612e80bd01b60a4406d825d04fe15543df429188e61a54115428d85fa0b6a115c74b252a35fa112ce951f560b947be41d38252074c1728f411a1e316c1128efc83a73db46a18f25044a31e2094cfdb05ca40b206dc25501b6025411581d3222e04a49a98557038a0f920e9c22b01b602f40a88155017a097412d83351396074c43084fd0eb908ae13f83248253036c04a811b017a0c5412d85e904fe08ac1468291053e1334178903f0ed61bcc0948b3685e3013418f8a2d05e228da18fc04d23de0d1c530429f809a0a7c24b892c853f132414f90d9121d0a7e1a3834112350a461488915068224aa148c04d052229f41a38a4c8523134499f8a35068e297a146c44d0cfe1f2c268828d14da2a341aa8537134210ac21d921515890a363e58675053e1aea115c25d04b617a413f828d0456113433f87cb20763a3c3b482930b66327c51f422b84562244747422b845619d48f5428d84fe22ac45787cb23de230206dc27f064a036a111c547247d044e403851c81b7036c05e825d04b609fc196832b210e044c986804d1c2a0a342718a0708a60a4444d411381b602f4196832b210e09fc12e825b0225036e05e825d04b609fc19580db101e042c21583250227437411140db84fe0c9413f825b04ba02f429d81130926003c19691dd222e0cac0b8816f063e036c297845d0fda034206dc25b0202007c03e80da863f445c07d8fff06f611bc18f87c68a77044c0888493001e0cb48ee91170d0a0cac0858107248e498c47483128a4b4b94068451d97762e0c1728bee865f11f4197810088071a6406843e58a3a3802185c4df217d0ba6026893912521dbc49d41c396f21f0c0f28e84817b09fc19280bc830738b44378e16817b095412e825b04fe42dc3e0816f02e21f7429387970fc64d4c335908b211a155c334853b140a0c2c2018525017a136c20c85cb21f6070c4e540bd87ca1e5c293801f086a060c20c8715017a445c1d584c70ac204ec3784183809a0ba43cb852b0d2e137c2a183230d7e060c97d47dd84ba1f04252d06f09491f063e0894e8cff2b3c54886bf0d6619fa3eccbbd170a0b945f84525864a14947658fef20de0b747e6453b8a4e14ea3e9c2dd1fdd02f6346801f034e04cc34b80bc8f4f3fac16e8fc88807100c3d347d1a3e202ca292c5251fdd088e98684368443088411185d3198d1f3e5d682dd17851f3669982e51a0913a628984e8873f0e7c47c4437886e1f340bf89ed0ede278a3e6c9690ede25923e5c04d125224e4958893a8f9325a44b291ef11e11f1e3cb83370d0a36ea3e2c5991eb9127e24f80fb0ec11f0e0f58b788f83300c85b93728f7f0c943decb5d1bc51ee63dc82e51a0a3f1c3158ef68f7334cc80e862b1e2d1d6e7d78ea905ca3fb229dc94f0f2e4b3c75840e19c1632a40708d4e889b013429d4437809a25ac0bf89ee845701343ad822a886b0134174817f086e08ac4d68435136d10de026844d0f7210dc4d5444d889a10ec4d447bb82162262082c25b02091ee602689b502fe2b1a3dbcf491fe208fc68a47b385da3bfa1a1c649064905fe1a1817e8bc300ec2f0840a86cf0d3c51b417f86ce05fc0c047af9e4a39ac1728efc8f57161c9b78e45078116f62a585bc8f374f0480644c5898a40f23ccc5690b2207642d7453b94de24ea153c4c908560a9c29d479199363e8c11f8cfc8ef73c9c1d0823f19e1197e2e4865e84ef1c2c13b41e78ada0ecc0f3477987121d96861917a8ec70594390475ba07e19d498346bf92ba24bc35f835714c51afe49790dd0d7d08ce11987fc8eaf08cc75640c38ef6030a38dc71b01851d4e3fa80c282d705ac061427f84fe030a3a8c2331e551bbe11986ee8a17142c061472584661f62383c23326a91bd61198bdc8daf08cc50646cd846635a2051c2330145052e119814a893b127406146c984664cb235bc23320e91a1e11991da84ef09dc061467b84664e82320c233211d147e119851e8c7b4c4c0614635a686030a305c23323c1181e11991448c0b48640614603a5ea030a300c2331b0917fe11987648bf708cc8d441fb846607ea2fcc233250917de11992228beb08cc83445f1846622222f5c2330f21177e11991e28bbb08cc89545d9846642aa2e6c23320e108be119822e8b8b08cc83541af846606ba2dfc2330c0d16ae11990588b0317dc061442f846640d212ec25d0185096612c80c28347068c061440b846641ea12dc25b0185095e12b80c284ab0954061425384a6030a128c2510185092e12580c2849b) (ReplayFast.packedGroup 6 0x53c04d8031000602f412d801f00aa016c072818d060a06ec28086710939063636e82b2827b00b419a8105813600b400180b1052202f4310813d222e071c2b7832b038a163446885ad0f021bfc91f8104827b0a4488b80bd013600c400180b10c42095412d926b038216344688275027a313c1728c42827b02f413f804d06ea17a40ef82891132274448184492592134435e409b806200b4148803902a22064016829102a200e401880b1017a188412a803703be04f417281b3031a16443158d0b19c2174c11a809b075a455c63e418d9df63b6c0c68cce836702f431c8efd017a000c31c81bf1ebd04f605880370522000c05e82c306ea188412a813d0c7206cc6a181bf816202f4310862a8367000c12e87ae827b04f47708cdb1e42063604c826f0f5904f60ef856f027a063491f8d2f19da30e41d68234827b16449444037800602c42b7825504b600dc0d982e51e6233f47d3813d1de106ce2b78ee31ef233c4793813d839e158c37e923e825305440854037800602f412e825b0c720892018c0310006097412d8e8e806300c400180371ebd04165ff82e517f100de1488031016200b400180bd06ea188412a825d04b6193c31c86030f9a041c40886a1256605440ef856f23ba498c056800105c6426c01b8d2c815b07dc6a340318162077c06e80030ade0954018923f0e061b9c05680991be60b946ff402d800602c42b7825504ba096c56d848d08f6077c018923f01321c0c37390a504ba000c12a847b04b62b6c2468099016215bc0ef923f0dfa1c444198291017a15bc0ef923f0e0a1c8c2d182c306ea188400f850b0d4e13c4891862b0b5a30e42c69317222e1544135400381620a4405e83750c421abc08280030c9e18e434a802d0ade063438287230a8a16b41d7858f0f4d00b670d82dd1c4d000e0d98105017a0a441ba86af016215bc12d8003027a1c1439180bd0752188412d85ad0b1a163c0ee8b9f0a5e187a001c1b3020a0a4405e83750d5e02c42b7862104aa0834016858d0b3e16b43bf87810e221bfc91f902f19ce000c696402d817a08340d9810505220dd435787e3016215bc2d183a904aa097412d82a903f206fc80d863b02523d84698901903ee0264076802d18d50aa67b08d31013248fc137d0a91065083608280b10ade06343828723213604140c687050e4606cc05e829106ea1abc3f180b10ade168c1d4862104ba096c2d685450b1a0ecc1d781f9037e083431d812903ee31ba106cfdb18ee0b740fb8ffc83f314bc30f8bec83bb02f410687e30b46097412d81bf2322445c1378e4d038906fe0e081bf0372223c0fc41b3820a02f4106829106ea1abc058856f0b46188412a825d04b609fc00081b3042216b42a281dd2136164413586ad249a12b496b826f063230bc1d98f0084d7193c31c8f1519b20dec7884219a46a48e43c241b38522097405885a304b60864109815104aa02f41ba86af020a00042b7869504d609ba000c56f0efe1e043be86ff031a48fc817813d19aa339c0008591036509be3f185a3017a0dd4310825b003e16b42a2858d075a127433593171d62088c2348107083e1982135c27f1711086605e820d020a0864189813b1399088e3f1935323ba19ac1378eb0843309fc19b89c71399077631085ad0a8a163c2c88eef1dce18ec1d78ee8827b063491f8cf6820b1f8c05885a304ba096c0ef81cf020a075c34a8ef2820b071c13f8219038e072462240b18522097412d827f016204f408281c703ba1f8c10c81c916f231740edc1db189107260e4927e84332e2434d8d4683bb071c10c826b05ca3ec45d88baf1eea351c0ee822318a909ae0e38bdf1f3e3fd45f081dd1a8e31c4111c039009e491a082c0b1027a02f4082822305ca09ac80e864f205109ae058813d020a088c1728d3904b63e7c12a8f65017a18840768b17204a18e48144223820a02c409e80bd04aa096c7e98d071eea3cec2ba8031013240bc37e871110663f4431c8fd484330b741758fd2820b02c409e8291017a0dd412a825b0d5e041411182dd1a0e3f047ba8f3b043202640c6863b0dfa3f747e842239f023f8c68a8f49031a02641bd86fd1fd21c4431d88331fe508667e38d071f820dec7ba420d803e142a0fcc01f00b2013c10c81b90dee23a4334849c8373005c00584df024d04163f180b1027a0a4405e801f04fe04145c481f900b601640dc849d0cd21a6c26341f98162074c81e813b039207120e9c27f01b5041608281c10393155c9a94105809e015405e83750d5e188412a825b0bd2041431d864f247a409c69d8f6725a22c5a082c0bd06ea095412d8105039209ac07287ba83930f547cc8cf91f2a1f54624413d817a097412d8649044602f400f859b093a192416183a904b607240e381bf24fe070425f805b027a074c34c8d9283a719c428086a30619072605e801f0b361274248864904ba07243cb87d903f21a8c6a341c9817a1924325829106ea1abc34c812983a61f4c7e640b1852202f41ba825504ba0c7c05886370c920aa40e481290d5e1a640e9c1d305ba343c1bd8fc483a73f9c1bd8d1a8253046c02687970f5e074c094831500ba0544106827113a6240c28b875883930aa405e864904ba07240ed87af0d323c1a154c0bd0c92097412d8223844a1a6429540b184b602c47ba82e505ba3e7c7c0825b0d2a))) (q (ReplayFast.packedGroup 6 0x4a60e38f771ee604f43ab86210b920fb42768f74821f3794305803b188601ac2c48e45017a182c01d8de526c6315c5878bf90cd608dc61d80af8d1204bc288406b801219040e3860b007600a40068a0b0b124dcc9b18129027a1d5c2e483ed07fa063416f806b1832310c62a8c5317f2043c11b8c590bea30ea035c2df07da18840a0806b1eea13b47b9406b8c420fb40df823701d206f4343806b1f823f1c6b083b1015d01ae276806b076a3efa0dfcd0709da340a0decf3b09da3ce20c6c6410c1600ec2ef8a0b025204f42e493630eae0ff41f68621038e00340c686610bea064c0dc81bb09da365c11b8c908377301c11b8bf28373366411b8c92832736a460484ed1b4d0636094813d0d8e4402094c5890bbe4dcc05e8009062a08bc1c3410da01a0e1a082c377192902f60aa85e90012177c2c485c507bd0026305800d0b124f0480693630cda063434a8129037202f43bd88030252282c05e8f2d06fe064c320818d040a07c40e3860b007600a42ef83731e5e312c7768f9d021a02641d980470b2215b4082800901520b3429e821f0ebd06e60dc824508cd06e667782391a7d06ce6598e57048a38520aac60b001a05520c6c60b001a04a43fc81558b121e6a0a7cb2918622f220a1c4ab217104a60978128827b1d449a9412f8a461d5c9a941298252177c0ba41299416190427d850d02524d8c3ab8751080e193c880833106f104a6305800d04524ee2082c641038e182c01d8a0b017a312c7cb8eed1f3a011c897856d076602a205ec60b00762fdc2ef8c89005200343208a0b19ee0dfc67d857126c6156c332866d19e2064c16f810d19e608140f88cf9199a02f40238591201a337c2e8821d2195036610193b6817b1b4c5058bf7050233da058c68509e102b60b7813b031617942218eb080e301c46ea409b81360bac16e8bb881372e041708b6a80b701c402d8de100e30bac16e8e2080b70b846ea4059979e0b945b7403793721ba406c874922a900ce85391d1025d00c637c8e2e805b0ecc03540018002074c81e800782760452002c9e3256227b2001c9c701b5000605e8003005a00142cf86370c7209743108001000e18ec1d4861f08220a441ba80310f2e1abc7678ccb1d963b0c07683af006615b401b402d84b6097405e80010006001c018829105860ea40e3802d0f86016401c804f24fa0724923879e80b330a40f48c24805b071c00f8b6324f22e742488059097e06e475d40058062000414880bd06ea095412e802d196e11ec73e86af1cea00cc02d864f0c9239dc0028e7880b7097412a802d00023a02016c00104ba016c76b825d0002016c6638291017a0dd475080311d5e0b8476a86af000e188412a864f0c923b1c0168ecc80b70644018800700020a4405e83750c42097413685d300b6332c65e8cbb0c920b846618cc90b1e1abc660837f0ada1ce42d682cf0efe1c44110405b800e000405e862104ba14d49dd403184fe016c5c4803080b7001c0018001052202f4310825504ba007c2488b4b10222c14591849d01d2167c2cd8b7d108a2c5a01bc3f308a900c6003800300020a4405e862104aa0974018869b0d2a02b46a381c7066a0cac02d859f006e3a0202dd117038900de6658c2b1dae026407487128063000c13f80311a8e12cc81e80da806300c405e8003052209fc7258e6702de061459b4031800e000c0008291017a0b0c1ba862104aa097432786490c721a840568d47038e0cd41959117038a16342d093a7187200c47628cc31cf214d47664031806200b473b8ec710ce3062018ccc9198e330465d8cb70ad6199c2e9837f03261ce2016c29f01da39d49098ebe800f000c0008291017a0dd4310825504ba096c5b28b67197239b474181911d2a193c32486391d163a34748858f0ba600b40188e930ad6199c35080ad1a8e308c0e383b501d61ce42d680070f061b7c842403184b6097405e83750522000465c8e950c9e3a2c3248e8d0c723a4434a802d95b61abc7448033000b0fcc0874003817a000c3248030800709740008ddd000602f400f850b0286000414882c306ea188412a825d04b6074c0b7813b03160c3c195805b1bc6193c31c8695005a00142a283ad187201c42c8803680e332d4731829f1cc9016e09d830f0a62168c3b088110072012c9668fff01ba01c424f83c104463a3c0ea8e5b196a1a0c731403184ba00046f140038b4600c400184b304fe40f459b403184fe096c12e82910062071c0eb876102a20cda018c0310002095412e8e6b1d021504752403184ba096c34a82111395000e05e801f0a16168c14882c30752097412d827f0aca1a943278639000604a419b8213007200c201bc5ad0ad615b47604031803e09fc03e8b368007168c0008291017a188412a825d04b6000c0e38213066a00b40028545075a4c5a002c7230e3e00147348e7d1d8e331c1348862800b00147328e5b0a6a32d2002c7230e3e1dfc388877d000a09c465b88631ced00b67498e6d1cba3a442b585910ac6461a001c29104ba096c13f833702a21d84432816f224d0006148825d0162168c12d809b005a00dc3b080030ade02f431080310c9e18e43dc80010b5a151484d8591076a30d2000c25d0b46096c3b080bd06ea0954959800080631ebc3158f5e805b00b4082813d00620cb40de4031827a00b4148810502aa) (q (ReplayFast.packedGroup 6 0x39a0d5c20b0835067e6c686d30d5905ee445817b111621f486e836110fd05ee440887a82a30cec85e4143915e1ac43bb804d118e0d5c45e90dd112a0d6445840c38d0a0cb409a84df0a26132481f87690b6645ec3968498816b12e425580c3016a057c28484f502ea036624992d2816b078c05a8509113d02d605a90770286036428284f5081a18340a886cb016a41dc19e41518a0a13d4206860d02a2196c19e415187ea2cb459883f1165d053e10082c08287096406184b709561f8c33d86aa81b321c406c860104b103664038b5b01b207bc8398b4b028605440f78aa501862efc0a78ba882a341cc5a581ef1016050e12b86c91bf208fc12940d98186124c25c84ab028600fc06c8822829f0b845e940d98286030c0ff8aa51b1a03620a1c4f50a1206ac28284f5016a41dc206814304ae202a0a1c0c3028612dc25c830f016a41dc33d814f17822ca45888b3f178a0fdc1d981211281053e0a7831b02f60544593417b85be0bdc59d4151816a41dc5d58b0d175e0fdc1d98940829f02d483b814f02a2048416f891f1755054605a907716822d1457f83f7076629d20a7c0b520ee2cb458f8121123d030e0fe80c3103e095c6fc86c90922124c16c87b50496094c11f8b4a818717c412c40b5833e02d40fe814e816b02d48bb84b50956067c38582030086206c1ec840109ea141450580c302a207c42c584910cee0894119849302f6094416c8b4b049629dc12a867516322e3c5ef8269008e071212ac8af11220edc5674225816a010c2c5819f0926049c19a92e8833f02d40cf870a829f02d42e6827f22ee141425a84f50956159c0a741d19416095a0cfc0b50b16124425b8677215d05ee8bb85090e41054625a84ab08de4bda0a7c3ef01860b1a06cc4b709561aaa05ac1d102a205ec01d80b50c16236406c814f04aa067c58f82ed166502d60a883ad0922124c12d8831000209445a582d9044a094c05a824a84b70544405417b895612d41eb817b0b961ada12ac14f16920bb45f3419f8bd209140a78b3d05da2e820bdc4f50a1205440bd84ab096a0f5c2bf83ad0922124c000825105b219dc5a5819f01ba0894125857104a602645094253963e2ccc1738b2684972d245f382e7176508965ec8b4105ce2eaa0cfc195095612d41eb83d30afe13d4284815102f600041288225169609fc02681d1033e0eb42dd85e723fa1b2c59a8ba317b62fac18e80991f95089631f85b90bcd05460ca85070a0a124c25a84f5095600fc093815107ae206c15e4151892600fc09384b71b1a02240a8861909e1074628484f503a2417c0bc41d183a200fc25a84ab07ae08049c241d1896a12ac0e883d70cf6092c12c8b4b075a2c845ad8b57016b026405a41d18a1213d40d5d05f02f5067e0cf8505096a13d4255840d11b217c401d9374833f0654284850509ea103400082530b020964907803f0a12483c2488493096a12ac3a9812703a24102073c2010d59003e00785ff04fd003e13f81ab001e039c0b9800f835609fc3ab82250b0a272400485f10816003c19882d9033d089622581ab84fe1d5c9a981ab04fe08b415c85f10eae0db427741ab84fe08942c281ab057228020c1c55f0691016e02d8182846b3d4c86b8f8a8467102c13f42298d46131c17f811483db07b41b441d58d8e122a036c06d06e208a40ea827e845301b41b88225a16a09fa110c1a709be0d4a036c37100da1944110827f057217e2111cfdf047e3442036c37100da084446c827e80db09fc0368371278908869e2827e80db09fc03682b70bf101b6111837104fe088411785f70bd636040368e328443088444f422386e209fc390822182d208a2036c42b00da412c0604205a6f608120d5c2110355084e785808a842300fc0b9420d8b561442102d05303f3148c09e41e98b0a00fc0d541e78bb616141a440a3a16a028c70c41dd981e06a400790a283af42dc27c41d58bfe38620e9c6590c9604a20e7c6150d9d07260f28b82838b07547ab41bf81b217820dec4510e8506ee21c873a8373425c0a0419b805e079a0c9c0d90d990636119825082ab1fdc130414b8c0e00020a0d1e504bd01ee03d806f027b029c0bc409d833619b404e412f82a2349a094ccbf04cd0416082825e823b007c0b2922123ba1572087ca31017e2a2a086d1e5020b194413240e784c618048f240e386ea1022070ccb11c8e03b470940bd81c202f463d80ed1a9102f607380e2815f068c133406b9c0e3bac652402d8296094a004c5df0b12182c3208a0b007602f4722806b26c619ac01681050012303458080af037504160e38dab027a1d5c31085c907da064a004c5df017a37949b1855b00120c54305800d020a181c0864105805a4d8c2ad8de5017a002418a8641038e282c2ef86210b92043c1f68757020a0e1c6e38dcb01d2176408e8d44821f19042e48621005a02f40e38a0b0bbe043c6e384ed1b95043e32085c90c4200b49b1866b00d6162472281c71416177c08784ed1686324411b80af1b2d043e01693630cd601ac2c48e450bbe06e45a380ae805b4d8c2ad8de5017a0024305800d05be00b4303900d074100b62ef8641141602f46f2936300120b7c08781290282071c31085c9025e1d5c0828fcf1f8603a4016412f8c8200242e48621141602f46f2936305be043c09481c707da06fc11b81550379) (ReplayFast.packedGroup 6 0x275a0b4c007066a137c10580890d4e464c04d90b7233e2cdc15c822c8137001c20c4065866a271c03680690bbe0192034c007138e01a412b867b1bea1ffa036c335000e4de43538207096101a6004806584fe2cda01ac22f041900b669081cb1f19003e036827f000e0dac003827f00da006c035800f0a4605e40b4802c803738dc70382451949001e032800306de01b413f8007003600244e486f5085e42cc01a401b80060dbc0ea801a80cb000c1b781d500060dbc036827f0946002404d818d00d201920dac17f036a01348f78675218a26520e8c01f009a0cbc085406580ca284204dc09b03a235fc16f8e2083a30b841768d74833314bc74b4121824206640e8817f12724ebc49441d1873e4a0c47d4121809a06d409084cd039e0e7c94190d91329073e090817f09d206420dac1b5039e0e7c1a08992839f05fc1ac8a8c836b25ec0bf8a3e833301340cc41ad9bba35ec1778e4e82bf1cfc0bf87c882a71afc4c6817f082d000e00180da8287445c8ee909280af2be41a28aa88007437400180570286054c53991bb15a1054e001805702863b644d88a6c82871bec49f4057800628bc0a186b100ae25e20a1c04d02860d2c4924143869636fc49140bf817e073a076c1911275038e3598a8c8177068c0aa40b398ba311461240b1865a02c201ac035070502b6546872915a100d621f8035036a0b8412287908137385c17a8d7680cb1ecc72a4059a0de00c2003c69f015a019405d809b000e0134349869d0d1e02cc2d2852900b2038c36586550b8e086408540e3813601342e486ca8167019405d809b009a363407140ad8d3e019400380b30d3a02b40b89183035a1a4c2d240ad80ca02cc00f80ad01760774000809b1c3a271c0538175034e03b46c6814d0106054c083842b0caa10dc40086931626088a076c0650176026c02680e38216195436540b3824a2f2a032c69300c9025e009855c80cb1a7c03240938ae20fdc2f987870165019604b80bb0136013436585c70b92038c04987270286019460940e3809a026c36585c9000e038c09281ad00b5038e04d80070b4a0c2c6c68161166d025e04d804d012e1b2c3479122812f02b4003809b0176016c02690770d9619542e480e3035a025c01f81d102be03b40fc40bb815a001c12b8693017501c602687b12682086c060807105ba083a10dc04d268208720eec57b0afe001c05dc69f00b502b6880809b800e09fc1b7806d013602b4349821a815b026c036836f04fe001c0048707043d001e349800704fe0dbc036809b044a06341178807047a02b4972866f1d6202ec1758240815b02b424d82ed03ba360a112c007013601b49dc827e833324ec0bf88fc8323013454791ef1599056e0ad81350229038629191730819001e00380da815b0bbc123400781c2001c349869f100e063405682d505a6156c00e8230815b14c405680f281c3013432b86ca800f0d0c0aa869f0d1e1a743498531009a363440380070d96165c26386550b92171c38581ad05564d9c005830b07564ad404b872701c22a5417681910cea18320c8c04d08261b140c840978286025c4718e530331088e2ab859725ca14a210fc33f02be09140e88b1482bf057c1f5409b86de19242454059813601645d3421d809a121c060875a83f30c5420a82ed05c236ca0f8c5230819077664282451b1507460e882ed05be3dea0e8cdad05c236820dac7f907062c2c11c8cc50809057e0af8d0d05be34620afc2ed05ce34020a9c09f02a904ce090817a8177090c17d408da66a01ee9a08077890e0304724402589be0cd429f4021912600843428b368043148482e801f004204cc0f8804d00f6054401280750c2e493c9ca9061009e01dc028889303ba06d426c852d1e16141459c80bb0852054c3ef8595011a0742012c01f004904ce00f81b509b2057c099802483e3007c0da852120ba013403d889f0da20b1c03a807f014d0776290804d24964bba0e8c9f313b60d844e741b5865a224c59b4151836a054446041b59126129a0d7d37b03f10546469835702a222e20d4c1252179054646088cf11a61ad40a88fad02f506660a18097115e1dbc46541919486064422088a080cb1e8c03288db00be25220c8c9f7113a27d2032c7a3086201940bd418f8cb61944451411f9d9e39ac0ec8c2a81531a9484a86a6813304846ca4097809a050c47640358ee21edc3fc8035012e2fec82f8d11047e3d0a04bc03501521fe43b88099023e08fc76e81ef0352152c84880971ab1047e66881ef0352309c6074099806a02a4017837f0ad21dc40c78591008e0a0404c81b505e6047c67185d1043a16fc0ee8d00823f00d4054804703b20ecc01787f9047e2b640f187371ae21b847a3806703320374036851e81531fe43b880a9047e3d140e88f4281531fe43b88d1319c6074411140998e1e1c8c3848731076612a42f78798806b1fe43b88f4b1a2e064404c8fdf20be07445fd8fe5076600ac1bf856d006a3fe46fc85df038e07bc6de8f05008e06bc38480a90e62047c1c741af808e16440c881b50a7a0bcc10f81af1f66077616582cd219500d67ef81d11fca15b433981f10d9206a46078dbd067e152c005803503ba1cbc179877d036a070478241f18766071c0f78f050b2216c40f1c3b30f021e0c39886df095202ac75a41c5951a46ec52c40e783fa)))) (q (q (ReplayFast.packedGroup 6 0x50e0008d648283000463f413380023d62090c0011ab504660008c3e822700046af40f7800234a2076c001201d039e000901081c7000478640e1800231a206dc0011f25003e007809481b340e405580f681a700043a38d1e8183000471940bb80020502059c001239d02b6000836a8153000485a40a58c8a186a050c00102e5026e0008de8812b000471e408d800238da043c0010ec501de000922e80e32a3c9908a8880b3000471a404d800238ea019c0011c31009635385c90d6e00040948657088d002600093c4800f04cc457400580724222001c1c30165000600080030066000c13f800506da0252002c00304fe282c00285df0c82002415c800701c208b2002c005000e01c40014007800609fc03b85f0800b0134001827f0002001c02c8601000a02347b64005809a000c13f8007010e009411b8004812b016419885f0806708ec019408d846e3eaa012c007010e36bc11b8024810f00040038f4f05da0bac1708d9f1d021bd47a040778572122a038c001000e0522026c007196500ce000800709d601c2012c007192e3262002c2ed1f0d000600089c7207a12e409b808701190006002800100ee09fc019817f0cea009409f81b4804b009447d403382fe009401884d121c212243588998806305fc4424005800205fc026897c800301dc13f8095004a26bc052809b015200041268007000a01b492a8a9b11ee001c01883150d0a009401990dd0d4a0e7c33981cf01c61d12019c4b303120e7c0e78a8d06ba2b42018c685081d001603b827f004a029404d8251000e001419585c301421294018400580ee09fc01280a904a2093400380ad023600cc88b8005246a4c32056c07704a2001c0568c030af60282056c07704a2001c34c87bc815301dc13f804d004a03b2052c07704fe013405280a9004a24ea054c0a500ee09fc0c840a580ee09fc052842505e601dc13f80ac814b009404a8077049a09fc35f892905d20d54215845308760e7c0a89215126d026e2268a6d14b2247426491ec80db01b481390230c4a3e8204ac07704a2001c012809523ba08c42ad848f0a490256012807704a20004126827f000e025432e85c101422b2486e80da812b187400e808d80ee094400387bd20da11ca043c1650a6205c404d4077a20201dc24790b280ef177403b836d070a016a03bc8690dae128a02cc007036500ce012827f000e00cc046887500b2025419b803080b300cc0468875004a001c02c869900ee1e84068407780660164046869910ea0eb4000800700ee395c6598de301a2390417e83f72656138202cc6850066023443a84db000e016203bc6850066023443a84db000e01dc02cc0590d5101de019808d077e1a1443a827f000e1a640898077171208a203bc0070066023443a84028067172c003807709b61a948d5827f006501ee093880f0082034a03bc08d02e205bc03b808700f501de2478007011a46ac012911723ba05c40b784db000209fc00f80c1046201dc0aa80bb26c60364093866b0222445405283270c0a14c48fa40a582862cda03bc2af055a01da046c4db004a09fc00f80070152123c55280a501821ab418a808d02be394460f81eb0241030626084f90b0e034a054c025000e02a2052c001000e0094843816b0072049c3d0817109b6123c05284190d5a149c8f3839123ea161c91940a5804a000413f8007062a02340a98e571ca218b409040a1800e253c9b98c02811b0094456407b82ea009498b8025000e2d840ba807b0002136c04681ab0d5a204410181550137179428885e323ba08c2046c00704fe01ec8d5803280f70094843407784fe0b1c0ba8001000e013403b832b235602343534077804a05d413f91dd0002007c003804d166e12040c280410986034c03d407180020552036d3891f4a188c3168fa880d3053c12c4021a19a0082032c17302ce05e2012c025000e4c3c0329383004b00944e38333065a2cda012c071000e12c40b0924d00da0194012887500d101c603280250c3201b6003803080cb019413f8025000e0ccc35386b726f21a04576855904fe001c35386b70f2d01960038aed138e2cda019c4c5166d009626f8007066a009401986a7220605741038c028067009419a8157000e01940c98025066a137c1948033129d0196003806d1b1a18bc032406d80e201b419a8025000e19b44a7407184fe0cd426f8025217e001c105862f166d01b6000802522f2007c03f80a7000e0cd426f806d0232009c1308227053218bc2d3406d804a0cd426f815a804b0cd400f800702e2048c0928221013600949d484b1110e440c8c8939f0732001c026848f0296467c0e88076804b026c00f83350442048c0b78171000e137c0268083011200948c889f10d524dbc0cf85c31c8a4dcc2478677029619ac0aa919f0f62029406085110f9e09e2012c6810d0a0b5c34084bd096e02240418007004a0cd400f806d00e2144405283e903ae0552036d36300d901c6340801f014217241e6868d0532175c03840a18d0a4a5a04dc33502de05c400384df01ce082c0d584b7097a026c05092e70a21028609280e7000e0cd41058171003e08840b7862f029a02840c5816881cf007c19a82210246001c26f8161275212c4443910323224e7c07390a7024a0e648b8835302e2007c026848f0cee052c335919f057a08b41f3843508fa) (q (ReplayFast.packedGroup 6 0x72c01780dd01fa050403d81cf02d20ecc0ec80670db61df40248630808b00b40a680090056011403480a3005a000404d811901fa041a04dc585049e094406e80fd08de070c0a1815322b21bbc1e5812104fa05d2022c14d0056161400480a301be001c022815700020294127846f0dde026c071828504f604ca071c0df0af20162052c0a3033501ee034802c808b1ea4015c14d0012028c03d802d011a00040718095033601140e58185031a09440ec80470056093c06e8463047e02940bf4045849e094406e80fd08c6011456c87370dc2039c0a1815303b23ad2073cad90e6e1b849c081c7048901160178141039e074402281d9047e02940bc40e3814601ec000802d0c8e196c0468009029a059c09781b501ce03dc071817703c6183a03dc02d00f6055e0ab802c801300b48398009005a07bc05182450bf6194c00041578402091208cc251005902ce1eb824e805b006c2ff80bb0166084c83c8213049e17fc0ab802d201606ac1d98118842702cc109846f08f228020abc0b30c96084c5008471048502ce2ff80bb141602cc2ff80bb0c0208e2059c0b30bfe0904500411982ae08dc08c41ab839608dc0d542418c920ce2059c0010bfe02ca109c0070036039434380ac83bb05ec2c941b988da093a0cdc14d00b20ecc0c8417b81d205520b4c1cb0336073a0b3c0e701c20764071412f81460892083c1430766070a03dc657012901ce15b826d0c2a0b52002c0050415019627a815e800b077411680a1007205ec12081690d0a001409781b900f601cc032808f013e04449c7926080f7059c1094065845a05a40508039020e0f0c1e7807b05b601920dcc17b014206e40c341eb8c9e09e20f4c5eb040e07a405d41dd820205ec05081b98bd607aa0bdc1b9042202ea0a8c12920ca02ea080c10101ca001a0a5c5c70b6e1a7434783ab0ac100061ea800080f311e41274007800e22ac0a8404d80f2093a003c00702f60544191809502961a5402688ae800f007c003868502a2008426f8161065a059c0b4814b1e160c840d788a123920772003c8af21fa046c85e800685ef124c2b0424384f202520eec24f115e237c0ee824285eb0e8c1274277a09a093a0cbc27f07b60b1206bc1970016005402a851880e304a413b863d010e035a007c00f00e101a60078068838b003c0e24151801e0542087c00f021d0bbe00784e48303003c0c042bf801e0afa163c00f058d0bb60078a7285d7003c56142e9801e2afa173c00f13390b960078a6885c7003c56042e1801e210216fc00f15890b760078aca85b3003c51e42d7801e24da16ac00f13d50b4e0078a8a859f003c4cf42cd801e29aa165c00f15a10b160078a8c8583003c49c42bd801e29b215cc00f15990ade00789f28567003c49a42ab801e24fa154c00f12110a6600789e28523003c52c4289801e2a22140c00f125109fe0078a8e84f3003c3654275801e28c2137c00f147509b600789ce84d7003c51f4269801e2902133c00f14510996007891084c7003c4d14261801e261212fc00f13410976007898a84b7003c4bb4259801e269a114c00f11f108160078a4482d7003c56a4117801e2a4a059ca0b0175028e50582290146045c10293348147282c059822902d6124433780a302bd05ae505816b25ca02ca051c503014508161148a0b040a045e0ae811703a90816114801f0d5e010404a8695040a01920b7c09503220554324864f00b20a7c060404d8cea01320b5c04d02de0bbc0b542298a4601ac114806b01420024019842f0d92177c6fa867b03fa40348ee84b109e108a65008651012901ae00d822900d5095e93a864d000300041274085810a093a12ac3d5049d0226044824e84a7466c127c24f153a09541278341148d093e12786e304a9093e449800f049e095c8b38dbf04a5095e12a8345152d0956007825504a6091c55b4255801e224c4cd8a871579094e54c8ae3001e0d1455c4251801e0b12127c6cb012909362d484510771092e01d812883bf05bc0a7812902aa192431c805902e615bc0ef87ad2422426a123d36b0141091600782c084870e2c0c84241801e0cda11fd2010c1d034e069808c8307154c0c1407b822201ea11ec6c90fad08ee69f8d6d01be31d2012c6a70c9a0092000c001150908e600090ce8037000400d406580020192016c001005908d600087e6831f00040c74233800208d2061c001018504f6000813c81470004051406b800201aa0e9c00103a502be00080ae840b0004102422d80023102108c001042108a600093ca821b00040864105800204120d7c001035d089600088cc8447000424a421f8002492a10ec001049d008e0008022843700047c2421980021c6a107c0011a9908360008d86841700042a441b9800206e2103c00104c507e6000939c83d7000431a4129800204a20eec00125d9075e000872083ab000490641d18002334a0e7c0011a41072e0008d1c838700046b141b5800240220d5c0011ea1064e0008f8883230004718418d8002400a0c2c0011e1105fe000900682f3000469241778002405a0bac0011acd05ce0008e3882e30004132416f800237620b5c0011af105a60008b5282cf00045aa415f800205e20aec00102ed056e0008f8a82af00045fe4155800232920a9c0011aad053e0008e06829b000460a414b800238920a4c00119e9) (ReplayFast.packedGroup 6 0x4c443b986ed006a0a6414a810b00be01bc05380f50856028c08981e9047101be00784d100e24c443b986ed006a0a6414a810b00be04fc0ba806f089e1c3462380f708b6043a038c533001e134401a829900be04fc0638175089e4db43b587730eda1cf4376878d00e209d40dd828b05a618f407b8169024a311a038d36d0ee61bb405c86630e1a03dc1438070824b188415085a9049a055c1ce8632818f09d401a8299001e029c33180f70c7a0b4c05f8116814f02e413b810e806b031c08b803501ee031c05382750526065c1448165223e046c291800f028a067481d876d0f1a1dac2298611017e18c416985e907c628640f881630281029e063800f006a03dc0a2819d20761dac3798453014e0cac12e80a10256046c13980e70249031e01a80f70546003c0a280c6835313dc8b94145912606a40a281168353029c195800f0646184a053c0c9052239ec5324035806a065c053800f1d0e067431e802103a2045a053c0c914b606cc1444035832e00d41448aa3069e28ca01ac1c50146148c0d485c906561a140e680f90372051c2138255098612d425d80fd010247e40538035037e04b20e6c1c50146148c00781a90cfa06749b687690f3a073408b81cf2092074616980bf04e9073e33e819d0a2e17a49a841cd835207140d9c67d0365071600780f7036e067481d876d0f1a1da43ce845303520cac99d85a301ee17b435d867304f21a9a0d4c1a901920a4414b88c5001d06ce010819c835306cc0ce4197801e065c0d480f70546031c0dbc893005506ce0648a65144e0d944498982835306a40cb80218042003a0d4d1670339069e1c582c4832f065c0ce915f0ed216cc00781a10589065e08b8893028b09741b28274824b03e41628533001e44d43b586f309a2065c0a28775071201743399037016503260db800f05e60712063c8c50339008606388c4801f032400780210339020e08d805d0105003e0078125036e028408d81a6801f03240d9801f09be04d41968685001e14c40b291750616012c0d4820b024616f4287808905f20194263400f819206cc007832d0415003e00f805d001e02249b6844f0ee61bb40e681cf024a003c4c791b11465073e03a81ae839b003c9b687730dda1dac39e844f016204940078993236228d2058c4cf07c20e2c33983bb0b4602c20e5c65b02d106ce0648161024a06dc52f8125036e36fc87e8a650236020a0d3d0fd14bd050e07b81190365049612382c48207327c33a811b07c200bc0ac40c9850238a449840c78056031c449819c818f00ac4e3802b00660a3c48790e914690316019802a8107137c063406f8a2e1f6a007c00f045a020a007c00f0142046c010819d21fa06dc0b08a5e801f0284092811b003e00840ce82c500de00040628289001e463c0d3802f01fa0a9c0a140c58142046c03782c5043600840ce852303ae06bc1538c630206101c1ba80c9071203dc6e782d2801f028408d819d0e9a10ac00780c5020501be1628021033a01bc04281af231e0a220e1c089275106de0db81c3068e28d20e1c3472376243a0dbc9c70f2506ce09e82f5028d06ae15780f6833b09fc1b38aae81f703ec0a3418d81f20bd40a54185a21616d20a1c14b0afa050a041c0830415060e17a842281bb03749de418181ba411a0bfc0dd08fd05e606e8f5482af03740ab408b81ba022a0bbc0dd0905035606e80d482eb0374409416981ba0b1a085c0dd057d001e08580068207040c00341218242001a03cc079000d0216042800682bf0ab400340c98192001a037c06f000d03160628006806700cc003402d805a001a038c37500e1043619a8220820b04340824157875a12120a9c3ad073105461d6839482970f64127414787a2093a0a1c3d3049d050622b824e827b11841274133878e093a097c3c9049d0486237824e823f0f0c127411d877a093a08cc5c7049d0206040824e82130e4c12741078b76093a07fc3c5049d03f61d3824e81f70e9412740f989b6093a07bc2430a660a6a075c11f039a079418840e78b96093a071c24f08ee001a065c475049d020e0418006815310cc8fd40a588d6093a04dce11183a03a4657409198222a540758ca080fb03fc0ff82be80f72e64103406988be093a033c51b03ce06ca024c789056500ce01980cb030d00ce02480330142008c085803900f901260168165113e090a019c165113e00cc12784790485011e0a881008067059444f8087075a11f40198047005a021c82d816502be02841d682d1004606dc01f91dd09ea02540a5819a808f00b401981650142021c1d682d1113e04a40e981eb044900ce050803901f60472017c4dd049d000e00181ed16f2076c614402d805a00ae01582ef030100b615a82bb01421b240168033056a17ac0b8402d8142021c15a82bb005a17c40db802e80670ad415d80330be2011a019c2bb01420ad4019865b047900ce15a82bb0312040c8ba905b014204240488033098612cc2e681fb07a1011e10e82b4805f194c15a802f01f24114022c381014100be0819241015100b62a9855f0046060c15a85fc8057299c0a381808013065429182110279000600085ff001100060aa800103f100260198001814600b401580010ca6095a000c0a3005a0464004867b00010026215802d050e067401585e9008a092438b878b029a00240e880470146))) (q (ReplayFast.packedGroup 6 0xda061c0b100e60d3c6df897a806f022401b40b180e60d441a68a51005200b41a680b10562030c3b387770cea45bc3b283e10712032c52540c380522922058c029005a1124227843d0c1a2bac06586750ef102a622480c0810700c403980a514a901ce052807304c602940b5836504d101ce014802d010601cc13784df0a2a457c10287690ee61ac41b185b30f3a1bb4133832d04d6030c33a8c9f07120e2c35c811b019600d401b83f701e20b62039c08300e60d941af82ec80e7020c01680a922be1dcc37687690b660d9422482cb09be0cb40618c9f07120e2c08d80cb006a00dc16e805d011212842738072815300a41b282ea8107097c01480d30ed61cf43b38749005a0b9c224825b04b202a41b082cf04c203448c780830161034626f805f01a1034e014802d22be0b9a018c03104520aac1b2826480db00fc036802d0356002c0ba822481a304d4297803501960634342832d0f561e7a062c1b5007e064a056c29d0059024e0bf80c080b30fdc0a4402d805a01ac0028041012a053c0aa8059018a001c0c880ad053e023406080930086173c0b940678052019c19c404980520122065c0f9028501de014823300ee41440694047808e410a064c0e701fa02ca063c12d01ed01c603880f680ab015407b40c583be03da012c02501ed02b60b780f6814f063c07b40a5a2ce03da04dc65f01ed024628580f6810f392c07b4085a5e203da03cc3a901ed01b632c80f680d3195407b405b8ca603da029c64f01ed010e32180f68083172407b402f858603da00cc62104f1004600c801101b900a6043802a80430684135401381f20082006c493024e21c2005c0410006038c034812f11264994107400380560104099811d01fe001c009800b0a9e161c0848003001a14c4115805b01a227540298b59098d003697281ac80070104009800b0a9601e40018043025e001c006812900aa196c84886211bc632cc72b85731bdd00360b2854b0c4204a402a86470cb601b411d800d01ae0702006c00d19ba350464082850c4d00362b990ed1e45002e020813d0372188403c8003008604cc0978007073604a4005800d0052191c157865b01aa00bc036911b0e0a1c8c40a80850ade16bc2c7902a810b15a42d7860f0b1a070479140138086004c0438176802701040a08013010901b66aa8c2b01be332a009c1650082154c084806d0972124c009818a80db1f7c003804101fe04bc08e8133008601e413c8587021201b42a981650e9e1462036c5530a9e107400980cd00da15840b480910f7a40c4068409181360854183809081370c04048c03321ed02162cc80a080f3100495980a08007010c0208133025e001c0e3809b00860104099811d025e03fc0038091000e010407f812f023a04cc0428007008204bc0998b070006071c021811d01fe03dc15080a500f102160e380850cb6000c5838079108a02965cd8b6503ca2c22042c1c70109026e3b081cb01d502460e381690cb602160f0888d00f22f8c0e48b1a80f30c0c9714043812a010403c82788083001c0508041010a05c402183ff02a102162c180908087028402081530a9a087c118402f9a7635ac06f8c728013027c02580d4800f45dc0048007222e0282003c0070b16010c017870b032a45dc0a981af01120d4c0fe801a800f1c2c021858b02be45dc0a9800680bf04f407b402d805a03da01fc65b01ed00ce0428893006640f409c813b0222130c0c3808f0bd63eec08a803f00be086424780d10cb609e2042c893010a00cc81e801f1d460c2401f810504f1021681e813b022a01ee913800e806740f409c8111138e00cc0c382f101a9014e345805280e3046409e818c80bf179402f4055855e069409440538d22016a023c2f7004d00be0a9802e806f45fc0594007810a0484003401b80a601c401b814d0036015404d804700f6383c6f386210daa195470682831d6d01ee01b862101d232b464e8271012a195475b8caa80a7011c0538070808f015404d801b008e053402987a902f601ea029c005029a015404d80f7015a2d345a7804707ba031436a80a500e20404073868f02f2014c00440c583ba0532056c0e90c4a32b203dc0ad006e01ea053c64f0da90296002801b0daa1a74350821680f737c46f386c1194101560388101106a1b5200dc07102021b5400d841d0c86175403d401b800a011c0fa814d013601c436a801b0c9e03dc02a814e812310041cb405581d218a4655401b82020154002804703ea0534038820700360f7404f81a5034603dc06a845b027a0e5c0bd900a80db01b432e80f680e30304048807101de001a051c4b30986051a04cc445089e0b8a048cbf51822420c00340718122001a02fd255084100de0e38004806b046407b4021820e03ea007c0c5036e067401082c500be067401b8289001e134493d876b0de600d404c829880df00e4050405fa266003c01a80c905221a1414c805f09ae01bc09f806902ea119407b82a100e2097409584d301460e240de87410db24202051c06f00d200dc14481a7001e00d414c805f00de04fc0348175182d01c62329161027606640b48b0880df045c01b8289006a0a64169806f01960fe407b406f806e459c0c04037801e00d414c805f00de067474380f70542224c12e812b00e2029422c803705a501c60379133033901be00784d100e2) (q (ReplayFast.packedGroup 6 0x5d2001c029000204fc052802d000a003404c80c100da006c01480a5005a00140068099000204fc00180c100da145c04a8029014a00b40028099000204fc060817f00c2010c029824b01ba0144025808502fa13dc286825b0eaa0572001c013001a00240018029005a02940028099018200a40078001027e00b40ba81ab027602940bf80530496459406e4003805200040168013001a0014004800f00c2029404c8c19000601a40cd4009801a004c0078001005a018409f800902ea0382007d2b9001d0026000802d001a0184070800900661ef2004c02d000204fc0068011002a068c00480dc803b000409f801f005900560148013000200b40068061014a001404c813f02fe31bc00e80151e32007e02781f303ee037401c80f2803b00a401680a5000a02640558d34802b00a4052802d001a05fc0e3801305e6001404c800109a2145c29c876b0e7a1d9c3a481ab1f360074216801505b90076000802d00c2001416c81b10b221e5200bc001005a0034030814c8027001400084d10a2e14e43b485b3027e0122006c00109a2145c29c87690b66068400b800d0002134401680050a2e14e43b485b30342004c00e8365017e097c34280f909fe1414002813b098e0bd416f401d8002134400285170a721da42d981a1002e0d8415e4017800a09aa006c00d0d62004a006c00d00be004c002801705b20d6c00740178002134401680050a2e14e43b485b306fa0082009c0050a2e000426885390ed216cc0d082ca801b00a400084d1000a145c29c87670f4a004c17082eb04de00341b2818304a60b9c06680cf0c121b0c33c8046802b00140168361059a3e6c145808705a9004e054802c801b00a4016800505d60ba41be826e801743840074005814a001402b8007800247bc0074005805a00049a687690b660684462828f14a20d14007400180020014016803702ea00c400f8007019600f40458009802a005c04b4007806e003401b805900e6003c35a8777122900160008005005201cc143800700120c54005805d005a01cc883936c801700a40398007005a113c052803109be05640128092801300c4164802900e600b40038001001201741a780588013240c13280630642304a003c00100b201cc018802d01f201c400491710016001c00682650106257a006c059001a0d3c16b400d80520164039834f0c2a0a94159400980020164004803700170aa41a78902801300d407c8001006200248ba815902c249a411a803501f21c2c5528255016600fc257400980e200d407c8001005a01cc0188531000e002438580b504aa351c01f8166801300040188009051a00cc0ea400981d600fc43b40078052112421e894a80030004005800d035600c40168007002602ec00e806f001100768ba833500ea01fc1858123011d004e003800b001a06ac011803102ca14c4101801322ea137c03a830b021a027c09880650b7a009410382f90122131a009c00b001a001c0d5803b005a002606e804b0179001e005800d0356010407c8089003a002400381a5040607cc0518147002613043558027040e167404d402780b201e404e800f061e132a004c031001600340d5801d0082059401680bb0252002401380a30315009e0148816803b00a40658007102e04a2006c02900b201cc016800d00ee1124227808905660d3c489400d83fe031c117800d014e03b2006c02900e600b4224844f087a02244a582f50e49002e000800d003a019c00580530495007601f807d0039002e00680010016017c018802d00ce014c0948203004e0c2c0d480dd00a2012c0424027800200b4005805f0062009488b80dc804b04c40b68184801b000400580310356008c006813100fe02840b68123012d003600081ab001a02bc0d18039005e014c3de937308e50036018800b00be000401680dd0272012c0c44001805a00040d5801a8017002c0008031001a04c409b8044803b016c3eb400d805200c4052802d02fe070c00580f90a620004040812f023e00340198681003a182c34593530fad0076000801d041200fc012401d8d0a019c0298691041a088c16083171245003600684c6801700a4052802d02fe03e4020800b004e070c00e84b5092621c41c080b2804f002c07c80410062130c09b8131008a02ca00ec029003a06ac01180a5008200b40bf804d01f200c4298802700aa027c103809100a6131c05b84af214e01ea02ac0310356008c07c8531005a02341038055044e13e4263811f01c902360d5802301f20104016809100a6023426384af033e4b42013c0290356008c052802d02fe009c06a80af0102014c968401d805200c4052802d02fe0104026801d02ca00b406a818a811b06ac01180f9005a04a40488053098e047c36a404d81f2013407e80c90006052a02ec2b30dd60b0202cc05d00b20aaa02ec029006201641658073005a0bac22491b30ee61bb43b485b322ea02e4081867500ba0f8410280f501120a2c15b40598062271c014808d121601cc016895107f606ac48c828f00b10236014895100e600b48af80838ee61cac056405980e600b422480db02b6002c02980c500b20232039c0a5006e1cd44ad4047805a0bd407c8071019600f40234037938e00c60188083005202c4016807309be030c4d9915f0ee61cac056896d00820cd44de867521fa1d941f0811b0712) (ReplayFast.packedGroup 2 0xac44980950032001400084d1000619cc0054005800a02940034003800a02940018007800e0ae2001c029001a000c000802d00c2134400285170a721dac379914b05ca1bac15e4003800200b400680610026000c06c828700d5000e0068001027e00b40018017003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22393 : (runProg 6 (evenMask 217) (s22393,get4 s22393 0) p22393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4356,(R Z7776 u30 30),(R u1 Z3 1)⟩,⟨Z1028,Z5408,Z1028,Z1028⟩,⟨Z1981,(R (R Z6730 u64 64) u70 70),Z1981,Z1981⟩,⟨Z2783,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z183,(R Z4740 u93 93),Z183,Z183⟩,⟨(R u31 Z1163 31),Z5698,(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2098,(R (R Z6900 u64 64) u70 70),Z2098,Z2098⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7422 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4936 u127 127),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨(R u109 Z2320 109),(R Z6982 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,Z7524,Z3491,Z3491⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5234 u87 87) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6344,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3794,Z7647,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4476,(R Z7842 u64 64),(R u65 Z30 65)⟩,⟨Z1063,(R Z5472 u127 127),Z1063,Z1063⟩,⟨Z2043,Z6779,Z2043,Z2043⟩,⟨Z2840,(R (R Z7351 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z233 65),Z4794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1220,(R Z5728 u93 93),Z1220,Z1220⟩,⟨(R u43 Z2214 43),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3097 124),Z7441,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4994,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1424 26),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7004 u30 30) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3569,Z7564,Z3569,Z3569⟩⟩,⟨⟨Z906,(R Z5271 u106 106),Z906,Z906⟩,⟨Z1807,Z6486,Z1807,Z1807⟩,⟨(R u113 Z2617 113),Z7227,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3876,(R Z7681 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4558,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R Z5546 u87 87),Z1107,Z1107⟩,⟨Z2060,Z6815,Z2060,Z2060⟩,⟨Z2873,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z320,(R Z4849 u93 93),Z320,Z320⟩,⟨(R Z1249 u87 87),Z5763,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2238 107),(R Z6939 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7472,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z579,Z5021,Z579,Z579⟩,⟨(R u31 Z1574 31),Z6206,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2484 u80 80),(R (R Z7035 u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3660,(R Z7587 u64 64),Z3660,Z3660⟩⟩,⟨⟨(R Z985 u87 87),(R Z5306 u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,Z6542,Z1867,Z1867⟩,⟨(R u124 Z2665 124),(R Z7256 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨(R Z4068 u87 87),Z7713,(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨Z159,(R Z4646 u127 127),Z159,Z159⟩,⟨(R Z1144 u70 70),(R Z5658 u93 93),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2081,(R Z6847 u64 64),Z2081,Z2081⟩,⟨Z2891,(R Z7402 u30 30),Z2891,Z2891⟩⟩,⟨⟨Z356,Z4879,Z356,Z356⟩,⟨(R u26 Z1311 26),Z5807,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2299 45),(R Z6960 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩,⟨⟨(R Z617 u80 80),(R Z5194 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u31 Z1590 31),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u113 Z2518 113),Z7123,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3722,(R Z7617 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1003,(R Z5362 u127 127),Z1003,Z1003⟩,⟨(R u45 Z1904 45),Z6684,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4228,(R Z7739 u30 30),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4378 u87 87) u93 93),(R (R Z7781 u30 30) u64 64),(R u1 Z18 1)⟩,⟨Z1032,(R Z5422 u87 87),Z1032,Z1032⟩,⟨(R Z1992 u70 70),Z6752,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2787,(R (R Z7336 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z187,Z4747,Z187,Z187⟩,⟨Z1206,(R Z5709 u93 93),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6905 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z7427,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z404 u80 80),Z4942,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1407 u95 95),Z5982,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2324 109),(R Z6988 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R Z7532 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z5257 u127 127),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1731,Z6364,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7193 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3826,(R Z7653 u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4510 u127 127),(R Z7848 u64 64),Z35⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5522 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2048,Z6788,Z2048,Z2048⟩,⟨Z2847,(R (R Z7356 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z251,(R Z4814 u87 87),Z251,Z251⟩,⟨Z1224,(R (R Z5738 u93 93) u106 106),Z1224,Z1224⟩,⟨(R u43 Z2225 43),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3101 124),Z7447,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z512,(R Z5002 u93 93),Z512,Z512⟩,⟨Z1447,(R Z6062 u70 70),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3616,Z7568,Z3616,Z3616⟩⟩,⟨⟨(R Z931 u90 90),Z5278,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),(R Z6498 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,Z7233,Z2647,Z2647⟩,⟨Z3884,(R Z7686 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1121 u30 30),(R (R Z5565 u87 87) u127 127),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2064,Z6824,Z2064,Z2064⟩,⟨Z2877,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z333,(R Z4855 u93 93),Z333,Z333⟩,⟨(R u26 Z1255 26),Z5770,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2243 43),(R Z6944 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3309 124),Z7477,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z5028 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u31 Z1578 31),Z6218,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u49 Z2505 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3680,Z7592,Z3680,Z3680⟩⟩,⟨⟨Z990,(R Z5326 u127 127),Z990,Z990⟩,⟨Z1876,Z6554,Z1876,Z1876⟩,⟨(R u124 Z2672 124),Z7281,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z4092,Z7720,Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z165,(R Z4672 u127 127),Z165,Z165⟩,⟨Z1149,Z5664,Z1149,Z1149⟩,⟨Z2085,(R (R Z6855 u30 30) u64 64),Z2085,Z2085⟩,⟨(R u113 Z2921 113),Z7408,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z365,(R (R Z4893 u106 106) u127 127),Z365,Z365⟩,⟨(R u26 Z1321 26),Z5819,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2306 45),(R Z6966 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,Z7506,Z3392,Z3392⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5202 u106 106),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u31 Z1630 31),Z6306,(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u49 Z2523 49),Z7160,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3759,Z7628,Z3759,Z3759⟩⟩,⟨⟨Z1007,(R (R Z5372 u93 93) u127 127),Z1007,Z1007⟩,⟨(R u109 Z1936 109),Z6696,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2734,Z2734⟩,⟨(R Z4250 u127 127),Z7754,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4388 u87 87),(R (R Z7790 u30 30) u64 64),(R u65 Z22 65)⟩,⟨Z1037,(R Z5427 u87 87),Z1037,Z1037⟩,⟨Z1996,(R (R Z6767 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2796,(R (R Z7340 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z191,(R Z4773 u93 93),Z191,Z191⟩,⟨Z1210,(R Z5713 u93 93),Z1210,Z1210⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6910 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3085 124),Z7431,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4969 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u95 95),Z5990,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z6992 u30 30) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3517,Z7549,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5261 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,Z6450,Z1769,Z1769⟩,⟨(R u49 Z2579 49),Z7215,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3831,(R Z7658 u30 30),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4520 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5532 u87 87) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2052,(R Z6797 u30 30),Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R (R (R Z7363 u16 16) u30 30) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z270,(R Z4821 u87 87),Z270,Z270⟩,⟨Z1241,(R (R Z5749 u93 93) u127 127),Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7451,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5011 u93 93) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1457 124),(R Z6086 u70 70),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7021 u64 64) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3633,Z7576,Z3633,Z3633⟩⟩,⟨⟨Z958,(R Z5286 u106 106),Z958,Z958⟩,⟨Z1850,Z6516,Z1850,Z1850⟩,⟨(R Z2652 u60 60),Z7238,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨(R Z3996 u87 87),Z7692,(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4592,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,(R (R (R Z5576 u87 87) u106 106) u127 127),Z1126,Z1126⟩,⟨Z2068,(R Z6828 u64 64),Z2068,Z2068⟩,⟨Z2881,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z347 u87 87),Z4864,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1270,(R (R Z5778 u106 106) u127 127),Z1270,Z1270⟩,⟨(R u43 Z2249 43),(R Z6949 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3322,Z7484,Z3322,Z3322⟩⟩,⟨⟨Z605,(R Z5035 u127 127),Z605,Z605⟩,⟨(R u31 Z1582 31),(R (R Z6254 u16 16) u80 80),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u113 Z2509 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3688,(R Z7598 u30 30),Z3688,Z3688⟩⟩,⟨⟨Z994,(R Z5332 u87 87),Z994,Z994⟩,⟨Z1884,(R Z6568 u64 64),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨(R Z4120 u127 127),Z7724,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4692 u106 106) u127 127),Z173,Z173⟩,⟨Z1155,Z5668,Z1155,Z1155⟩,⟨Z2090,Z6876,Z2090,Z2090⟩,⟨Z2942,Z7413,Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4921,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5834 u127 127),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2312 45),(R Z6971 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,Z7510,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z716 78),Z5217,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1666,Z6326,Z1666,Z1666⟩,⟨(R u49 Z2528 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3763,(R Z7634 u30 30),Z3763,Z3763⟩⟩,⟨⟨Z1017,Z5378,Z1017,Z1017⟩,⟨Z1955,(R Z6712 u64 64),Z1955,Z1955⟩,⟨(R u62 Z2754 62),(R (R Z7320 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R Z4272 u93 93),Z7759,(R Z4272 u93 93),(R Z4272 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4408 u87 87),(R Z7822 u64 64),(R u65 Z26 65)⟩,⟨Z1041,(R Z5454 u93 93),Z1041,Z1041⟩,⟨Z2021,(R (R Z6773 u16 16) u80 80),Z2021,Z2021⟩,⟨(R Z2836 u87 87),(R (R (R Z7344 u16 16) u30 30) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4785 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1216,(R Z5720 u93 93),Z1216,Z1216⟩,⟨Z2177,(R (R Z6916 u64 64) u70 70),Z2177,Z2177⟩,⟨(R u124 Z3093 124),(R Z7435 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z455,(R (R Z4978 u87 87) u127 127),Z455,Z455⟩,⟨(R u26 Z1415 26),Z6022,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2334 45),(R Z6999 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,(R Z7556 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5267 u93 93) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1781 u106 106),Z6468,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2604 113),Z7222,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3868,Z7673,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R (R (R Z5541 u87 87) u93 93) u127 127),Z1099,Z1099⟩,⟨Z2056,Z6806,Z2056,Z2056⟩,⟨Z2868,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z300,Z4839,Z300,Z300⟩,⟨Z1245,Z5756,Z1245,Z1245⟩,⟨(R u107 Z2234 107),(R Z6934 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7457 u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5015 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u31 Z1477 31),Z6122,(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7029 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3649,Z7581,Z3649,Z3649⟩⟩,⟨⟨Z972,(R Z5297 u127 127),Z972,Z972⟩,⟨Z1862,Z6528,Z1862,Z1862⟩,⟨Z2660,(R Z7247 u64 64),Z2660,Z2660⟩,⟨Z4016,(R Z7701 u30 30),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4618 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R Z5653 u93 93),Z1134,Z1134⟩,⟨Z2077,Z6836,Z2077,Z2077⟩,⟨Z2885,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z351 u87 87),Z4872,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5791,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2275 107),(R Z6956 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3339,(R Z7488 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z613 u80 80),Z5047,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u31 Z1586 31),(R (R Z6274 u16 16) u80 80),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u113 Z2513 113),Z7097,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3712,(R Z7602 u30 30),Z3712,Z3712⟩⟩,⟨⟨Z999,(R Z5352 u93 93),Z999,Z999⟩,⟨Z1888,Z6646,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4208,(R Z7729 u64 64),Z4208,Z4208⟩⟩⟩,⟨⟨⟨Z177,(R Z4720 u127 127),Z177,Z177⟩,⟨(R u31 Z1159 31),(R Z5681 u106 106),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2094,(R Z6883 u64 64),Z2094,Z2094⟩,⟨Z2999,Z7418,Z2999,Z2999⟩⟩,⟨⟨Z385,Z4927,Z385,Z385⟩,⟨(R u31 Z1366 31),(R (R Z5856 u106 106) u127 127),(R u31 Z1366 31),(R u31 Z1366 31)⟩,⟨(R u109 Z2316 109),(R Z6977 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,Z7517,Z3464,Z3464⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z5226 u87 87),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R (R Z1676 u80 80) u95 95),Z6334,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2549 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3769,Z7640,Z3769,Z3769⟩⟩,⟨⟨Z1024,(R Z5389 u127 127),Z1024,Z1024⟩,⟨Z1964,(R Z6720 u70 70),Z1964,Z1964⟩,⟨Z2773,(R (R Z7325 u16 16) u80 80),Z2773,Z2773⟩,⟨(R Z4328 u93 93),Z7764,(R Z4328 u93 93),(R Z4328 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4368 u127 127),(R Z7777 u30 30),(R u1 Z4 1)⟩,⟨Z1029,(R Z5411 u127 127),Z1029,Z1029⟩,⟨Z1983,(R (R Z6732 u16 16) u80 80),Z1983,Z1983⟩,⟨(R Z2784 u126 126),(R (R Z7332 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z184,Z4742,Z184,Z184⟩,⟨(R u31 Z1166 31),(R Z5701 u127 127),(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨Z2099,(R (R (R Z6901 u16 16) u70 70) u80 80),Z2099,Z2099⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7423,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4938 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1394,(R (R Z5966 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u109 Z2321 109),(R Z6985 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,Z7526,Z3495,Z3495⟩⟩,⟨⟨(R Z772 u80 80),(R Z5247 u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6346 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z7190,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3799,Z7648,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4488,(R Z7845 u64 64),(R u65 Z31 65)⟩,⟨Z1064,(R (R Z5498 u106 106) u127 127),Z1064,Z1064⟩,⟨Z2044,Z6781,Z2044,Z2044⟩,⟨Z2841,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z237 65),Z4795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1221,(R (R Z5731 u93 93) u127 127),Z1221,Z1221⟩,⟨(R u43 Z2222 43),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3098 124),Z7442,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4996 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1425 26),(R Z6042 u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7005 u30 30) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3613,(R Z7565 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z921,Z5272,Z921,Z921⟩,⟨(R u107 Z1815 107),(R Z6490 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z7228,Z2628,Z2628⟩,⟨Z3878,Z7683,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5547 u87 87),Z1108,Z1108⟩,⟨Z2061,Z6818,Z2061,Z2061⟩,⟨Z2874,(R (R Z7383 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z328,(R Z4851 u93 93),Z328,Z328⟩,⟨(R Z1250 u87 87),(R Z5767 u127 127),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2239 107),(R Z6941 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3232 u64 64),(R Z7473 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z5022,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u31 Z1575 31),Z6208,(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R Z2486 u80 80),(R (R Z7036 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3671,(R Z7588 u30 30),Z3671,Z3671⟩⟩,⟨⟨Z986,(R Z5309 u127 127),Z986,Z986⟩,⟨Z1870,Z6548,Z1870,Z1870⟩,⟨(R u124 Z2669 124),(R Z7261 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨(R Z4080 u93 93),Z7714,(R Z4080 u93 93),(R Z4080 u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R Z4648 u127 127),Z160,Z160⟩,⟨(R Z1145 u70 70),(R Z5659 u93 93),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2082,(R Z6849 u30 30),Z2082,Z2082⟩,⟨Z2892,Z7404,Z2892,Z2892⟩⟩,⟨⟨Z357,(R Z4882 u127 127),Z357,Z357⟩,⟨(R u26 Z1315 26),(R Z5810 u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2300 45),(R Z6961 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩,⟨⟨(R u45 Z634 45),Z5196,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u31 Z1591 31),Z6296,(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u113 Z2519 113),(R Z7138 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3739,(R Z7622 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z1004,(R Z5363 u93 93),Z1004,Z1004⟩,⟨(R u109 Z1918 109),(R Z6686 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨(R Z4232 u106 106),Z7749,(R Z4232 u106 106),(R Z4232 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4380 u87 87) u93 93),(R Z7782 u30 30),(R u65 Z19 65)⟩,⟨Z1034,(R Z5423 u87 87),Z1034,Z1034⟩,⟨(R Z1993 u70 70),Z6754,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2790,(R (R Z7337 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z188,(R Z4750 u127 127),Z188,Z188⟩,⟨Z1207,(R Z5710 u93 93),Z1207,Z1207⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6906 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3079 124),Z7428,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4951 u127 127),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1408 u95 95),Z5984,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2325 109),(R Z6989 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,(R Z7534 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z776 u95 95),(R Z5258 u93 93),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1742,Z6382,Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z7198,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3827,(R Z7654 u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4512 u127 127),(R Z7850 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5526 u87 87) u106 106),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2049,(R Z6792 u64 64),Z2049,Z2049⟩,⟨Z2852,(R (R Z7358 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z263,(R (R Z4815 u87 87) u93 93),Z263,Z263⟩,⟨Z1238,(R (R (R Z5742 u93 93) u106 106) u127 127),Z1238,Z1238⟩,⟨(R u107 Z2226 107),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3102 124),Z7448,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5006 u93 93) u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1448 124),(R Z6064 u70 70),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7017 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3619,(R Z7569 u30 30),Z3619,Z3619⟩⟩,⟨⟨Z932,Z5280,Z932,Z932⟩,⟨Z1833,Z6506,Z1833,Z1833⟩,⟨(R Z2649 u60 60),Z7234,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3885,(R Z7687 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4576,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R (R Z5571 u87 87) u127 127),Z1122,Z1122⟩,⟨Z2065,Z6825,Z2065,Z2065⟩,⟨Z2878,(R (R Z7388 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z335,(R (R Z4858 u93 93) u127 127),Z335,Z335⟩,⟨(R u26 Z1257 26),(R Z5773 u127 127),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2244 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7478 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),Z5029,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u31 Z1579 31),(R (R Z6242 u16 16) u80 80),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u113 Z2506 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3682,Z7593,Z3682,Z3682⟩⟩,⟨⟨Z991,(R Z5328 u87 87),Z991,Z991⟩,⟨Z1878,Z6556,Z1878,Z1878⟩,⟨(R u124 Z2674 124),Z7283,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z4096,Z7721,Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z166,(R Z4676 u106 106),Z166,Z166⟩,⟨(R u31 Z1150 31),Z5665,(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨Z2086,(R Z6868 u64 64),Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R Z7410 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z366,Z4894,Z366,Z366⟩,⟨(R u26 Z1322 26),(R Z5822 u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2309 45),(R Z6967 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3395,Z7507,Z3395,Z3395⟩⟩,⟨⟨(R u109 Z657 109),Z5203,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6308,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7166 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3760,(R Z7629 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z1008,Z5375,Z1008,Z1008⟩,⟨Z1939,(R Z6698 u64 64),Z1939,Z1939⟩,⟨(R u62 Z2748 62),(R (R Z7316 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨(R Z4252 u127 127),Z7756,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u87 87),(R Z7792 u30 30),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5430 u87 87) u127 127),Z1038,Z1038⟩,⟨Z2017,(R (R Z6769 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2797,(R (R Z7341 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z192,Z4774,Z192,Z192⟩,⟨Z1211,(R (R Z5716 u93 93) u127 127),Z1211,Z1211⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6912 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3089 124),Z7432,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4971 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1412 u95 95),Z5992,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2330 45),(R Z6994 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3519,Z7552,Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5262 u93 93) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,Z6454,Z1773,Z1773⟩,⟨(R u49 Z2588 49),Z7216,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3854,(R (R Z7659 u30 30) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4524 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z5534 u87 87) u93 93),Z1095,Z1095⟩,⟨Z2053,Z6801,Z2053,Z2053⟩,⟨(R Z2865 u64 64),(R (R (R Z7364 u16 16) u30 30) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4822 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1242,Z5753,Z1242,Z1242⟩,⟨(R u107 Z2230 107),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7452 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u107 Z547 107),Z5012,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1458 124),(R Z6094 u70 70),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2435,(R Z7025 u70 70),Z2435,Z2435⟩,⟨Z3635,(R Z7577 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z959,(R Z5291 u127 127),Z959,Z959⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨(R Z2653 u60 60),Z7242,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z4004,Z7693,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4600 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R Z5577 u87 87),Z1128,Z1128⟩,⟨Z2069,Z6832,Z2069,Z2069⟩,⟨Z2882,(R (R Z7392 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z348,(R Z4867 u127 127),Z348,Z348⟩,⟨(R (R Z1301 u90 90) u93 93),Z5779,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2251 43),(R (R Z6950 u30 30) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,(R Z7485 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z606,Z5038,Z606,Z606⟩,⟨(R u31 Z1583 31),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u113 Z2510 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3690,(R Z7599 u30 30),Z3690,Z3690⟩⟩,⟨⟨Z995,(R Z5335 u87 87),Z995,Z995⟩,⟨Z1885,(R Z6594 u30 30),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4192,Z7725,Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z174,Z4696,Z174,Z174⟩,⟨(R u31 Z1156 31),(R Z5671 u127 127),(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2091,(R Z6877 u64 64),Z2091,Z2091⟩,⟨Z2946,(R Z7414 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R Z4923 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R (R Z5842 u106 106) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6972 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7511 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z5221 u127 127),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1669,Z6328,Z1669,Z1669⟩,⟨(R u49 Z2529 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3764,Z7636,Z3764,Z3764⟩⟩,⟨⟨Z1018,(R Z5381 u127 127),Z1018,Z1018⟩,⟨Z1956,(R Z6714 u70 70),Z1956,Z1956⟩,⟨Z2757,(R (R Z7321 u16 16) u80 80),Z2757,Z2757⟩,⟨Z4284,Z7760,Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4420 u87 87) u127 127),(R Z7831 u64 64),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5458 u93 93) u106 106),Z1044,Z1044⟩,⟨Z2029,(R (R Z6775 u16 16) u80 80),Z2029,Z2029⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7346 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4789,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1217,(R Z5721 u93 93),Z1217,Z1217⟩,⟨Z2178,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3094 124),Z7437,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z459,(R Z4991 u93 93),Z459,Z459⟩,⟨(R u26 Z1416 26),(R Z6026 u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7000 u64 64) u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5268,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1782 u106 106),Z6474,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2605 113),Z7223,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3873,(R Z7677 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4550 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z5543 u87 87),Z1101,Z1101⟩,⟨Z2057,Z6807,Z2057,Z2057⟩,⟨Z2869,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z308,Z4841,Z308,Z308⟩,⟨Z1246,Z5757,Z1246,Z1246⟩,⟨(R u107 Z2235 107),(R Z6935 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7459 u30 30),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z5016,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1559 78),Z6178,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7030 u64 64) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3653,Z7583,Z3653,Z3653⟩⟩,⟨⟨Z982,(R Z5299 u106 106),Z982,Z982⟩,⟨Z1863,(R Z6530 u64 64),Z1863,Z1863⟩,⟨(R u124 Z2662 124),(R Z7248 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z4032,(R Z7703 u30 30),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4620 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R Z5655 u93 93),Z1136,Z1136⟩,⟨Z2078,(R Z6838 u64 64),Z2078,Z2078⟩,⟨Z2886,Z7398,Z2886,Z2886⟩⟩,⟨⟨(R Z352 u87 87),(R Z4875 u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1306 u93 93),Z5792,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6957 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),(R Z5050 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u31 Z1587 31),(R (R Z6278 u16 16) u80 80),(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u113 Z2515 113),(R Z7098 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3713,(R (R Z7604 u30 30) u64 64),Z3713,Z3713⟩⟩,⟨⟨Z1000,Z5353,Z1000,Z1000⟩,⟨Z1889,(R Z6650 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4212 u93 93),(R Z7731 u64 64),(R Z4212 u93 93),(R Z4212 u93 93)⟩⟩⟩,⟨⟨⟨Z178,Z4734,Z178,Z178⟩,⟨Z1160,(R Z5686 u127 127),Z1160,Z1160⟩,⟨Z2095,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2095,Z2095⟩,⟨(R u43 Z3011 43),Z7419,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z386,(R Z4931 u106 106),Z386,Z386⟩,⟨(R u31 Z1371 31),(R (R Z5859 u106 106) u127 127),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u109 Z2317 109),(R Z6978 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3467,Z7519,Z3467,Z3467⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5229 u87 87) u106 106),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1677 u80 80),Z6336,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3773,Z7641,Z3773,Z3773⟩⟩,⟨⟨Z1025,Z5393,Z1025,Z1025⟩,⟨Z1967,(R Z6721 u70 70),Z1967,Z1967⟩,⟨Z2776,(R (R Z7327 u16 16) u80 80),Z2776,Z2776⟩,⟨Z4340,(R Z7765 u64 64),Z4340,Z4340⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4374 u87 87),(R Z7778 u30 30),(R u1 Z8 1)⟩,⟨Z1030,(R Z5414 u127 127),Z1030,Z1030⟩,⟨Z1990,(R Z6747 u64 64),Z1990,Z1990⟩,⟨(R Z2785 u126 126),(R (R Z7333 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z185,Z4743,Z185,Z185⟩,⟨Z1167,(R Z5704 u127 127),Z1167,Z1167⟩,⟨Z2100,(R Z6902 u70 70),Z2100,Z2100⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7424,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z402 u70 70),Z4940,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1395,Z5970,Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R Z6986 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,Z7527,Z3496,Z3496⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z5248,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6348 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z7191,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3800,Z7650,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4492 u106 106),Z7846,(R u65 Z32 65)⟩,⟨Z1065,(R Z5502 u127 127),Z1065,Z1065⟩,⟨Z2046,Z6783,Z2046,Z2046⟩,⟨Z2844,(R (R (R Z7353 u16 16) u30 30) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z239 65),(R Z4798 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1222,(R Z5734 u93 93),Z1222,Z1222⟩,⟨(R u43 Z2223 43),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3099 124),(R Z7443 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z496 78),Z4997,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1427 26),(R Z6044 u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7006 u30 30) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3614,(R Z7566 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z922,Z5273,Z922,Z922⟩,⟨(R u107 Z1818 107),Z6494,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2634,(R Z7229 u30 30),Z2634,Z2634⟩,⟨Z3880,(R Z7684 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z5550 u87 87) u127 127),Z1111,Z1111⟩,⟨Z2062,Z6819,Z2062,Z2062⟩,⟨Z2875,(R (R Z7384 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z330,(R (R Z4853 u93 93) u106 106),Z330,Z330⟩,⟨(R Z1251 u87 87),(R Z5768 u106 106),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2240 107),(R Z6942 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3307 124),Z7474,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z587 u16 16),Z5024,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u31 Z1576 31),Z6214,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u49 Z2490 49),Z7049,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3672,Z7590,Z3672,Z3672⟩⟩,⟨⟨(R Z988 u87 87),(R Z5313 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1874,Z6550,Z1874,Z1874⟩,⟨Z2670,(R Z7263 u30 30),Z2670,Z2670⟩,⟨Z4084,(R Z7717 u64 64),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z161,(R Z4652 u106 106),Z161,Z161⟩,⟨(R Z1146 u70 70),(R (R Z5662 u93 93) u127 127),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2083,(R Z6850 u30 30),Z2083,Z2083⟩,⟨Z2893,Z7405,Z2893,Z2893⟩⟩,⟨⟨Z359,Z4884,Z359,Z359⟩,⟨(R u26 Z1316 26),(R Z5813 u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2301 45),(R (R Z6962 u30 30) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,Z7502,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5197 u93 93),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u31 Z1592 31),Z6302,(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u113 Z2521 113),(R Z7140 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3756,Z7625,Z3756,Z3756⟩⟩,⟨⟨Z1005,(R (R Z5367 u93 93) u106 106),Z1005,Z1005⟩,⟨(R u109 Z1925 109),(R Z6688 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4236,Z7750,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u87 87),(R Z7783 u30 30),(R u65 Z20 65)⟩,⟨Z1035,(R Z5424 u87 87),Z1035,Z1035⟩,⟨(R Z1994 u70 70),Z6760,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2793,(R (R Z7338 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z189,(R Z4770 u87 87),Z189,Z189⟩,⟨Z1208,(R (R Z5711 u93 93) u106 106),Z1208,Z1208⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6907 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z3080 124),Z7429,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4967 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u95 95),Z5986,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2326 109),(R Z6990 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R (R Z7538 u30 30) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5259 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z6384,Z1754,Z1754⟩,⟨Z2575,Z7200,Z2575,Z2575⟩,⟨Z3829,(R Z7655 u30 30),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4514 u93 93),(R Z7852 u64 64),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z5527 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨Z2853,(R (R Z7360 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z268 u14 14),(R Z4816 u87 87),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1239,(R Z5743 u93 93),Z1239,Z1239⟩,⟨(R u107 Z2227 107),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3103 124),Z7449,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z5007 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1449 124),(R Z6074 u70 70),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7019 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3620,Z7571,Z3620,Z3620⟩⟩,⟨⟨(R Z933 u90 90),Z5281,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,⟨(R Z2650 u60 60),Z7236,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨(R Z3930 u93 93),(R Z7688 u30 30),(R Z3930 u93 93),(R Z3930 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4586 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1123,(R (R Z5572 u87 87) u106 106),Z1123,Z1123⟩,⟨Z2066,Z6826,Z2066,Z2066⟩,⟨Z2879,(R (R Z7389 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z341,Z4861,Z341,Z341⟩,⟨(R u26 Z1258 26),(R Z5774 u106 106),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2246 43),(R Z6947 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,Z7480,Z3317,Z3317⟩⟩,⟨⟨Z593,Z5031,Z593,Z593⟩,⟨(R u31 Z1580 31),(R (R Z6246 u16 16) u80 80),(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u113 Z2507 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3684,Z7595,Z3684,Z3684⟩⟩,⟨⟨Z992,(R (R Z5329 u87 87) u93 93),Z992,Z992⟩,⟨Z1879,Z6562,Z1879,Z1879⟩,⟨Z2677,Z7288,Z2677,Z2677⟩,⟨(R Z4100 u106 106),(R Z7722 u64 64),(R Z4100 u106 106),(R Z4100 u106 106)⟩⟩⟩,⟨⟨⟨Z167,(R Z4680 u106 106),Z167,Z167⟩,⟨Z1152,(R Z5666 u106 106),Z1152,Z1152⟩,⟨Z2087,Z6869,Z2087,Z2087⟩,⟨(R u113 Z2928 113),Z7411,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z369,(R Z4897 u127 127),Z369,Z369⟩,⟨(R u26 Z1323 26),(R (R Z5827 u106 106) u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2310 45),(R Z6969 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,Z7508,Z3399,Z3399⟩⟩,⟨⟨(R u109 Z659 109),(R Z5207 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1662,Z6310,Z1662,Z1662⟩,⟨(R u49 Z2525 49),(R Z7169 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3761,(R Z7632 u64 64),Z3761,Z3761⟩⟩,⟨⟨Z1009,(R Z5376 u106 106),Z1009,Z1009⟩,⟨Z1943,(R Z6708 u64 64),Z1943,Z1943⟩,⟨(R u62 Z2749 62),(R (R Z7317 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨(R Z4260 u87 87),Z7757,(R Z4260 u87 87),(R Z4260 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4400 u87 87) u106 106),(R (R Z7793 u30 30) u64 64),(R u65 Z24 65)⟩,⟨Z1039,(R Z5448 u106 106),Z1039,Z1039⟩,⟨Z2018,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2018,Z2018⟩,⟨Z2807,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z193,Z4779,Z193,Z193⟩,⟨Z1213,(R Z5718 u93 93),Z1213,Z1213⟩,⟨Z2175,(R Z6913 u70 70),Z2175,Z2175⟩,⟨(R u124 Z3091 124),(R Z7433 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4973 u87 87) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z6010,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R Z6996 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3521,Z7554,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5263 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u106 106),Z6456,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2602 113),Z7217,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3861,Z7668,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4532 u93 93) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R (R (R Z5536 u87 87) u93 93) u106 106),Z1096,Z1096⟩,⟨Z2054,Z6803,Z2054,Z2054⟩,⟨(R Z2866 u64 64),(R (R (R Z7365 u16 16) u30 30) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4825 u87 87) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1243,Z5754,Z1243,Z1243⟩,⟨(R u107 Z2232 107),(R Z6932 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),(R Z7455 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z548 107),Z5013,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1459 124),(R (R Z6098 u64 64) u70 70),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2456 u64 64),(R (R Z7026 u64 64) u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3639,Z7578,Z3639,Z3639⟩⟩,⟨⟨Z960,Z5293,Z960,Z960⟩,⟨Z1856,Z6520,Z1856,Z1856⟩,⟨(R Z2654 u60 60),Z7244,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨(R Z4008 u93 93),Z7695,(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4604,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R (R Z5580 u87 87) u127 127),Z1130,Z1130⟩,⟨Z2072,Z6834,Z2072,Z2072⟩,⟨Z2883,(R (R Z7393 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z349 u87 87),Z4868,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5782 u127 127),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R Z6952 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,Z7486,Z3328,Z3328⟩⟩,⟨⟨Z607,(R Z5041 u127 127),Z607,Z607⟩,⟨(R u31 Z1584 31),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u113 Z2511 113),(R Z7081 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3708,(R Z7600 u30 30),Z3708,Z3708⟩⟩,⟨⟨Z996,(R Z5336 u87 87),Z996,Z996⟩,⟨Z1886,Z6630,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4200 u87 87),(R Z7726 u64 64),(R Z4200 u87 87),(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨Z175,(R Z4708 u127 127),Z175,Z175⟩,⟨(R u31 Z1157 31),Z5672,(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z2092,(R Z6880 u64 64),Z2092,Z2092⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7416,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4925,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u31 Z1361 31),Z5843,(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u109 Z2314 109),(R (R Z6973 u30 30) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,(R Z7513 u30 30),Z3439,Z3439⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5224 u87 87) u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1672 u80 80) u95 95),Z6330,(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨(R u49 Z2531 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3765,Z7638,Z3765,Z3765⟩⟩,⟨⟨Z1019,Z5382,Z1019,Z1019⟩,⟨Z1959,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1959,Z1959⟩,⟨Z2764,(R (R Z7322 u16 16) u80 80),Z2764,Z2764⟩,⟨(R Z4312 u127 127),Z7761,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4470 u93 93),Z7835,(R u65 Z28 65)⟩,⟨Z1045,(R Z5459 u93 93),Z1045,Z1045⟩,⟨Z2032,(R (R Z6776 u16 16) u80 80),Z2032,Z2032⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7347 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z231 65),Z4790,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1218,(R (R Z5724 u93 93) u127 127),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3095 124),Z7438,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z463,Z4992,Z463,Z463⟩,⟨Z1419,(R Z6028 u64 64),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7002 u30 30) u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3547,(R Z7560 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z883,Z5269,Z883,Z883⟩,⟨Z1784,Z6476,Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z7225,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3874,Z7678,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4552 u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z5544 u87 87),Z1102,Z1102⟩,⟨Z2058,Z6808,Z2058,Z2058⟩,⟨Z2870,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z309,Z4844,Z309,Z309⟩,⟨Z1247,(R Z5760 u127 127),Z1247,Z1247⟩,⟨(R u107 Z2236 107),(R Z6936 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7460 u30 30) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z5017,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z6186,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7032 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3654,Z7584,Z3654,Z3654⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5302 u106 106) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1864,(R Z6532 u64 64),Z1864,Z1864⟩,⟨(R u124 Z2663 124),Z7253,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z4036,(R (R Z7704 u30 30) u64 64),Z4036,Z4036⟩⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨Z1139,(R Z5656 u93 93),Z1139,Z1139⟩,⟨Z2079,Z6843,Z2079,Z2079⟩,⟨Z2888,Z7399,Z2888,Z2888⟩⟩,⟨⟨Z353,Z4876,Z353,Z353⟩,⟨(R u26 Z1309 26),(R Z5795 u127 127),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2277 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3352,Z7491,Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z5053 u127 127),Z615,Z615⟩,⟨(R u31 Z1588 31),(R (R Z6280 u16 16) u80 80),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u113 Z2516 113),Z7102,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩,⟨⟨Z1001,Z5355,Z1001,Z1001⟩,⟨Z1890,Z6658,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4216,(R Z7732 u64 64),Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z179,(R Z4737 u87 87),Z179,Z179⟩,⟨Z1161,(R Z5693 u106 106),Z1161,Z1161⟩,⟨Z2096,(R Z6890 u70 70),Z2096,Z2096⟩,⟨(R u43 Z3015 43),Z7420,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z389,Z4932,Z389,Z389⟩,⟨Z1388,(R Z5865 u127 127),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R Z6980 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3488,(R Z7521 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5230 u87 87),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1678,Z6338,Z1678,Z1678⟩,⟨(R u113 Z2551 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3774,(R Z7642 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1026,(R Z5396 u127 127),Z1026,Z1026⟩,⟨Z1972,(R (R Z6722 u30 30) u70 70),Z1972,Z1972⟩,⟨(R Z2781 u126 126),(R (R Z7328 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨(R Z4348 u106 106),(R Z7767 u64 64),(R Z4348 u106 106),(R Z4348 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4376 u87 87),(R Z7779 u30 30),(R u1 Z11 1)⟩,⟨Z1031,(R Z5421 u87 87),Z1031,Z1031⟩,⟨(R Z1991 u70 70),Z6751,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2786 u126 126),(R (R (R Z7334 u16 16) u30 30) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z186,Z4746,Z186,Z186⟩,⟨Z1201,(R Z5708 u93 93),Z1201,Z1201⟩,⟨Z2101,(R Z6904 u70 70),Z2101,Z2101⟩,⟨(R u107 Z3041 107),(R Z7425 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4941 u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1401,Z5972,Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z6987 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R Z7530 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z5252 u106 106),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6356,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z7192,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3816,(R Z7651 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4496,(R Z7847 u64 64),(R u65 Z34 65)⟩,⟨Z1078,(R (R Z5521 u87 87) u93 93),Z1078,Z1078⟩,⟨Z2047,(R Z6784 u30 30),Z2047,Z2047⟩,⟨Z2846,(R (R Z7355 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z244 u70 70),(R Z4799 u87 87),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1223,(R (R Z5737 u93 93) u127 127),Z1223,Z1223⟩,⟨(R u43 Z2224 43),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3100 124),(R Z7444 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5001 u127 127),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u124 Z1446 124),(R Z6058 u70 70),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7007 u30 30) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3615,Z7567,Z3615,Z3615⟩⟩,⟨⟨(R Z930 u90 90),(R Z5276 u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),Z6496,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2640,Z7231,Z2640,Z2640⟩,⟨Z3881,Z7685,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4568 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z5558 u87 87) u127 127),Z1114,Z1114⟩,⟨Z2063,Z6823,Z2063,Z2063⟩,⟨Z2876,(R (R Z7386 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z331,(R Z4854 u93 93),Z331,Z331⟩,⟨(R Z1252 u87 87),Z5769,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2241 107),(R Z6943 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3308 124),Z7476,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z588 u16 16),Z5025,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u31 Z1577 31),Z6216,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u49 Z2491 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3675,Z7591,Z3675,Z3675⟩⟩,⟨⟨Z989,Z5315,Z989,Z989⟩,⟨Z1875,Z6552,Z1875,Z1875⟩,⟨(R u124 Z2671 124),Z7274,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z4088,Z7718,Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z164,Z4656,Z164,Z164⟩,⟨(R Z1147 u70 70),Z5663,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2084,(R Z6851 u30 30),Z2084,Z2084⟩,⟨(R u49 Z2902 49),Z7406,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z363,Z4885,Z363,Z363⟩,⟨(R u26 Z1317 26),Z5818,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2305 45),(R Z6964 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3378,Z7505,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5198,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,Z6304,Z1625,Z1625⟩,⟨Z2522,(R Z7142 u30 30),Z2522,Z2522⟩,⟨Z3758,(R Z7626 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z1006,(R Z5368 u93 93),Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z6694,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z7308 u16 16) u80 80),Z2731,Z2731⟩,⟨Z4240,(R Z7753 u64 64),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4384 u87 87),(R (R Z7786 u30 30) u64 64),(R u65 Z21 65)⟩,⟨Z1036,(R Z5426 u87 87),Z1036,Z1036⟩,⟨(R Z1995 u70 70),(R (R Z6766 u16 16) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2795,(R (R Z7339 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z190,Z4772,Z190,Z190⟩,⟨Z1209,(R Z5712 u93 93),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6908 u30 30) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3083 124),Z7430,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z429,(R (R Z4968 u87 87) u93 93),Z429,Z429⟩,⟨Z1410,Z5988,Z1410,Z1410⟩,⟨(R u109 Z2327 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3506,Z7547,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5260 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6394,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z7201 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,(R Z7656 u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4516 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1093 u93 93),(R (R Z5531 u87 87) u127 127),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2051,Z6796,Z2051,Z2051⟩,⟨(R Z2861 u64 64),(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4820 u87 87) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1240,(R (R Z5746 u93 93) u127 127),Z1240,Z1240⟩,⟨(R u107 Z2228 107),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3104 124),Z7450,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z5008 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1456,(R Z6078 u70 70),Z1456,Z1456⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7020 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3632,Z7574,Z3632,Z3632⟩⟩,⟨⟨(R Z934 u90 90),(R Z5284 u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1849,Z6514,Z1849,Z1849⟩,⟨Z2651,(R Z7237 u64 64),Z2651,Z2651⟩,⟨Z3984,Z7691,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4588 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,(R (R Z5573 u87 87) u106 106),Z1125,Z1125⟩,⟨Z2067,Z6827,Z2067,Z2067⟩,⟨Z2880,(R (R Z7390 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z344,Z4863,Z344,Z344⟩,⟨(R u26 Z1261 26),(R Z5775 u106 106),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2247 43),(R Z6948 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3319,(R Z7482 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z594,Z5032,Z594,Z594⟩,⟨(R u31 Z1581 31),(R (R Z6248 u16 16) u80 80),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u113 Z2508 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3686,(R Z7596 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z993,(R Z5330 u87 87),Z993,Z993⟩,⟨Z1882,Z6564,Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z7292 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4104,Z7723,Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4690 u106 106) u127 127),Z172,Z172⟩,⟨Z1154,Z5667,Z1154,Z1154⟩,⟨Z2088,(R Z6873 u64 64),Z2088,Z2088⟩,⟨(R u113 Z2937 113),Z7412,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z372,(R Z4900 u127 127),Z372,Z372⟩,⟨(R u26 Z1327 26),Z5828,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2311 45),(R (R Z6970 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3401,Z7509,Z3401,Z3401⟩⟩,⟨⟨(R u78 Z703 78),(R Z5216 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1664,Z6312,Z1664,Z1664⟩,⟨(R u49 Z2526 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3762,Z7633,Z3762,Z3762⟩⟩,⟨⟨Z1016,Z5377,Z1016,Z1016⟩,⟨Z1949,(R Z6710 u64 64),Z1949,Z1949⟩,⟨Z2750,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2750,Z2750⟩,⟨Z4266,(R Z7758 u64 64),Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4404 u87 87),(R (R Z7795 u30 30) u64 64),(R u65 Z25 65)⟩,⟨Z1040,Z5449,Z1040,Z1040⟩,⟨Z2020,(R (R Z6772 u16 16) u80 80),Z2020,Z2020⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7343 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4783 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,(R (R Z5719 u93 93) u106 106),Z1215,Z1215⟩,⟨Z2176,(R Z6915 u70 70),Z2176,Z2176⟩,⟨(R u124 Z3092 124),Z7434,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4974 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1414 26),Z6012,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6997 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3528,Z7555,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5264 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z6466,Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z7220,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3866,Z7669,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4536 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R (R Z5537 u87 87) u93 93),Z1098,Z1098⟩,⟨Z2055,(R Z6805 u64 64),Z2055,Z2055⟩,⟨Z2867,(R (R (R Z7366 u16 16) u30 30) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z273 u14 14),(R Z4838 u93 93),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1244,(R Z5755 u106 106),Z1244,Z1244⟩,⟨(R u107 Z2233 107),(R Z6933 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3153 u93 93) u126 126) u127 127),(R Z7456 u30 30),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z3153 u93 93) u126 126) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z5014,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),(R (R Z6108 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2457 u16 16),(R Z7028 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3641,(R Z7579 u30 30),Z3641,Z3641⟩⟩,⟨⟨Z970,Z5294,Z970,Z970⟩,⟨Z1859,Z6526,Z1859,Z1859⟩,⟨(R u124 Z2659 124),Z7246,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z4012,(R Z7696 u64 64),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4608,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R Z5583 u87 87) u127 127),Z1132,Z1132⟩,⟨Z2076,Z6835,Z2076,Z2076⟩,⟨Z2884,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z350 u87 87),Z4871,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1304 u90 90),(R Z5785 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6954 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3337,(R Z7487 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5046 u106 106) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u31 Z1585 31),(R (R Z6266 u16 16) u80 80),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u113 Z2512 113),(R Z7086 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3710,(R Z7601 u30 30),Z3710,Z3710⟩⟩,⟨⟨Z998,(R (R Z5339 u87 87) u127 127),Z998,Z998⟩,⟨Z1887,Z6638,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4206,Z7728,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z176,(R Z4718 u127 127),Z176,Z176⟩,⟨Z1158,(R Z5679 u127 127),Z1158,Z1158⟩,⟨Z2093,(R Z6882 u64 64),Z2093,Z2093⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z7417,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4926 u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R Z5849 u127 127),Z1362,Z1362⟩,⟨(R u109 Z2315 109),(R Z6975 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,Z7516,Z3460,Z3460⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5225 u87 87),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1675 u80 80) u95 95),Z6332,(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u49 Z2532 49),(R (R Z7178 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3767,Z7639,Z3767,Z3767⟩⟩,⟨⟨Z1023,Z5385,Z1023,Z1023⟩,⟨Z1962,(R Z6719 u70 70),Z1962,Z1962⟩,⟨Z2770,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2770,Z2770⟩,⟨(R Z4316 u87 87),(R Z7762 u64 64),(R Z4316 u87 87),(R Z4316 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4472 u93 93),(R Z7841 u64 64),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5463 u93 93) u127 127),Z1046,Z1046⟩,⟨Z2038,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2038,Z2038⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7349 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4791,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,(R (R Z5726 u93 93) u106 106),Z1219,Z1219⟩,⟨(R u43 Z2213 43),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3096 124),Z7440,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u26 Z469 26),Z4993,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1421,(R Z6034 u70 70),Z1421,Z1421⟩,⟨(R u109 Z2357 109),(R (R Z7003 u30 30) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3551,(R Z7563 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z894 26),Z5270,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),Z6484,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z7226 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3875,Z7680,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4556,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5545 u87 87) u106 106),Z1105,Z1105⟩,⟨Z2059,(R Z6809 u30 30),Z2059,Z2059⟩,⟨Z2872,(R (R Z7379 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z310,(R Z4848 u127 127),Z310,Z310⟩,⟨(R Z1248 u87 87),Z5761,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2237 107),(R (R Z6937 u30 30) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7471,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z565,(R Z5020 u127 127),Z565,Z565⟩,⟨(R u31 Z1573 31),Z6194,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R Z2483 u80 80),(R (R Z7033 u64 64) u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3658,Z7586,Z3658,Z3658⟩⟩,⟨⟨(R Z984 u87 87),Z5303,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1866,(R Z6534 u30 30),Z1866,Z1866⟩,⟨Z2664,Z7255,Z2664,Z2664⟩,⟨(R Z4048 u127 127),Z7712,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨Z158,Z4636,Z158,Z158⟩,⟨(R Z1142 u70 70),(R (R Z5657 u93 93) u106 106),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2080,Z6844,Z2080,Z2080⟩,⟨Z2889,Z7401,Z2889,Z2889⟩⟩,⟨⟨Z354,Z4878,Z354,Z354⟩,⟨(R u26 Z1310 26),(R (R Z5806 u106 106) u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6959 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3357,Z7496,Z3357,Z3357⟩⟩,⟨⟨(R Z616 u80 80),Z5193,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u31 Z1589 31),(R (R Z6288 u16 16) u80 80),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u113 Z2517 113),(R Z7109 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3721,Z7614,Z3721,Z3721⟩⟩,⟨⟨Z1002,Z5358,Z1002,Z1002⟩,⟨(R u45 Z1892 45),Z6682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4220,(R Z7737 u30 30),Z4220,Z4220⟩⟩⟩,⟨⟨⟨Z181,Z4739,Z181,Z181⟩,⟨(R u31 Z1162 31),(R Z5694 u106 106),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2097,(R (R Z6892 u30 30) u70 70),Z2097,Z2097⟩,⟨(R u43 Z3018 43),Z7421,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z398,Z4933,Z398,Z398⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R u109 Z2319 109),(R (R Z6981 u64 64) u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,(R Z7522 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z724,(R Z5231 u87 87),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6342,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3793,(R Z7643 u30 30),Z3793,Z3793⟩⟩,⟨⟨Z1027,(R (R Z5407 u106 106) u127 127),Z1027,Z1027⟩,⟨Z1980,(R Z6729 u70 70),Z1980,Z1980⟩,⟨(R Z2782 u126 126),(R (R Z7330 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z4352,(R Z7768 u64 64),Z4352,Z4352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22393 ok22393)
