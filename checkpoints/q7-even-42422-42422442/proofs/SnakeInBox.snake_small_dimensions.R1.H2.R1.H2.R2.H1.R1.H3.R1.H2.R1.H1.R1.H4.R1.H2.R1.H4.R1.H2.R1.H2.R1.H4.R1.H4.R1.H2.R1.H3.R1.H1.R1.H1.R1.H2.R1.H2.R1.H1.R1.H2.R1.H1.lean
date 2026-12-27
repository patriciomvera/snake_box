import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s34141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 122604942196748) (lf 57349)) (node (lf 837756402512576650) (lf 107214464598046) (lf 1062942981286101034) (lf 837756402512576650)) (node (lf 9371810785588751548574) (lf 10200776728) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820701) (lf 1144013272673927208) (lf 6241820701) (lf 6241820701))) (node (node (lf 22541666230281) (lf 3244337) (lf 122609506451536) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 17046986878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 7084387477402337886232) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 14228553812) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 3490145) (lf 129757338239024) (lf 918828891648401540)) (node (lf 11611234469) (lf 927851487487967304) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 15033171996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429720636300764741676) (lf 954875283268862028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182981046450943836164) (lf 1134996725959720976) (lf 738665108900970504) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 7379409277394614468624) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 954862087652933662) (lf 974919) (lf 974919)) (node (lf 2023607) (lf 9371864833728054919240) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335431) (lf 3162383) (lf 122605076348942) (lf 1335431)) (node (lf 8191075032088930599054) (lf 1135014319085289502) (lf 936853186835775550) (lf 8191075032088930599054)) (node (lf 565315) (lf 7822131139562495524888) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1080969474959999016) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370117) (lf 3359035) (lf 950363985986175012) (lf 110511187370117)) (node (lf 57727649128487) (lf 139651064430718) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 7822338305145354944536) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 109963645616186) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 3195245) (lf 127558314950712) (lf 711647915559436422)) (node (lf 1369121227708629008) (lf 1008922871206674499) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132505178595529) (lf 1144016568389681180) (lf 132505178595529) (lf 132505178595529)) (node (lf 1648386740300103782) (lf 9297996782744185028662) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1677910023) (lf 864774695634100248) (lf 7674728314962298044424) (lf 1677910023)) (node (lf 11585104749883086422042) (lf 8264916043329066860560) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1630359) (lf 7527109338470707314718) (lf 1630359) (lf 1630359)) (node (lf 17114833147) (lf 9372081008709192351820) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 122606285127700) (lf 2483200005)) (node (lf 303139) (lf 1135014319756378152) (lf 91263223595046) (lf 303139)) (node (lf 125908377247941) (lf 9371702677753190219800) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1144046258022760488) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3227973) (lf 116009617260582) (lf 2885804043)) (node (lf 128104447402121) (lf 1135007169977434147) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 10603446300) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 116561655005256) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 1044951125180874820) (lf 10035389073414974177288)) (node (lf 8929061901273753084066) (lf 139654084452478) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8855446076609906933904) (lf 7084306415907579953182) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 9371900852629469298742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 107213658325020) (lf 765688906225369100) (lf 1253401)) (node (lf 12953542829) (lf 1008905282241953808) (lf 12953542829) (lf 12953542829)) (node (lf 1777865) (lf 1080976071358775326) (lf 1777865) (lf 1777865)) (node (lf 16980549869) (lf 1004380791356112904) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1098994317488193556) (lf 2617319431)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 16107372568) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 8264961094718503436332) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3391829) (lf 950373881993625642) (lf 42334217707533)) (node (lf 1053944578930204834) (lf 1008908577555374138) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028331806735) (lf 1008898681950502940) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 139652204838996) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155233928) (lf 107212987195422) (lf 1071986468652433516) (lf 936836693155233928)) (node (lf 65424767508531) (lf 9371630615761105649680) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771141) (lf 12080889886) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 8265096210403906191418) (lf 16443662549) (lf 16443662549))) (node (node (lf 972865490711134356) (lf 116559171977244) (lf 90170691289124) (lf 972865490711134356)) (node (lf 69823350956063) (lf 7527136352371890192400) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 100066832859176) (lf 1827019) (lf 1827019)) (node (lf 2089153) (lf 936823495659749384) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 950373879980359692) (lf 155655)) (node (lf 1279072873654468628) (lf 878301993499017246) (lf 107762877497392) (lf 1279072873654468628)) (node (lf 1581121) (lf 918817891967795224) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 7822239234749645635624) (lf 15101305045) (lf 15101305045))) (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 129757338665068) (lf 79790579942186610048679940)) (node (lf 819747502366670982) (lf 100067638272054) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560226109437932765320) (lf 8264979098121896673304) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 17047126142) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 3195235) (lf 950363986925699122) (lf 43432789794827)) (node (lf 15906218155) (lf 1135017068199903304) (lf 15906218155) (lf 15906218155)) (node (lf 44535523155985) (lf 113261777895452) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823917) (lf 1008922876843917396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 83565232750616) (lf 747672308692598792) (lf 117110136283283)) (node (lf 11511056563710617518104) (lf 92368640737296) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777875) (lf 1144013272002838558) (lf 1777875) (lf 1777875)) (node (lf 17114783927) (lf 9371900862525073948744) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3457297) (lf 950363984509779982) (lf 1597579)) (node (lf 8191210140077751713934) (lf 98967322124328) (lf 747687701855387684) (lf 8191210140077751713934)) (node (lf 1663171) (lf 9371657641756916432920) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 9298059825442386935848) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3506491) (lf 1004417077119418404) (lf 110512261243017)) (node (lf 31339370061861) (lf 864791188510081078) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 9371873814539030609944) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 16107651130) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764486) (lf 3162479) (lf 134154579509304) (lf 927828394321764486)) (node (lf 63225878470707) (lf 1135023667417153620) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085556937) (lf 954868679756480540) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485263) (lf 7600923349557583544374) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 1008889885857439768) (lf 9002947931467330224136) (lf 2080563207)) (node (lf 16845889723) (lf 12080775184) (lf 16845889723) (lf 16845889723)) (node (lf 6510288981) (lf 1080966175753977886) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 9371954912317672259668) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 950352989795991572) (lf 10000343173)) (node (lf 1351843) (lf 878301994438541356) (lf 93462246850602) (lf 1351843)) (node (lf 8412634141899923931268) (lf 7527046284777389129752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 102266124582956) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3375433) (lf 950367284655325222) (lf 11476770955)) (node (lf 1044928033423917192) (lf 1144014369366392867) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 900806791724777500) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241449) (lf 113263388508236) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417992845) (lf 3375485) (lf 1071972722945146948) (lf 88520417992845)) (node (lf 12148170917) (lf 684626310076760080) (lf 12148170917) (lf 12148170917)) (node (lf 942163) (lf 7822176178857304195102) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 7379562422871689527354) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846101) (lf 548892) (lf 747685508603494414) (lf 48932092846101)) (node (lf 12953493677) (lf 6863008529720864587792) (lf 12953493677) (lf 12953493677)) (node (lf 1007709) (lf 8265096195010743402526) (lf 1007709) (lf 1007709)) (node (lf 16980484317) (lf 950349690455752712) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 122606687879206) (lf 9597689991)) (node (lf 125906229502117) (lf 13826023502) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 900818891721736216) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 7600977387255553949740) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 1098994318964588586) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1135014320964337722) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 11543085084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 16913399932) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 107215269134371) (lf 5460866824533992112136) (lf 3422724115)) (node (lf 34638307680295) (lf 98965710405648) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 109961766567966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 9298167921729048674362) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 16107724828) (lf 1062939682751217700) (lf 1269787)) (node (lf 69823216672799) (lf 1080976070419251216) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 112161460944936) (lf 2056403) (lf 2056403)) (node (lf 1974497) (lf 1062965519663857672) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 1099000914021089292) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 900827138461597726) (lf 130852622024752) (lf 1302559)) (node (lf 175926223028272) (lf 6198817661073102192664) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 7084387486198430908456) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760605869320014209028) (lf 3326259) (lf 1004393987374891044) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 112163273736268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7379562404179991855128) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 112162400469046) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052682) (lf 3342691) (lf 1062965522482430002) (lf 9961593097067841052682)) (node (lf 15906218125) (lf 927853686511222860) (lf 15906218125) (lf 15906218125)) (node (lf 53331750395977) (lf 864791188308672540) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 138554572701820) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 711652308504789016) (lf 74770549178376) (lf 117110136283269)) (node (lf 1531963) (lf 7527028265980833103888) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 7527091324072197799966) (lf 1777815) (lf 1777815)) (node (lf 135256306680024) (lf 9372081006510169096264) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1089541) (lf 3227925) (lf 1004417075643023374) (lf 1089541)) (node (lf 106113677910161) (lf 900827139132686376) (lf 8707628904894762926116) (lf 106113677910161)) (node (lf 55531042054213) (lf 7084306412609045069848) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272225) (lf 9371864816135868874792) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 1062972118612672548) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 918834390481076278) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 9371900836136794882072) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 112163071557696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3482023) (lf 1044951124778221630) (lf 26939175854093)) (node (lf 11289920815357025861650) (lf 1135030259721961507) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556881) (lf 954875276826345500) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 9298059833138968330294) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 131951596429336) (lf 855771899526365196) (lf 10671562903)) (node (lf 12550758555) (lf 109960827043856) (lf 12550758555) (lf 12550758555)) (node (lf 6510288921) (lf 7527136360068471586846) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 1144046261780856928) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 116008409301012) (lf 11074117765)) (node (lf 1351717) (lf 1474723) (lf 936856480001851440) (lf 1351717)) (node (lf 5302198343) (lf 12080840728) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 123156845821996) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3244363) (lf 1098994318696153126) (lf 13624270987)) (node (lf 10994520700901422022666) (lf 864793387331960867) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886822541) (lf 1144001175226662940) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 138552156323916) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417976457) (lf 3506557) (lf 1062965524495695952) (lf 88520417976457)) (node (lf 12148056213) (lf 810731505474273296) (lf 12148056213) (lf 12148056213)) (node (lf 1728659) (lf 9371702681051725103134) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 9371810782835944980538) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988168) (lf 100066497314844) (lf 855771899660582926) (lf 10330573028832560988168)) (node (lf 138551351525548) (lf 9371765723749927010320) (lf 138551351525548) (lf 138551351525548)) (node (lf 614427) (lf 9298167906335885885470) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 116007603929096) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 116010423418930) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 15033720928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 1135006072345427992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 1080980470344876076) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3391835) (lf 14965735472) (lf 112711552835723)) (node (lf 24741897609229) (lf 918839882200645667) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 131952938418204) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 864791196093382710) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 9664225296) (lf 720657313366704136) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 900799095143366672) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 123155906297886) (lf 729171) (lf 729171)) (node (lf 9298262528114529304756) (lf 9372080998813587701818) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3959660571) (lf 756694358199435294) (lf 1044926383753330726) (lf 3959660571)) (node (lf 106115691372703) (lf 9371873810140984098832) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 16107503656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1004380791624548364) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 950349690858405902) (lf 1335429)) (node (lf 10551960982613777367054) (lf 954870333990141982) (lf 104464342564920) (lf 10551960982613777367054)) (node (lf 1581247) (lf 6862900447727854010392) (lf 1581247) (lf 1581247)) (node (lf 1040479) (lf 9297996775047603634216) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3178809) (lf 950357388916310052) (lf 110511187370119)) (node (lf 22542605918217) (lf 138550545711139) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 8265042148516679974936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 16107618358) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 3260777) (lf 122608297689144) (lf 113809185431687)) (node (lf 35737416605713) (lf 1144026466477916236) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 864793387331960860) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007367613317292) (lf 7379535399074901999670) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 10939990040) (lf 7674647250169005228040) (lf 954862087049461892)) (node (lf 11584834533905444192282) (lf 94567664025616) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827015) (lf 9297978755151535980574) (lf 1827015) (lf 1827015)) (node (lf 8389615675) (lf 9298167931624653324364) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 1062972117136277518) (lf 4630585349)) (node (lf 1008894837821472912) (lf 1008913530189774888) (lf 855774093315080228) (lf 1008894837821472912)) (node (lf 97926681115943859833552900) (lf 7822176175558769311768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 1080987067146305576) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3522881) (lf 950352991003951142) (lf 1006739467)) (node (lf 57727649128457) (lf 1008906378532012067) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 1135039057694261272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 16107700288) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175837705) (lf 3228021) (lf 1071972722542493758) (lf 26939175837705)) (node (lf 133603213615283) (lf 1144037461594194016) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855446076609906966728) (lf 92369580261406) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194345) (lf 9371864823832450269238) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 86863767650332) (lf 738667307924226060) (lf 12282159251)) (node (lf 105015911211163) (lf 16107307024) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 7822320294045380313118) (lf 1777877) (lf 1777877)) (node (lf 1711436586065756252) (lf 116009886015530) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 1044951121959649300) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 12214362166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 109961363914776) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 864790096044884012) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3490125) (lf 116009885696042) (lf 1155085)) (node (lf 102815948431499) (lf 954865386523361338) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707800064226900869260) (lf 837761893560287260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742795) (lf 139651802185806) (lf 7315742795) (lf 7315742795))) (node (node (lf 720655664502898824) (lf 3408255) (lf 1062977070374420584) (lf 720655664502898824)) (node (lf 1098977826827436180) (lf 7526956208386795044880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327672045589) (lf 7822194193255813709854) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300565) (lf 9371846811632964010042) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 119307280490633) (lf 107214866432028) (lf 855771900063236116) (lf 119307280490633)) (node (lf 35738356244511) (lf 1080966174814453776) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 9372080983420424912926) (lf 1810643) (lf 1810643)) (node (lf 2089213) (lf 122604673761288) (lf 2089213) (lf 2089213)))) (node (node (node (lf 22541129293831) (lf 3326251) (lf 122608298491966) (lf 22541129293831)) (node (lf 56628540137479) (lf 1966147) (lf 56628540137479) (lf 56628540137479)) (node (lf 128106595147973) (lf 7822239225953552613400) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 12215287862) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 3375457) (lf 116012436029488) (lf 774698310208405636)) (node (lf 59926672416805) (lf 131954483134528) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 12885426204) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792478797) (lf 1144014372990861366) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509587) (lf 819734301515366416) (lf 87970057486344) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 810734804009205776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680007) (lf 819754098831573022) (lf 680007) (lf 680007)) (node (lf 8523800631) (lf 1080980471687053376) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 10940039198) (lf 93469226237994) (lf 10671579275)) (node (lf 140200551866527) (lf 1144046256412147728) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 927840490559750184) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 1004392886252634124) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 950363984375562252) (lf 90117)) (node (lf 15944730714125) (lf 819741997224189982) (lf 1098971778305130538) (lf 15944730714125)) (node (lf 1144019871287689374) (lf 819738698689249304) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389369933) (lf 6863008542915004121128) (lf 8389369933) (lf 8389369933))) (node (node (lf 40133852274697) (lf 3309873) (lf 127557510103144) (lf 40133852274697)) (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 7379535382582227583000) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 15033860192) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3514795) (lf 130856849883184) (lf 1171471)) (node (lf 95119232770189) (lf 954873085252239432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1966108) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1008918478797406284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981046451145187332) (lf 1135014318145765392) (lf 7674584199774221926408) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 8264852992934283558928) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 1008905283181477918) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 7822347338732888768584) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597575) (lf 3211535) (lf 950357387439915022) (lf 1597575)) (node (lf 8191210140627843104918) (lf 1144021518340046878) (lf 1044939577892864062) (lf 8191210140627843104918)) (node (lf 614467) (lf 8264852997332330070040) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 9298023796645367906344) (lf 1826975) (lf 1826975))) (node (node (lf 92919001391241) (lf 3391803) (lf 1004407181514620964) (lf 92919001391241)) (node (lf 31338833174537) (lf 837769590141796387) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 9298077831044803428376) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 112162668904506) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 129756532932664) (lf 7600770206283894702214)) (node (lf 1369129474381414416) (lf 1008922877850550356) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912858284177) (lf 900825483422728220) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192090831) (lf 9371783759039157452854) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 864774695835664408) (lf 8560226073697495678984) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 1080958478232944656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 7600896314765679738910) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 1144046260572897358) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 950349691261059092) (lf 4630683653)) (node (lf 319523) (lf 1144006675268616232) (lf 1044926379994775590) (lf 319523)) (node (lf 117111747289221) (lf 94568200896536) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 9372080988917983051816) (lf 843843) (lf 843843))) (node (node (lf 5033517067) (lf 3260741) (lf 122606687027238) (lf 5033517067)) (node (lf 128104447385737) (lf 1135007172595253302) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 819741997224149020) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 123158724870216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 1044957722250641476) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 1144052852273938467) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8855446076609772716176) (lf 7379454321087469649950) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 9298167919530025418806) (lf 16175177937) (lf 16175177937))) (node (node (lf 31337759301653) (lf 94568939094044) (lf 8707628891700623392780) (lf 31337759301653)) (node (lf 12550840493) (lf 131953476108304) (lf 12550840493) (lf 12550840493)) (node (lf 14564270233) (lf 9298077834343338311710) (lf 14564270233) (lf 14564270233)) (node (lf 2072821) (lf 950340894362599432) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 116009483894820) (lf 1543626759)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 138548666662936) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 9371765739143089799212) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3424597) (lf 1044951123436044330) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 1008913531397734458) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028197556239) (lf 131952669949980) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 16107962464) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155217544) (lf 107213658325027) (lf 1099008065611399276) (lf 936836693155217544)) (node (lf 34638441930791) (lf 756683904920027152) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 100066161770526) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662517) (lf 1080980471284400186) (lf 16443662517) (lf 16443662517))) (node (node (lf 972861642219094152) (lf 116561319460892) (lf 90170691354660) (lf 972861642219094152)) (node (lf 34638576148511) (lf 1080973871395962896) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 102265856147496) (lf 2056415) (lf 2056415)) (node (lf 2072817) (lf 1004417075240370184) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1004417075508805644) (lf 155659)) (node (lf 1279072873654468620) (lf 837756396002107422) (lf 114359947362352) (lf 1279072873654468620)) (node (lf 35738356228145) (lf 954846689523630104) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 8264961092519480180776) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3227955) (lf 130856044986478) (lf 79791760605864921497911300)) (node (lf 1035927981128999074) (lf 107214598996022) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262138234951729288) (lf 1080966175351324696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 102266795671606) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 3228003) (lf 950367285460631602) (lf 43432789794823)) (node (lf 11611185293) (lf 1135017070347386952) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412361) (lf 16107601948) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 131955623886932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516071190661) (lf 83567380234264) (lf 7674593206973476683784) (lf 99516071190661)) (node (lf 1405158271937331240) (lf 810740301567426576) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827033) (lf 6863008537417445982238) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 1080987069293789256) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3490065) (lf 1004407180038225934) (lf 1335443)) (node (lf 88521357598865) (lf 98967321337896) (lf 8560036937906308562980) (lf 88521357598865)) (node (lf 1613893) (lf 92369177608216) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 7822338313941447966760) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6198790635083801870468) (lf 3522875) (lf 1044951123033391140) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 878307492667850806) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 8265096191712208519192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 138550948364346) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 3211631) (lf 950367286265937982) (lf 927828394254614662)) (node (lf 11289668611578869858322) (lf 1144030864524427348) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178579145) (lf 1144019866924613660) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452495) (lf 7822284278442500816950) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 1008889885857701912) (lf 738678309214519308) (lf 3691241495)) (node (lf 12550824107) (lf 100065222246416) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 9297996769550045495326) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 1135039061720793172) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 116008409235476) (lf 11074084997)) (node (lf 1368227) (lf 1008913530458210348) (lf 1062942977795948586) (lf 1368227)) (node (lf 8412670170696942895236) (lf 7822194189957278826520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 105564659515436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3424585) (lf 1044951123167608870) (lf 13624254603)) (node (lf 127554691580040) (lf 1144014371850010678) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323533) (lf 918821190502694940) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 116561923440716) (lf 16175145161) (lf 16175145161))) (node (node (lf 114908697059469) (lf 3391869) (lf 1071979320014913604) (lf 114908697059469)) (node (lf 12148170901) (lf 5829855753602429288464) (lf 12148170901) (lf 12148170901)) (node (lf 1745107) (lf 8264898036627138740254) (lf 1745107) (lf 1745107)) (node (lf 8255332403) (lf 7527136375461634375738) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330428896601853558792) (lf 1597468) (lf 765699907113009166) (lf 10330428896601853558792)) (node (lf 16980123829) (lf 7084369458605781860368) (lf 16980123829) (lf 16980123829)) (node (lf 761883) (lf 1080980469405351966) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 1004392885984198664) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 116009886548010) (lf 11208302727)) (node (lf 125905692565637) (lf 14227767331) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 954862087250280472) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 7822338316140471222316) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136398098436) (lf 3473751) (lf 116010422517808) (lf 81000834017453136398098436)) (node (lf 26941055131685) (lf 1144016568389681187) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 98967589584924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 17047617662) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 878285499884830736) (lf 7674476113383164837896) (lf 10134659219)) (node (lf 34638307680279) (lf 819734300642738192) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406036) (lf 112160789856286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 9371954898024021098554) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612379) (lf 138551552344092) (lf 765703206855852070) (lf 2080612379)) (node (lf 11732696719070832541726) (lf 9298077826646756917264) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1728667) (lf 113260972589096) (lf 1728667) (lf 1728667)) (node (lf 1974465) (lf 1062972116733624328) (lf 1974465) (lf 1974465))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 950340894765252622) (lf 1106053)) (node (lf 10551960965571011592206) (lf 918841536971112478) (lf 134151156957232) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 86871619387416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 7527109343968265453608) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 84122371432583) (lf 3359031) (lf 950352990869733412) (lf 84122371432583)) (node (lf 1384489) (lf 123157382692899) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 7822284261949826400280) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 113261912113206) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3178857) (lf 1071972721737187378) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 1008918479804039244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 918834384642424860) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 139654084329598) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810731505810817156) (lf 878288798956634136) (lf 882780298319101960) (lf 810731505810817156)) (node (lf 34638576115755) (lf 8264898028930557345808) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 7600878300367170224158) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 1080977173957427276) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3277077) (lf 1044951121556996110) (lf 872488965)) (node (lf 123705863954577) (lf 918841537642201128) (lf 90163711967268) (lf 123705863954577)) (node (lf 46734143692805) (lf 7379454317788934766616) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101206689) (lf 8265096200508301541416) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 1071972720797663268) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 918841538581725238) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1080987066072563736) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 113262583201856) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3424627) (lf 1044957721847988286) (lf 26939175854089)) (node (lf 102816619602099) (lf 1135030262339436640) (lf 102816619602099) (lf 102816619602099)) (node (lf 132505178579089) (lf 131955086163996) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 9371846809433940754486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893319) (lf 131954482806808) (lf 936836692819181580) (lf 10268893319)) (node (lf 16845856939) (lf 112159850332176) (lf 16845856939) (lf 16845856939)) (node (lf 5973286937) (lf 7600923336363444011038) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134010) (lf 9372081019704308629600) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 950363984912433172) (lf 13221601413)) (node (lf 10773096719422698307588) (lf 1597620) (lf 936856480001851448) (lf 10773096719422698307588)) (node (lf 6912811079) (lf 100065759117336) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 16107536428) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3342667) (lf 116009885630506) (lf 11476885643)) (node (lf 10994736881380184383522) (lf 864793387533336634) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629901) (lf 11274616860) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 139651667968076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697043081) (lf 3539325) (lf 1062972121565462608) (lf 114908697043081)) (node (lf 16443154597) (lf 6715299469142098378768) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 94568603549726) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 8265042167208377647162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560971784) (lf 107214597963804) (lf 765699907515662356) (lf 10330573028832560971784)) (node (lf 138551351476396) (lf 7084387473004291375120) (lf 138551351476396) (lf 138551351476396)) (node (lf 1007643) (lf 9371954882630858309662) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 122604673695752) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 14161281080) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 15033983072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527523827993837576) (lf 1144013271600185368) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852630117) (lf 9371900847131911159852) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3490139) (lf 122608297689136) (lf 95117487743109)) (node (lf 59926403964965) (lf 918841539252813888) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 1474588) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 918834391621926966) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 13087408144) (lf 7674512142180183867400) (lf 1220629)) (node (lf 135802505322663) (lf 131951059238928) (lf 135802505322663) (lf 135802505322663)) (node (lf 729159) (lf 16107421726) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 7527172407557188288576) (lf 2023543) (lf 2023543))) (node (node (lf 2080595987) (lf 878294296917508126) (lf 1071947981517602854) (lf 2080595987)) (node (lf 140200686117023) (lf 9298167898639304491024) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 138549740404776) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 950340894631034892) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1004392886386851854) (lf 1597573)) (node (lf 88521357615247) (lf 1008913529518686238) (lf 114359947362360) (lf 88521357615247)) (node (lf 12953575585) (lf 7084261376612771282968) (lf 12953575585) (lf 12953575585)) (node (lf 778271) (lf 9371783751342576058408) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 3211577) (lf 1004400584444756004) (lf 84122371432581)) (node (lf 57727112241189) (lf 138550546030716) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 1080973871932833816) (lf 13893214411) (lf 13893214411)) (node (lf 7449927751) (lf 138550679928886) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124972175) (lf 3309929) (lf 116011630624824) (lf 113810124972175)) (node (lf 35737416572945) (lf 1144026468625399884) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573325) (lf 900822184887795740) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 7527109351664846848054) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 10201096216) (lf 936823494652919816) (lf 954862087250813060)) (node (lf 11585104751532957909034) (lf 6715389541134645952528) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023647) (lf 9371765731446508404766) (lf 2023647) (lf 2023647)) (node (lf 8523833459) (lf 9371954907919625748556) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1071972719321268238) (lf 1409392645)) (node (lf 1008911880453079192) (lf 131952670957608) (lf 1044925280483213348) (lf 1008911880453079192)) (node (lf 117111747322053) (lf 8264898033328603856920) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 9298167911833444024360) (lf 942181) (lf 942181))) (node (node (lf 1812045835) (lf 3547567) (lf 116009617195046) (lf 1812045835)) (node (lf 57728185999369) (lf 1008906383028650038) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 1144046256949018648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 138551351017536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398541) (lf 3277173) (lf 1071979319612260414) (lf 44533509398541)) (node (lf 102816619585683) (lf 1144037463741677664) (lf 102816619585683) (lf 102816619585683)) (node (lf 8265082710607389065360) (lf 810740302506950686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074449) (lf 9371873831031705026614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 86865915133980) (lf 738667308461096972) (lf 10671546503)) (node (lf 138001528610987) (lf 138548129792016) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 8265042151815214858270) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065690716) (lf 130856044576863) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 1062965520469164052) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 13087719478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 112160387203096) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 918833291573428268) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3359055) (lf 950363986388828202) (lf 15944059559941)) (node (lf 129205167038635) (lf 954870335869190202) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 864783491727163420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 123159530176596) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674566190327676371080) (lf 3441023) (lf 1071984268823871592) (lf 7674566190327676371080)) (node (lf 1499191) (lf 8264825971336519286800) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 8264916051025648255006) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955417700) (lf 1080976073237823546) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 119307817394313) (lf 105564055535644) (lf 936836693356052500) (lf 119307817394313)) (node (lf 69823350956091) (lf 9297996761853464100880) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 94569274638376) (lf 1810635) (lf 1810635)) (node (lf 17114833137) (lf 1004407179635572744) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 22541666164743) (lf 3391789) (lf 116011631378500) (lf 22541666164743)) (node (lf 10846928731713944436742) (lf 1966275) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035269) (lf 8264961083723387158552) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 12483723322) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3408225) (lf 122609505796144) (lf 918813498284261508)) (node (lf 59926672416781) (lf 1135014321366990912) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 13422362652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792478765) (lf 1144016572014116922) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190542357) (lf 878301992559493136) (lf 936836692550746120) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 6715326490739862650896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974931) (lf 837768497341087774) (lf 974931) (lf 974931)) (node (lf 2023667) (lf 9298113881832055013440) (lf 2023667) (lf 2023667))) (node (node (lf 12550660251) (lf 13087522846) (lf 882798996190953514) (lf 12550660251)) (node (lf 140200551833759) (lf 9372080975723843518480) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321693) (lf 954862088324022312) (lf 6510321693) (lf 6510321693)) (node (lf 3252619) (lf 950352989259120652) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 1004407179904008204) (lf 155653)) (node (lf 1279038238836817932) (lf 819744752982736926) (lf 97867272699952) (lf 1279038238836817932)) (node (lf 1144019871287656606) (lf 864774695634042904) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241755165) (lf 7084369471799921393704) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134926016521) (lf 3326257) (lf 127558315409512) (lf 40134926016521)) (node (lf 127005875314855) (lf 100067638165539) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769540) (lf 7527109335172172431384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1966260) (lf 15638241445) (lf 15638241445))) (node (node (lf 43431850270727) (lf 3539297) (lf 134155384815664) (lf 43431850270727)) (node (lf 130303739125925) (lf 1008916280780783688) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 16912449564) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 1135019268364009548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 1144003925214478352) (lf 8560027915313891016712) (lf 99516071190675)) (node (lf 31339772715033) (lf 1080950781651435536) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 131953476223006) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 8265069196502723313736) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 3244303) (lf 116008006647822) (lf 1204363)) (node (lf 8191210140627843104910) (lf 11274616867) (lf 1071961175657136190) (lf 8191210140627843104910)) (node (lf 1614019) (lf 1080950782188306456) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 9371810772940340330536) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3440955) (lf 950367284521107492) (lf 110511187435657)) (node (lf 57728185999399) (lf 837769597188259894) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 9371864807339775852568) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 116560715481146) (lf 16577798375) (lf 16577798375))) (node (node (lf 927820697673220230) (lf 3309933) (lf 129757338239032) (lf 927820697673220230)) (node (lf 11215908654132547092496) (lf 131955624009812) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573265) (lf 918839882200645660) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192058063) (lf 7379562420672666271798) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080563219) (lf 878307490654584856) (lf 8707800026287440527368) (lf 2080563219)) (node (lf 12819325107) (lf 9297933711458680799248) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002143725928598) (lf 7822257243650597011486) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599019) (lf 1080987070099095636) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 1004392886789505044) (lf 4630814725)) (node (lf 352291) (lf 1144021519011135528) (lf 855775192826708006) (lf 352291)) (node (lf 8412670172896167502018) (lf 810742501127585816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 12081004588) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3293509) (lf 950363986120392742) (lf 9597722763)) (node (lf 92919873962120) (lf 1135007169977540662) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323589) (lf 837756396002066460) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 16107765832) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 1062965523690389572) (lf 10035389090457605750792)) (node (lf 8929061900174174208146) (lf 1144052852273938499) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 7527028273677414498334) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 9371954895824997842998) (lf 16175145169) (lf 16175145169))) (node (node (lf 31337759301641) (lf 107213926793244) (lf 76969572433932) (lf 31337759301641)) (node (lf 16980074677) (lf 1135006071808557072) (lf 16980074677) (lf 16980074677)) (node (lf 1777817) (lf 9371864810638310735902) (lf 1777817) (lf 1777817)) (node (lf 2072813) (lf 116009215262728) (lf 2072813) (lf 2072813)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 122606553661476) (lf 2617368583)) (node (lf 125906229469349) (lf 13423370312) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 139648178307096) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 7527109346167288709164) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 1062965521945559082) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 131953878056995) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197523471) (lf 1134999473395925020) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 138553498501216) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 1597475) (lf 1099008066416705644) (lf 1204243)) (node (lf 34638441930775) (lf 774698303697944592) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470204565) (lf 102265185058846) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 9298113878533520130106) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972865490711134344) (lf 123158389325852) (lf 855774099891798052) (lf 972865490711134344)) (node (lf 69823216705591) (lf 9371846788543219826704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 105564391079976) (lf 1826971) (lf 1826971)) (node (lf 2072801) (lf 1044951121154342920) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 1044957718492545036) (lf 548875)) (node (lf 10478164980977407000588) (lf 837756396606275614) (lf 127554087092272) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 131951596109848) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 9297978760649094119464) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 130856850292846) (lf 79791760605869319544422404)) (node (lf 1035920284480454790) (lf 102266662314042) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769480) (lf 9297996766251510611992) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 105565330604086) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 3260771) (lf 950373882530496562) (lf 9961376916589078724614)) (node (lf 15906218149) (lf 1144024267454660680) (lf 15906218149) (lf 15906218149)) (node (lf 44535523123217) (lf 139650057355292) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057627309) (lf 1135030263480287328) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 107212584484888) (lf 8560036922513145774088) (lf 117108257235077)) (node (lf 1405154423445192728) (lf 6862945479326081286160) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1777863) (lf 7084369466302363254814) (lf 1777863) (lf 1777863)) (node (lf 2023657) (lf 9298167929425630068808) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1597587) (lf 3522833) (lf 950367283044712462) (lf 1597587)) (node (lf 106113677910169) (lf 819747502097350696) (lf 765702099828031524) (lf 106113677910169)) (node (lf 46734412161093) (lf 810740302104297496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 8265060171711282511912) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379382255801213173892) (lf 3162431) (lf 1044957720103157796) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 900819991971561526) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 1080980469002698776) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 139650460008506) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3285391) (lf 950373883335802942) (lf 1187857)) (node (lf 11289920815357227327522) (lf 1144030866671910996) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912724066449) (lf 918844280247222300) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374758) (lf 9371810780636921724982) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3691175943) (lf 1008913529116033048) (lf 765699906978791436) (lf 3691175943)) (node (lf 12550824091) (lf 102264245534736) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 9371783745845017919518) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 1144046260975550548) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 122605479002132) (lf 13221568645)) (node (lf 1400995) (lf 131954482970668) (lf 104457765847088) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1080958478769815576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 112161729380396) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3457353) (lf 1062965521677123622) (lf 10403045515)) (node (lf 127554691563656) (lf 1144014369366499382) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629957) (lf 954849988058529820) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145129) (lf 123158993305676) (lf 16175145129) (lf 16175145129))) (node (node (lf 88520417992841) (lf 3416479) (lf 1099000917779185732) (lf 88520417992841)) (node (lf 16443154611) (lf 6346364587667236257808) (lf 16443154611) (lf 16443154611)) (node (lf 1728707) (lf 1080956280149180446) (lf 1728707) (lf 1728707)) (node (lf 111830139851395719213236274) (lf 7600923351756606799930) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330573011789929414664) (lf 12080144412) (lf 87970460073998) (lf 10330573011789929414664)) (node (lf 16980025517) (lf 8264961079325340647440) (lf 16980025517) (lf 16980025517)) (node (lf 1007699) (lf 9298113863140357341214) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 950350789967396872) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 122606956314666) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 14227767363) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 1008905282778824728) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1080976072298299436) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 3539287) (lf 122607492284464) (lf 95117487743115)) (node (lf 26941055131661) (lf 1144016568389754938) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 819749693805658140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 139654889193596) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 107212047613968) (lf 720654014831771656) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 837748699420655632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 113260301500446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 1135039059975962682) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378259) (lf 139651063988252) (lf 91270202916902) (lf 1946378259)) (node (lf 106115691405495) (lf 9371864802941729341456) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 116559507521576) (lf 1663131) (lf 1663131)) (node (lf 1843393) (lf 1071972718918615048) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 116009215311886) (lf 1138821)) (node (lf 10551960982613777399830) (lf 954849988058570782) (lf 855781796473192498) (lf 10551960982613777399830)) (node (lf 175926222979120) (lf 810734804546076696) (lf 175926222979120) (lf 175926222979120)) (node (lf 794719) (lf 8264979106917989695528) (lf 794719) (lf 794719))) (node (node (lf 92918464454791) (lf 3424567) (lf 1004396186398179364) (lf 92918464454791)) (node (lf 26940786663461) (lf 123157382692931) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 1080969473886257176) (lf 7181295691) (lf 7181295691)) (node (lf 7449944167) (lf 116560447045686) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431691) (lf 3211625) (lf 1098994319501459506) (lf 113809185431691)) (node (lf 35737416605737) (lf 131955087138892) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395921) (lf 954863182198259740) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 1144052855897833596) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954846693886673028) (lf 756688304778575896) (lf 936823494652854280) (lf 954846693886673028)) (node (lf 32439015923739) (lf 9297915697060171284496) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023635) (lf 7822239229252087496734) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 9371873843126332932172) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 1044957718626762766) (lf 1409359877)) (node (lf 123705863905425) (lf 954855490918711336) (lf 1044925280483147812) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 7527028270378879615000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1080980470076440616) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 1098994318561935396) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 954863187500105782) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 9298167903037351002136) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 116561118134336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898505) (lf 3178869) (lf 1062965523287736382) (lf 44531361898505)) (node (lf 133602945179827) (lf 1135030259721961539) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085524113) (lf 131955623100444) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194349) (lf 8265060179407863906358) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 1062937482385784844) (lf 12282175639)) (node (lf 105015911276715) (lf 116557896908816) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 7822284265248361283614) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 1144052859924365436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 950367283447365652) (lf 11074183301)) (node (lf 10773348923201055662114) (lf 12214255651) (lf 8707800059272789360708) (lf 10773348923201055662114)) (node (lf 13893181639) (lf 102264782405656) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 138550008840236) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3391821) (lf 122606955397162) (lf 13624500363)) (node (lf 10994736873683535806474) (lf 878307492936286266) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 98967321116700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 116562057658446) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 3359103) (lf 1071972723750453328) (lf 114909770817677)) (node (lf 16443154581) (lf 6862873421732043227152) (lf 16443154581) (lf 16443154581)) (node (lf 64327403610133) (lf 6715389548831227346974) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1080973874214535226) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 102258473984028) (lf 87970862727188) (lf 88520954929289)) (node (lf 1564735) (lf 7527109330774125920272) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1135039058096914462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114718399) (lf 950357387037261832) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1122313) (lf 3260715) (lf 14966587448) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1966115) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 6863008534118911098904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 9371954890327439704108) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3539291) (lf 116011630624816) (lf 112709673787525)) (node (lf 59926403964941) (lf 954870336271843392) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 12214255644) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 1008906384169500726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944596496403) (lf 819734300642795536) (lf 765699906710355976) (lf 15944596496403)) (node (lf 855784546461073558) (lf 6198817656675055681552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974937) (lf 138549069316126) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 7822320312737077985344) (lf 8523800691) (lf 8523800691))) (node (node (lf 3959676955) (lf 774706000279396382) (lf 93469226172458) (lf 3959676955)) (node (lf 105015911309471) (lf 9371954874934276915216) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 139649252048936) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1004384090159480844) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 950350790370050062) (lf 1138823)) (node (lf 105014166282383) (lf 131954482855966) (lf 127554087092280) (lf 105014166282383)) (node (lf 1581217) (lf 7379409281792660979736) (lf 1581217) (lf 1581217)) (node (lf 1843423) (lf 7379562412976084877352) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454789) (lf 3227961) (lf 116009483042852) (lf 92918464454789)) (node (lf 31339370061863) (lf 138550545711171) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 9298059816646293913624) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 139650191573046) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 3342697) (lf 116012436029496) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 1008922871206674467) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178595533) (lf 918836583665713180) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 7600896327959819272246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 13087473688) (lf 1044909887320424456) (lf 1237015)) (node (lf 11585104751532957909018) (lf 6862963493724590800912) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826967) (lf 7084387480700872769566) (lf 1826967) (lf 1826967)) (node (lf 8523833451) (lf 1135039061183922252) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 1098994317085540366) (lf 2483134469)) (node (lf 1008911880453079184) (lf 131954482937896) (lf 7674728330355460833316) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 1080956279746527256) (lf 125908377215173) (lf 125908377215173)) (node (lf 827459) (lf 9371954888128416448552) (lf 827459) (lf 827459))) (node (node (lf 2885787659) (lf 3178821) (lf 122606686961702) (lf 2885787659)) (node (lf 92919941079177) (lf 1008906378532118582) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 9372080980121890029592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059530792) (lf 139650862661696) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44533509398537) (lf 3309941) (lf 950373883738456132) (lf 44533509398537)) (node (lf 133603213631667) (lf 138554572824700) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855378520966094717072) (lf 6715371534432717832222) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194321) (lf 8265096208204882935862) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282224791) (lf 107212987154460) (lf 8707601870102859120652) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 139647641436176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843417) (lf 9298059819944828796958) (lf 1843417) (lf 1843417)) (node (lf 1711436585663037532) (lf 1004379691844468744) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1062972117538930708) (lf 1105927)) (node (lf 99517413531813) (lf 13087752250) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893165191) (lf 116558433779736) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 954862088592457772) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3457359) (lf 1004407181917274154) (lf 24740957921293)) (node (lf 129204227498123) (lf 1008908577555300387) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854107422429315212) (lf 918826688060915740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960523) (lf 16107864148) (lf 7449960523) (lf 7449960523))) (node (node (lf 936828446616682632) (lf 3506559) (lf 1099005866588143720) (lf 936828446616682632)) (node (lf 34638441930803) (lf 1080947483116503056) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 1080958479172468766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675403390463279188) (lf 9298077849736501100602) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 720660063086346376) (lf 107215269134364) (lf 747687708834709540) (lf 720660063086346376)) (node (lf 35738356211743) (lf 9371783738148436525072) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 7822194198753371848744) (lf 2056413) (lf 2056413)) (node (lf 2089201) (lf 950367282642059272) (lf 2089201) (lf 2089201)))) (node (node (node (lf 40134925950983) (lf 3178801) (lf 122608701145156) (lf 40134925950983)) (node (lf 10847144912192706764834) (lf 16912769148) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455598217) (lf 9297978751853001097240) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 12886376512) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 3440993) (lf 127558314950704) (lf 918828891648401546)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 13690830876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 1008916279774150728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509573) (lf 878307490117713936) (lf 1062937482117349384) (lf 46731190509573)) (node (lf 1107989974220062870) (lf 6862900443329807499280) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679959) (lf 900818892124389406) (lf 679959) (lf 679959)) (node (lf 2089207) (lf 9371900858127027437632) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 98966649987102) (lf 936842191719497770) (lf 12550627475)) (node (lf 864796144299327646) (lf 756688302966538264) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 1008905283852566568) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 1004396184787566604) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 1004410478438940684) (lf 90119)) (node (lf 10478164980977407000588) (lf 819741998096760862) (lf 10737877040) (lf 10478164980977407000588)) (node (lf 1144019321196298398) (lf 900803493189877784) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389369885) (lf 7527091329569755938856) (lf 8389369885) (lf 8389369885))) (node (node (lf 40134926082057) (lf 3162419) (lf 129756533358700) (lf 40134926082057)) (node (lf 127004935774343) (lf 100067639058486) (lf 127004935774343) (lf 127004935774343)) (node (lf 7969930299079227113608) (lf 7822257240352062128152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 16912908412) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 3162467) (lf 116010422566962) (lf 43432789811215)) (node (lf 11611234445) (lf 131954818703432) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 17046683676) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 1144026467618766924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 1144021517400522768) (lf 747672308155727880) (lf 117108257235091)) (node (lf 35737953443865) (lf 9371657637358869921808) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 1135006072748081182) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 9298113886230101524552) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3293455) (lf 122605076414478) (lf 1335435)) (node (lf 8191210140627843072142) (lf 11274838056) (lf 747687701318516772) (lf 8191210140627843072142)) (node (lf 1630403) (lf 9297870665461944008728) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8265042157312772997160) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261177481) (lf 3473723) (lf 950373881590972452) (lf 110512261177481)) (node (lf 57727112241161) (lf 864791188308672547) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 7822347312344609701912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 123157785346106) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394321764490) (lf 3342701) (lf 130856044576824) (lf 927828394321764490)) (node (lf 1466419) (lf 1135023665269669972) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 927847081589604380) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735759) (lf 7527136373262611120182) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691175955) (lf 900827138058944536) (lf 8781587002582412951560) (lf 3691175955)) (node (lf 12819325099) (lf 9371720687753653223440) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 8264979101420431556638) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 9298167936022699835476) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 950350790772703252) (lf 9463472261)) (node (lf 417827) (lf 11544059948) (lf 1044926379994841126) (lf 417827)) (node (lf 7822338331541218279556) (lf 6715389545532692463640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876611) (lf 100067101294636) (lf 876611) (lf 876611))) (node (node (lf 10403029131) (lf 3342661) (lf 1004407181648838694) (lf 10403029131)) (node (lf 127554691580068) (lf 1135014320695902262) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724033677) (lf 864777994168942620) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 139651399532616) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724190736521) (lf 3219847) (lf 1062972120760156228) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 1144052856904466556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 7600815249972386922526) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 9372080996614564446262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 286748) (lf 1062926485121531916) (lf 31337759285257)) (node (lf 16980074669) (lf 1144013271063314448) (lf 16980074669) (lf 16980074669)) (node (lf 761931) (lf 9298086841542593069086) (lf 761931) (lf 761931)) (node (lf 16980549869) (lf 122606285029384) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 116009618112550) (lf 4764852231)) (node (lf 99517413499013) (lf 13691805772) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 837768496938434584) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 9371783753541599313964) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 1071972721200316458) (lf 81000834017446539126980612)) (node (lf 1053944578863022218) (lf 131953878130746) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 1144006672784883740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 139653010145376) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 107214597963811) (lf 1099009165123027054) (lf 1543675923)) (node (lf 65425170178103) (lf 9663905808) (lf 65425170178103) (lf 65425170178103)) (node (lf 9003002018649834406084) (lf 105563719991326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 9371900854828492554298) (lf 16980549845) (lf 16980549845))) (node (node (lf 972865490711117960) (lf 16107462684) (lf 1044925284241702948) (lf 972865490711117960)) (node (lf 69823216705567) (lf 8265060158517142978576) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 109962437656616) (lf 1728715) (lf 1728715)) (node (lf 2072769) (lf 1044957718224109576) (lf 2072769) (lf 2072769))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 1062972117002059788) (lf 548883)) (node (lf 1279072873654419468) (lf 878307491057238046) (lf 129753110380592) (lf 1279072873654419468)) (node (lf 175926223028280) (lf 1143997876691763224) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 9371765736944066543656) (lf 16980353237) (lf 16980353237))) (node (node (lf 79791760605869320014209030) (lf 3309875) (lf 950350791846445092) (lf 79791760605869320014209030)) (node (lf 8486322021408760414342) (lf 107215270084672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443753096) (lf 9371783742546483036184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 109963377180726) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593089371192508422) (lf 3309923) (lf 1044951123972915250) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 1144024269602144328) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 837769590141796380) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167116) (lf 1144037462735044704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136316053) (lf 711652306357305368) (lf 7674611221371986198536) (lf 117110136316053)) (node (lf 1405158271937216536) (lf 7084306408210998558736) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2023641) (lf 7379517371482252951582) (lf 2023641) (lf 2023641)) (node (lf 2007273) (lf 1144046260170244168) (lf 2007273) (lf 2007273)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 950373880114577422) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 837761900606865448) (lf 765702100364902436) (lf 123705863954585)) (node (lf 55530505183301) (lf 6862945483724127797272) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 9298077839840896450600) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 1062965521542905892) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 900827140072210486) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 9298113859841822457880) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 109964048269376) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3342703) (lf 1004417078864248894) (lf 9346855575561)) (node (lf 11289920813158002606098) (lf 131956429316192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353741) (lf 954873077803057180) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 7822320307239519846454) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893331) (lf 131951596167192) (lf 87970325856268) (lf 10268893331)) (node (lf 16845856947) (lf 105562780467216) (lf 16845856947) (lf 16845856947)) (node (lf 6510288969) (lf 7379562407478526738462) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 9372081013107238862932) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 950357387842568212) (lf 10000375941)) (node (lf 1466531) (lf 1144021519279570988) (lf 127550328602672) (lf 1466531)) (node (lf 1630279) (lf 9371720692151699734552) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 116559775957036) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3162443) (lf 1071972720931880998) (lf 11476787339)) (node (lf 1400875) (lf 1144021519950659638) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 131951998779420) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 16107798604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114909770817679) (lf 3441021) (lf 1044957723055947856) (lf 114909770817679)) (node (lf 134702322573461) (lf 83572547584016) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 9297915704756752678942) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 7822284280641524072506) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 13087703068) (lf 87970460139534) (lf 10330573028832560988180)) (node (lf 138551351525556) (lf 9297978747454954586128) (lf 138551351525556) (lf 138551351525556)) (node (lf 1007691) (lf 9371900839435329765406) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 950352988990685192) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 14966587440) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 14228676692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877828) (lf 131953476173848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 9371864818334892130348) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3359067) (lf 14160429104) (lf 112709673787531)) (node (lf 59926672416811) (lf 900827140743299136) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 837764092583575580) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 837769598329110582) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 878288798419763216) (lf 7674485120582419595272) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 864770297587531792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 116558836432926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1144046259230720058) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946378251) (lf 756691601501478942) (lf 91270202982438) (lf 1946378251)) (node (lf 106115691405471) (lf 1080977169930895376) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 123156577386536) (lf 2056347) (lf 2056347)) (node (lf 1144052859925168320) (lf 1098994316682887176) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 122606285078542) (lf 1204357)) (node (lf 10551960982613777399822) (lf 954849988058832926) (lf 1071954578587369522) (lf 10551960982613777399822)) (node (lf 12953575585) (lf 6715326495137909162008) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 1080966176425066536) (lf 778319) (lf 778319))) (node (node (lf 92919001325703) (lf 3506487) (lf 122606552743972) (lf 92919001325703)) (node (lf 31338833174565) (lf 123158390014048) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214667) (lf 7822320290746845429784) (lf 5302214667) (lf 5302214667)) (node (lf 7986815079) (lf 123157516910646) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365063) (lf 3228009) (lf 116011227922488) (lf 87420906365063)) (node (lf 26941055115281) (lf 1135019267223158860) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 1144014369366392860) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 7084387493895012302902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813074) (lf 878296495538143256) (lf 1044909887320358920) (lf 954862087250813074)) (node (lf 67623924949035) (lf 9371702673355143708688) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728663) (lf 8264961087021922041886) (lf 1728663) (lf 1728663)) (node (lf 8389615723) (lf 1080987069562224716) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 1062965520066510862) (lf 2483101701)) (node (lf 864779649745617040) (lf 1008898686447255592) (lf 1062939679261065252) (lf 864779649745617040)) (node (lf 97926681115941660810297348) (lf 7600815246673852039192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 9371900844932887904296) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3506497) (lf 1099000915631702052) (lf 1138699)) (node (lf 57728186064937) (lf 954870335600754742) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 9371954879332323426328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760168) (lf 123158187999296) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398543) (lf 3195253) (lf 1062972120357503038) (lf 44533509398543)) (node (lf 102816485367955) (lf 1135030264486920288) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178546321) (lf 139654083887132) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 9298077847537477845046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 6272631652368769122316) (lf 10671546515)) (node (lf 105015911276699) (lf 123154966773776) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 9371810767442782191646) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 14966587475) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 950373880517230612) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 12215148598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 105563317338136) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 139649520484396) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 950357389318963242) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 918841538850160698) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 819747494782369820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 16107814990) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817673) (lf 3383707) (lf 1071979320820219984) (lf 114909770817673)) (node (lf 134702322458773) (lf 7084234350616960499728) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045637) (lf 6862963501421172195358) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 9298059835337991585850) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520954912905) (lf 102259078152220) (lf 87970862792724) (lf 88520954912905)) (node (lf 35738356244535) (lf 8264979093723850162192) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1144046257351671838) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 116007603994632) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 116011228725310) (lf 13745036271623)) (node (lf 1368103) (lf 1966243) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7084369463003828371480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 1144046258291195948) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3318163) (lf 122608700391472) (lf 112711552868493)) (node (lf 26941055082509) (lf 1008913531800387648) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 12482723868) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1135007173736103990) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 819744752043212816) (lf 87970057420808) (lf 46730922074131)) (node (lf 1107989974220161190) (lf 6346391609265000529936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729111) (lf 139648580960286) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 9371864829330008408128) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 878296495940796446) (lf 801734202898137130) (lf 10671579283)) (node (lf 140200551866551) (lf 1135039057157390352) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 819754099502661672) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 122606285062156) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 950352989393338382) (lf 1204359)) (node (lf 105014032031887) (lf 1134996726899245086) (lf 882809991307231294) (lf 105014032031887)) (node (lf 1597507) (lf 7526983234382605828120) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 8265006128515753967656) (lf 1827023) (lf 1827023))) (node (node (lf 92919001325701) (lf 3277113) (lf 122606552809508) (lf 92919001325701)) (node (lf 26940786663433) (lf 138551552802940) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 9371846792941266337816) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 105565599039546) (lf 7986798631) (lf 7986798631))) (node (node (lf 113810124955783) (lf 3178861) (lf 127557509644344) (lf 113810124955783)) (node (lf 1369129474381414440) (lf 1008922875703066708) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912858316945) (lf 954865381221548060) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438291535) (lf 8264979114614571089974) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080579607) (lf 878301993096364056) (lf 7674701293364533772296) (lf 2080579607)) (node (lf 11585104751532957843482) (lf 7600833256674315042832) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023623) (lf 7379535385880762466334) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 1144046260438679628) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 116009215361044) (lf 4630618117)) (node (lf 1008911880453030032) (lf 1134999476013858856) (lf 8707800041680603316260) (lf 1008911880453030032)) (node (lf 117111478853765) (lf 9297915701458217795608) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1135039058768003112) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3195205) (lf 950357389050527782) (lf 5033271307)) (node (lf 128104447402149) (lf 1008913531129298998) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 756691601501437980) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353596925313064) (lf 112163608428616) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10035244958226898321416) (lf 3342709) (lf 1004417079266902084) (lf 10035244958226898321416)) (node (lf 6863008549520194945170) (lf 139654084190334) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966672) (lf 6862945487022662680606) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177961) (lf 9298113876334496874550) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159239) (lf 92369915805724) (lf 765688905688498188) (lf 12282159239)) (node (lf 12953542837) (lf 900818891184865296) (lf 12953542837) (lf 12953542837)) (node (lf 15101272217) (lf 9371846796239801221150) (lf 15101272217) (lf 15101272217)) (node (lf 16980599021) (lf 950337595827666952) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1071972719723921428) (lf 1006706695)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 123155503644696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 7527091331768779194412) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3375445) (lf 950367284923760682) (lf 42333143965709)) (node (lf 837764100167843978) (lf 1008908582051905594) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898083468) (lf 954855485616750620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 138552693194836) (lf 7449960491) (lf 7449960491))) (node (node (lf 936836693155233932) (lf 3539327) (lf 1071986467847127148) (lf 936836693155233932)) (node (lf 31339772796967) (lf 9297843639466133225488) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9371720695450234617886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798484) (lf 9371864826031473524794) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7969714099905612644488) (lf 109964249595932) (lf 765702107344224292) (lf 7969714099905612644488)) (node (lf 69823350956087) (lf 7379562399781945344016) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 12080971816) (lf 1810587) (lf 1810587)) (node (lf 2089185) (lf 950373879711924232) (lf 2089185) (lf 2089185)))) (node (node (node (lf 40133852209157) (lf 3211569) (lf 116012436684880) (lf 40133852209157)) (node (lf 10847144904496058220550) (lf 16913031292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 9371765728147973521432) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 13691682892) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3473761) (lf 129756532932656) (lf 918828891447050372)) (node (lf 11068262641749675245580) (lf 918844288233209928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297806) (lf 14227767324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590572) (lf 1144024268595511368) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981044251920580612) (lf 1008913528579162128) (lf 6125057697579801018376) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 7084261372214724771856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778263) (lf 918833290633904158) (lf 778263) (lf 778263)) (node (lf 2023655) (lf 1144046259633373248) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 98966650249246) (lf 1044928582776586282) (lf 12550627467)) (node (lf 1144019871287689398) (lf 774702701744455704) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389369941) (lf 131953476304936) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 122604942131212) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221c8b99195049213348d282fb05de45ac8c78051019209d407f834923320d4c8d480c904923f7c7f192a30ab61bc2951c4a9234a19cc06482491fbe3f8c98892c70de346840f3c4cf0982079c37885f107620b7a3dfc9391282248a266c2e9110e45cc12484cd22d6014413a8353069246a48cc930f0e3212a426891a10cf24c449634719910e45cc028824904ea0d4c8d4930f1fbe3f8c07f87190f921efc065471986a646a41a491990e92377414987190e2e1b8c8d3873f23460b2c336875d25464c5649b894712294c3e2a9855b23424bd621284d108994b1e21086790ab610e2266c2e9110e45cc8ca824905da463c37484cd23520d4c97a82e2910f092402a835104e913363aa82e9232a0bb48c782490dd2034c7ef8fe302e6221c13a8349233222f48d084cd258e12fa266c425089a1c5c966860f0b6e15aa25fc4cd097e17c2963c6e904920ecc17048bd82d21d2417484210cf2156c98884390952038c38b87b5261d221e8ca82ed231e0ba4124801500b24b1c17291a123320e4421086790ab6091c3a481690662221c3f9882f117a060407184389bbb46541248ddd05d24ac48d08421262e09c413780150062014402a916b22e60bb417d918f234a4b1c37482e506a646641e291a90e2e19e42ad9314a62f377417492b1234210848ca86690d161a3c8d291a905f60bbc8b5918f00a24c340648351069245cc8cc80ff0ab6010c98ac4a9262210e241fc945110d2026404883ea6271f541ff530f8ebe0604401c80312794c2e445894110e54b5e325891f128a241a959c4250899393603985a4927724b449d4ddda56646a48ca82491fbe4c2c1a8917323363934028830b04e24ac434291a12346156c15b92c51bb93936985834923320d448b992b3235209248b5803b261e4ac48d084210cf2156c98884390952393425b91a50d161ba41388717002a0f141724e4da2d64c3c95891a1256646a433c930b06a245cc2ad834923321d24124918f1c9a1a2c138801325ae02f4985835122e60d248cc8169256646a43a4824723360924437888705aa0cbc36f835f234e462c356828ca6231d243ffc8c30ffe24ec3ae530fa6160d248cc92b323521d241238301061a099c134918f234a1b6c05e867305aa21bc3f9891f126a4c3c25484b72342109422685530eb94c3e38091a4a6174acc8d492fd234219e4985868b234a4c348b584d9096e396c1809305231d4c361248051061609b2982c6db048a4c12985d2b323524bf48d0867908420924137827306020c2c186803100aa463c8b591a522e6091405e86db096e156c16a843910de251445e52b384921a3c9598353060209ba984c06f05194c1e4a3887ea5ab469c8b780cf24e94ace347824925aa463c18691a50db609141a9830b25fa45ac8d080bd096e19d49595305817a12dc9595303861a4692959c701123e1fcc9594927900e249a980c94510c94bfe185916aa5fb092402c869104e54bee48f87009c9b46848b591a509b212dc72648698ff621a297cc8791223192c4038910a5ef014413a52f585d246541248015019209d48b5868b05f64692979c42700e213e4355845ea5e30eac8c752ef8db60b4a373c7d50e591b9638786e50dce17c2973c2e925ce4652976c865128a21f2975c1bf06f94b1e028916b002a465412482fb234a0eac96352e98f8a1c5a973d2e505a645ac36d830f23494b9605e82ed05a14b8e205831ea5c3219c96fc94710e14b760098015051a195c17152db87264b661a49198a5af1fcc49a875ca5ab0d4c137432b82d20caa446c7ff11194b4e44392d1928a2262967d2c3102d194612483490ca14b3621280590d221122965c5530ab64684964c42500b21a4422552c78dd20b92962c5b90ad920d60bf8803900620d2961c94510dd4b0633c855b0eb94afe43392bd928e222295dc24700120174197835b051d123e12382a506be123a95cc0c905c5123e24792b780120cba26fc01d05c5136626f85db09b14ad6492881d91ee2072460c94111814ace43782d48e9f1d3c1a252b1849201643488270a55f156c62552ad92464aae4a0885ca55319dc020825a92171fec485864aa54f1bbc17152a58e0221bc4a2891e8ca30e9419f8341002e194413a52a3857e0d4c8d191a90cda4a8634a86b6a53f18242da86348e2b1c543278718a53b0914032827ea537255c4264127824e0074094529981aa17c2466c93111994a5e30e854b0b6a169223fc47f08f2169287bc6ef0e5d43d687b90f50b49400e80190050b494a5632f82e0a5271ec43d78666a523499c11486ed83f200ba247c69905011226247858d09111bae37686eb0be14a3e2e181e2a51b170c0f2528b91f61afe4a688e08d7b1afc31b86bca51307e406b528791c6250c422528590864a0e4a688faa503124c25d527f8946140293ecea107f23b1a93dc3f51d2d49e60c781e28aff16142bf87ce8a33187c22a849b0a3213f293bd18723220a948cb52758dde0b9a939c84d12ae20e2938c5c503c949be3e7926d90aa240c4ae526b83e20e72934c6f30be1079e06982e5076617c20eec1e70b220772069c3b101a60b92933c1b703ee08a2932c61b03d6497a931c1fb04454986054848aa4bf0f7492d525d8c2a16a42fa862aa4b706ac10a52598bee145425d46278b62189a065c0c7019617c292bc24104ad) (ReplayFast.packedGroup 6 0x45ac8c780c907560b7a0b2c5b70b4904a635785a4801b3774006825d04be09840b282bf2346466c1da918f048a079c1499195061a0c2c8d2916b15221b6c33580bd260a0b548d0886f0fe621f448f831f06421c04205812d026212a48cf917b22de4b34226821d00de16dc7428129091a13e43a3400d876a463c00686df234e1b6c8d281e705a5169e403893e85a71cd4729400d83ce39146ee816523360afc8d18353069246641a8800d0d2a469c34b81e71fc20b4c8cf84190faa392c72b87d322f6255440588f90c861e442d386310c5e3942321c58f0b461e040f18e470706310a169cddd23360ed48c7824503ce0a4c8ca840b25b60d74169838b25a221ba006c643069200348cc4643a3364654321919f0816079c94a8e588c870594321919903ce3914006cddd02ca0afc8d183b5231e09140f3835106a645cc8d487490cda19443f9886f120e0b54006864a8ca337740b282bf234619b41498913126a1aec3ae84612595190e1b8865089a3250448b430f83fe07f4017427980de0a420b2c3b52316463c1228ddd0526466c165868502ca09e48cc835f04fa219c3fb887111120c3c1da918f048a079c124888722e605a419786450e920b548d480bd06a64bdc8b5430f876a463c5d18ef084f305948cd83b52316463c12281e71bba0a4c13c919f06c609f443387f710e20c3c185830d22d6469405e86db05a909e613c830f83ce0c3a266c24510ca21bc13f800705a90c3e1a48e4484f305941da918b231e09140f38ddd052609e48d386df061e09f413f929d06b6001c8b782d510de21c43f987f710fa24ac95c840922f60e9410e84010f961c82187c3b5231e469c36f824503ce219c3fb887117460b5213ccddd04ba05941da918b231e09140f3829304f20d6c13e886510ce1fcc3fb887d10e24b9c1c884cd22de030416a86db234a0c3c37844cd9bba079c14991950683133418f433f928e206213ccddd0596377412e8249074a0d020b2cddd0596466c1da918b231e0914321869d234e2e64268835b06be09e41b19199233e4adc43987fb0ff20c2c19f916b02ca05bc05e8011007645ca95bcddd04ba0ed48c7824504924b9c1c88341a5aa0d02268cb99076a463c2688ba3817a4bfa268cddd1732097412f918b0d3a469c31f83b5231e09140f38293256e0b548cc886f10e21fcc3fb887d10ce09ec02e806522de13445d1919e89a313440f38ddd052646541248a531cf200bc19d84cd063a39f409683f102412e8e1da918f048a377414981e70c7e0b5443787f31132466c8ca840b07152e666ee81e71732098c7224b998c8237741658685076a462c8c782450526092413a8ba30692221c8cc9173256e05a40038b98974709246ee82cb0d0a09d45d1918aa5ab197c37352b7876a462c8c7824503ce3774149863f0c820b5443888730fee1fec8cd886711160d7c95b827a9de30ed48c7824503ce0b5436d9302878321cc434929c867f377412e918b232a092419f83c1074a467c8cd840b06c63bc2268d19b1bba134405b83b52316463c12281e705264b548cc835f061a469436d82d510e221cc3fb87fb10ce222c13e827b0c824ada96ac4d125aa377412e80b7004a0ed48c5918f048a079c1498249061a469436d82d510e21fdc433827d06b60d8c19f83a5233d4b566ee84d104ba462c8ca869d234e0c2c37892d507820e9473e840b233d4b568ca92d5081613348cf52d59cfa4a5620e917a9c93197c39644d1816e0ed48c5918f048a079c72284d107220b4443987fb11163924320919b25464b62724c0b7076a463c12281e709a20e4416888710fee219c722918b1bba0a4c13e8ba3869246641af919a89a3079c1da8e45016e462c8c782451bba0a4c8cd84d1234e1b7c34e82d510e21fdc433827d06be4b62268cddd076a466c0f38e4504ca462c8c78245052613448b78065110e0d4c1a49173235246640b4874906be2e6619792bf04f51fc63f8801089a30ed48c781e71c8a392496d919f099a392c20b917a899b10248bd83ed843a1f5420143b59bba0a4c8ca824923360c042688265076a102c8cf8887074e0d4c1a49173235246640b48749048e0fb48c5835f065e22243fb886704fa09ec34e806525a90fb68cd9195076a102c8cf83a70602079c6ee8249057e0b7c17080c9019e1ba4377916b02ba45bc3a3813117450ed618081e7232a2e641da918b1bba0afc18081e704920b8c37486ef0e8e394a1dac4cd233e0c048cd824907da0d7c8cc83b505be13348cf919b07da0d7c8cc83b506b60c041248025252a0d1a1f6c30103ce46545cc84cd233e0c040f3824905be392c1f68e46899b133418081e71ca54c3e03782e30cae0a42266c30103ce46542668b998192033c8b5815d22de04c45cc44cda61e1fcc43284cd2336377414986e90dde469c3a382bf2316090c1b1869d04f94c5e098831ca61f21f495cc1e71bba0a4c18f9194899b0c0426644d186021342548d16b234a10948d084d9096e2a42373c6a30e721b9a951c24306be0cb23fac7f500211c6634587108de345ac8ca916f02ba04c45d444d19c8a079e8ca824905d2079c327868b234a0bec177916b2572463a266c24905c5079e1749195110e45cc26680310076010c8b591a109a2469417781e7231d1346268871883cf09247ef8fe30192079c07f44cd85d2)) (q (ReplayFast.packedGroup 6 0x624017537d8c4606f40fd8228a6d3126c2f843778c2a17e43ca936886eb0dd42d18376a6f721244818950a4df49bc10a53798b760782968c62325a14dde10a8ddd08254dd65d18410a63f177c2eb931ea6e70fdc9725371814a4a3299bc09b012600ba451c94d1145224e4ab889291d3255c47485869c8b0f747229336a6df174c96a48b9917622e246ec93111b94db604181d0a6d705ec0e753498c360fa49a453698f9e4bc4315536787ae103a9b2c62307f2498a2b5c18f0ad54d8e2a785f0921b227c325892d12194d862c181cca6bf020c0e651998d0a09ba403c1eb0f2a0f9c104880723314d663119358a6bb188c1f8935d00d2089a9aec62307e24c8426181f7005d4d263ca934924b54d6e2d785170c514d661f79262a653183c2b552cb8bf64b2a480c32706f1213645888b712ae240c42689012652085242ec54b10b94d5e965819f120a085442bc8bb10ad14c630585310c6922564a18894a6ab17ec2d892cb039e4d4e47e9351928620f29a7c77f0ef6199a9a6c95723314d2e3cf9337269349b496a53479c8a08524a5c94d12961eea9a2c795256d4d0e45888b712ae240c4268901042a172c31552b787be4adc96d4ba39746255249cc94112714cc630c85fb26614c8e991884ca68313cc39747a98f561ea433352c58a9e1ea43a951a18a964b1242ac8552342104299fc6210f5a0fe43eb533b8a964cea99ec44f0b494cee306856aa673152c2b545678876159a99bc1ab23514cd62a58566a667240c48053318b624c0c315532f83e20822996c20926573bc441d486f83d6067c4378214a4e749cc0e740b5833e46a2059c0b3002602d2994c5770c551d8e3b1876b0ccd46560bd854723294c9e3cc87b8a64b17140f0531d8c324c72991c95711f1466630c9198a643188c1f8931f837a088a98ec62b11f2255c8ccc84d12aa466298dc5c522e54a6630c9298a337181c8cd531983f2044c110519f8b5a151c8cf5307a4ba4c0e20792ff9202468648188b691c3468447052f78f2a497496a92f191f24bbe4ab8954a5cf1e040de92e586660de296dc6190ef20f7c3e752d991f2497296ac6190ef20fa43e752d187ea06f4931519b87c2466a965c5b10c554ae63e792b792aa255c458840ea53f0f8430d92998bf224a48d1894b0aea253447d862aa52b1de41ef91a2a517460c3dc5283929a252a8d4c61b07b207d410a51a791f649728c5c5c52315238e4a188e2a34b151c2d4855f251649728d1c6190f2a24a43e7894b234325344ac519f8abe073c470894d1075466e30c87951252252c4a6884f12b2466610a85850f9d46562af918f91c6250c4228208a31708b40d881e0a3074a0c4a55173836a07828b7c33307a545ae2a587690dd6199a7f1c90310a93f8694282089de325344214e5987ba4994722c40f1bbb21345d1c957116124fe0da878906f124a63ca87b8922f07ac932886f84122196426880792ae2102321c1b124c518c630e929e898707e41114257808a095a226c60d087615a21dac0c9254d0eb60458865128a2032094c77f0251034e12680d325320b8a1a0c04f01fd0b4e41f885883cf19fc389410184820e4c17992ee801b003422682c503ce466c8c19195055204048cf840b100d0406226918b03ce0eb40808859128a466c0069183232a0aa41da918f05a6469c261916f10b6251c43f8340876b130c8b7844d23160eb40f3810110b225144948865233600348c191950552093c12083b5019e467c17392750daa469c34e893f04fa1c84204835b0c85130e226918b03ce040442c894510ca466c0069183232a0aa4120887100ca463c13f83b50d3a1a648cf91a723461bbc373444d875a079c0808859128a21bc127800d23060904261919f06e218c42268ba305ce45bc8c78917234e1ab414586e705992e8e0378279059a0a22261d19b001a460c8ca82a90816130c0f3c1e72329201e6ed8ddf079237921dad19b232a102c0069183055224fc8b78807019245ac17b813102020ed418e4807875a466c0069183232a0aa41278806927f0eb48cd800d23064654154824f019e201e16f82e90987133408043b5a60e216a1d6c3ad25e10ebe1b1869d100d09e63548278875b0e948cf9195001a460c175919b08160e4415482411fbe3f8c1d783ad0202216442d8945128e21bc43f92e525de0c748b591a5025a130c18880fc8203466c0069183232a0aa449f83b481fb03f400a8100973317140f143b5801a460c120825504a619ec1da91a889bf1ab437784df05212a4637482e0927f00348c18241069a0d2c8d491730cf6010412c492b8f8a0f4248bc6df111121c6032824110e209fc31b863f04aa1bfc4444871848221944338945128e216443882550c722222462cde11bbe0ccc6f1488981820b521fec21d07f92176304856a90331e04405c5c10da21e42403c241052e09f23fdc0cf05c51fde21084b708711fce2f880cb098203fa37fd2c310b11bc63e283d289a723dc46244c38986134c2f8445988b200ba34bc4210ab610da328c24105d6030416888731282217412d46438f960ffa318c24f0cae197c148801f068d133642d9307063d1136127801d004a0a4432c8346876b00348c18031008a01048d091730aca05bc0cc42d38d3a1b7c26642618dae1bfa12fc0b9026203920f3c24f001a460c17482f705d6) (ReplayFast.packedGroup 6 0x4a9a943c755250d13de37584f7094d501622a84fca807114427454018d6e23bc48a53ff809a111a9fec49d0be14fee0cf81eb04254fe62fd862b03d623e494d8212a7ef219410953f5814e1704368852291cb1afc47d862a91af10b49cf84b911ae23929f9d39f0d7e4fc647d8628a7df06dc01753ed8f2a1f3a9f5c22103f60ffa9f4d3910f714d0e2e086d12686122a9f3c94f0f714f963598790a7c71e7c1f1926ea7c3124c27453df8ba213a29eec1b702e14f6e3568290a7b30f5411453d7900223c29e3c68308914f162db9338a77f181c99352eb85064baa9aec1d126a223f4317535b8926139a9aac5fb27a14d4e1998374a687167c3c8530fa66a4ce40c88448a60b1e4421586b308dd4b7699a805708914aa695480e6a577126c27e52a98ff2206a948c7810f2149e622a8484a34b0e149a9519581620124026856ca2d70124026856880db06fc03685a49523110499a49578f6a4f124a6c76122d5251e30b93c6928b16ec9df4943837a4d72403c607100d250630a9354926f18549a1486f8c3621ba499c6012329213630a884c9263092c95d492f8c464a42496c5f52349248617a9304923b18549ad42578cfa095a487c60712512426126930e84c319ac1304889849a2a42121c24311111fde33a87f689bf093426f432b848e0caa483c24d25b9240e12092a8917716ec93c42178c36085a13dc24304f518be30a862e865f091c197432d848e0cb2198c247066109fe121827e84fb090c13e42d5848a0b52168c24505a10b5e12282d6886b108421a4437884210da21cc42108710956120825484b7090412d44e98c2e13a22afc5470abd18b630a862c8f9f18643e742138c36084a10cc61b04311f4630c87d08f9b18643e644ed8c2e13b2273c61709cd13ae30b84ea84b3090412c42538482094a455c8bb115523b648188ec9057240c4154849920621223fcc9410ff120c64a0883090232504408489d92822272477c94711dd1fd64a387f491ef251c49b48bf928e22fa42dc94710b523ae4a3892091af24c446b4829926220a23a6c9430e99234e4a688d291ab253446a487b929a21ea457c95711d522864ab88a0900b22bc40248f5915e24ba479c8af1239231e45788c6904f23dc413481391ee204a44fc92d113d20ce49688328c9725143254499928a12623f8c9450fe122b64a288ac90432514410474d92661d32325c9070c9523c6487864a91df242432545d591ea1752476c8f30ba923ae47785d491a723c42ea458791d6161a467c8ed0b0d1266467849891a3234424c480591a61262008c80500211ff63fe80108ff31fe400853d58d320a061218280a7a706ac10ac61b04294f462d886298c2a18a22b3c5b70c1a159a9e7c1b104451f4e30c87d2a4bf186c92f45318c3a14c2261c6230985190e3118642a58f010c9634279849609e23fdc24d0ff54c261259308876b09341da474f849e1d3a9e6c6ad21ed49fe30f927ea4eb093493a4275849209d2139c24904e5111621284448897109422547538a9e1d4a0b8c55102e109be124826e84e30924138426d849209b2147c24b051d0a46125829085bf093416f46358c3a18d2146c24b05190a2e125828a8513092c144456f8a9615ba2b4c54b0ad115b62a5856c894f10a42534447884a111a224c425089113f630f84fc88bf109c22f42e7849a0b9a170c24d05c10b9612682e485c7093417144ff8c3e13fa27dc61f09f5140630f85008faf18843eb4345849e0d121a3c24f068d0d0e1278342a6fb06d493842278c46089a110c6230441498e31192628447188c11142258c460892962c3f526f91e0e3c192c4a4cf188c93353cb8b824f2636587908453188c11453c784261744274452388aa148c24653538346189e2d8861503a24d4c31353c58f961e543f787b90d964f0e3aa8790a783228c42753bf83c207940c39336a633188c98c53bd87ea06f41bc53bb8c0e4cba9dcc1eb269123664a8890311b14ede46d8950a76b06d40f152cb8c2a4b2a9d9c113022e00ba9b2c1b126c918ae30a862aa76318741178642a75f186c0cf8214a75b18040bd932ea75731340bd8e70a733142c9cc519984924662943c17326712e8e0b981e0881b2e8c20647a58f4a1e8c33348cb9286232a2aec54702f64cbc943855ca7534d4c0e54843929a05cc421932e907b20f44a188b5081d212e45d884a92ab255c30c89550f9d222e4a0888aa74f1e7c30c83e50ef21f3a9d2c5fb0f3e4e8e0f883e7263b4c749d0c5770aea49ba2b5c5bb0ad503d607a802ea73f151c2ae539d81be082a8cfc17b233d4dde30d9376a7373bc4459539988a211d2994c5b926514e5e216846e9003004447b8800a7170fdc9c553958bf607ac9abc61b26ad15ae3b7856aa54f093495353938cfe199a72fc19f039d2e6e5cd80df1cbd496e0b9820891cf186c1f4925a91b7240c473482d917620b20e9c95711b5072e0e9857703954e462e985c904114e3e0e7938da6a222d2994c54b2651159e2a58566889b152c226538b866624fa9c4c17303d20822994c76726514dae2d6936a8ad7152c307856aa70b06c4311822b044207940f0811327094e1e3f18e52a4ef490c15d9276a70b061499b538382f608229a3c61b268d4e062a5856a9bbb0f640cf840f1bba46a29bfd283116549be30c926ea573186495c41898322))) (q (q (ReplayFast.packedGroup 6 0x188437786a30e6154f63108df4aa77033c93a500b8602402aa9cc3e91c0554b60f585fb040d402ea9c830b2a5a09741348267049217942f0861d0b3a188c2eb858b07920c341a4835306a208ec11e900f02e24ce40528093029a055c22580d72016136c803802f096228caa9cd52d0c3a1674311858b07920d44a9bc1e3047554d647c947aa30f1db48c3547b8b5251eaa99c7790b520ddaa98c6ad0e6121b635c88f310d954be0348122aa57188430e86232a555296a52831caa5b0c2c7fb552b9bea34e46f793a519a554a6356930881571b7c174861f0c3a1674311858b2a4602f4096813102720b5411e90171f8e21cc03492ab02460054a93906506a209740f080aaaa4f00f412955258c3a188c096823d2119448630f8623019e01bc09550fda1fa448487882ad213d43f6a9290fd0562425aa92c2a9056e42b2a8fc6772a3e4ab69568700aa431a54a905523817a546aa90c671299a547a9a0c6e30d5a1cdc9a0551f807a495aa8ec47d2599546e36f8321294b529416a52ed80ca1a6419092ed04fd546631b863f0e01545e05e82d4aa2b16fc11a8530aa27114428584e8a9c7011c0a394e2aa231b8c387550f8b72183c3b393348e4b1c9422d84faaa1b183424d851d0e0e110426a54118c225042a85c71b0a0154262408683009a112a8c3c5c5031e4cec8c3856caa0f16bc2858628819b05b4066802ea9b316bca6c55058b5e18baa81c06f0f0d54062b985830c524c8c10a54ff8b76026c0c681dea9fb17eca7dd3030c5553e63648790a5471d2495151878f0206d48c2c79103c64606026868309021122181c30300a203fa8bfc15102ae135a376c6ed247648ac15191848ddb1bb414b82af23191bb68ce8299248d0ace15982ad05420ae48bf42b38dda0acc14d91868ddb1bb48c054f79772037c76740b1809202c2a7ac1a329313996009801f0329086e10d80cd024133be014801b01fd33b65ce8cef01be39925cdcb9b19d93476416890497ab1a3c1374b6d96da038c06e8bd496db2db40708d1ca9e7527442754f19de20812a77d28504154fc677893f0a8831bbc17046ed854e489a065c0cb0dda03e2107c6ad2881081610285cb041d53b62e38628a9d717dc31454e9823e539e08e802ea9cb014ca71c0c501f55386081819d0441537e02a856ea9bb015402c8568a9b7196c330872e8f0f0a443c386ad0fad5206a40862aa9b317e431454d7819603eaa6ad3b91b09534e97787cca8ef4cd4a3b9338a9a34ce499a816f28ef015c0c948e787d251dc47353b381be144c0a044a3a4ce128c114892f0bda117427e44a38b4206ec27e84a3005d11362db844c8ddb013c0298568813b06dc9d981b7044e08940dd86ec812b027404a802ea95f145ca5754cf8b6218aaa66c6b911e6218aa3cc1ab03d60fa4a3c8214a99707ec11254c98b22168424553d3a8f24f4aa5bc0a7296d531e3bc8376a7834f041ce41b783ee06dc11148e58bea2392a62d46d08694f760fb93dca98723ec96554c189e614faa5fc1a3128113ae283849309d54fbe0dd93eea4e705ec2d681eb24e5467e30081a3233d52f60f593aea4e706ac93993d28f571eac3eb54bba556206aa5cc6fd0f7552de3678537091152d602a94b38d1e09d2a58c19f24e64ebaa57c0830c4d1a9e2e4862a8d4b1a9c35285a4a95b1de4a55d49b0c5152a608d8220839f068c0e754a7885a4e7a9dbd3b71251529696f887ea94707c4303820aa8a317eca2854a187ba06ac49b840ea93f02a40da928ca93b3bc4105549b92aa23e28d3c84911511c2e77891a68337184438584d4832f066c00b8196a93305ec4a0549791fe13b2a4ac5c10d961212a49c6a90521524677893baa91f1074725548d867a0ccc3b8548b915e210246bc5ab11ad5226067802e91a3242c4684909819e242238cc6e90e31521e0bd860103d652167f092caa9074a149655481a81623e2a3fc51d09fd51f621485f0a8f717d431447278e4e13eaa3cd32324b951de93687d2a6df1a8c3408666912f1bcc06a82e2912b225c44a8fe312b64dbaa3ac1f507ce1e7c98e547380a209d2a38c68728df1b8c3334213820e084a8d2c081234951b64638862a8d71cac3948666a8d31a24224546783f2047411048e783d6239aa32c1eb0429518e22f85a4a7c706ac9f154618f3222baa2fc68d088951761ce88ab9156254aa2dd2850c555166999862aa8af031407c54558f5a1f5aa29c59f09194fa6778928327d151460f58208a89f4ccc316544d892622baa25c053088d51262d181e0a88f041c10b544588a24d6a99ed33d08e9510e2fa85a90a2210b49f94119823200ba472c8e50abd51060378290a5f7192c97d543f8db222baa1ed3230c5150ee05181dca873028c0f25437867a1d4aa1ac58d0b42078a402c77927d900464028010a8671b2433354318d224aca47fc8dd11fd50be0d881e4a85b141c9ad542b87c607d49e9542980d60b1aa13c3fb044550960298448a80b1484a025423919611c29b0c47708ea156c9b0542187f60de23c5c2850f161ac2a0fc633047d50762db8769087a4cd2a0dc78907f61f5aa0cc1030451505e36886c908914f8e0fa93e2a82b01a4056541391ba214aa08c7a50be1503e3c283350ea550362e987cea8174a6c977936fa6de239aa04c6670943128439184faa80f07ec11452a7819e) (ReplayFast.packedGroup 6 0x17ec2d79480860f0a340118666815718843118ce48007166c310859d0c460f241e183cd000602ac12e834906a2220caa48379060e451c672c3d907b63542183c61f0c4218742ce86230b16100c0939079047604060a681e2815702ac1e183c90c42188c7de83c9078602ac080909685930fa41f28d9c82030c1c31086231d3e359c1f38ebc8007000c0558ce5203602e41e183c905d21884311909702024034000800500764114164835506960c7485b909b110221f43a4888b10420cbc198810d06b60f8caa14ce5879a0f0c1e4800301b217942f0824904ba0c041a4835101ae220c31086231f82384465f8cd919ce33940fa83d90f3e17e498e4fc18b36188430e859d0c46352c71e8e152696382c711c40306f138463118e112a5634fa708c8830b3a17940b8859b1c220f541ec8379228d38460f585fb11064e544268411201a350498e93a50f2a38626a0c6210b3a162c5cb8c41148a4cdc0f148838c4218743118e231a82389470f8e1119b6203e30387992745040608080ab07860f2400182e90c3a188c80d90971f9602e480682c9063a21fc19f9065047608f40ab80a5014642a470e8e1f0a22039a164c6210c460c84440889d0592100485183078816427a164c61d0c460d6c84f838d20ca070411d41018156000c1748075059202e40978101101e204c19f888301ce0c1c19090969f7b100c851430789520f24001861d0b3a188c2eb858b04ce09a4186835306a2078c99c823b2566422425b907c859302ac1e4861d0b3a188c2c5901b06a2078c11d9016820301d405583cd07860f2400180d90c421874311805f025e02240e0823b02b2419412e8b63171e2dd45ca8b93172e2e340f583d90c0e1e6498e40ab85923ef417480032a4e216c43f825107860f2406c8313060e02ac080430780ea549c42c883f0c3a1674311858b21aa3f04876953720dd0b267de82e90006549c430881310b24c0401e825107860f2418382c922063fac85e900722424082803c61d0c46017c0978089038208ec8374feb80c242b2164c6210c460b2420190f2859301d41644f5187c63d42164d05d2a7e54c416443079f7a0ba4001952702720c1a7dec2e90006549c42d887f0792187c3118feb200e3ef405b8321025a54bc8065007860e1874311812d047a3f1a7dec00301b209447de86f707920ba4a9383c306263fac42d887f200e033caa2900d8c3a188c0968131047a405a803d52710c2207401e861f0c3a188c80380e7025a04c411e952f202d401ea93885b10fe12a425a84b7200e44fc8c0804d229e403423084490c9e0b9a806d52124ea455a803c4b70952401c230848308fa450ca90927522953fae00183c9007a0ba4a938861103a3ef430f85990b3618742ce858b1fa63fac80684a9096a12dc87d90f508fa14ec0ab906ea01b187431194cd01cd3fae05b80b9201a40827decfbd2202000c7de8feb017a0ba4a938861103a00f41e485990b3618742ce86230b163f4ca9280e7095241bc11d823d013602940ab90fb096651a487a50ed86aa0d2c878910521da0e4c1ae87490659549630e8623299b04b411e906ea0170d8c13e4feba2020c2486a4fbd85d2000ca93885b10fe0f2430e862301560404183812d047a4222183c85b10fe5512080c2e90612552a055c2e90006549c42d887f04a20f341e480d90c42187431182cf062602ac190812d0276549411e90810e6e1fba001c2e90c42188c80583c9078604047de8311060e53347e08003080644da7e0d54921e5000e17483111fd6216c43f8863124e216496183072a961b6c16a80c1016e19dc1908701025a12a407d8013008e000c7e0554b8c3a188caa654cd9fd6216c43f861d0c465334aa5954d864204b411e906caa973fac42d887f10b24b0caa5901125c63f62aa5d54b25c6409a7f5c24104ae094c12a80410ce219ec7f5554b8a2618e436d825510b621fc9719124a99b3f4c88090d5202219dc36d902104aa1bfc2894fbd85d23ffc7de885b10fe5332001c61f0c4602dc001812304a604b4aa3c85b209b21fc190451381820b52080c1012a8e3ffa080d54720160ba41e183c906220c1c88090d52a9243cc36d8677006e094c431892710c2204c42c92c30c3e187416a80070e0212a408090ed0696413487881c7011a0224230812d0a2614ec87d55498c42188c2015547a0160ba401b825310b621fc1e183c90c42188ca669547080618743118321025a08f483c5547806e094c42d887f10b24c04190861f0c3a188c0968133047a405c062812300ba01bc834827b06c641d2aa2c2e90641533617483210c3a188c096823d1fed45660308280a023187c3119546a01b187c311806902553fae33b8feaa00f187c30e90070a753e1636f82d48a27187c30e85150a12144c7c25007825a0c827fac6710d2a533412a4feb9fd645627dec25304aa19ec8088671201a19f4803803700823ef4aa28ff4aa8f051c093553985060622488c331001e24428a3c6210c4634fca9c8e1aa0bb18843118de31bea0f9c69c4feb9fd641748b291472a8b1594a84427f80ca09fa805d00b0792188430e83c3079a1fbc366952b1bc542b634e827ea017402c7fc83c9215a166430e86230b16419411e815102aa3f2c16690a9091a11b46f355438802428aaa0c0650d3209faa98c61f0c421bbca98553f8c3e)) (q (ReplayFast.packedGroup 6 0x4b439a90c30526000c38b80ff0dd202dc3e0906f211a546c83647c18b161024055859b0f220d5451f90c306a63f02169c2d306611cd62cd858b0e6a1f02520c5a9290110160558409218e399c0e08a3f06a20d540c7914f214610147348fc7025a41e40a881491fb640ac01b8a409f833f048324fc78cd219f433d8677229a459402992f49ccf431c204861d0c4608ec7334fc1a0de0bac8364e69a28643ca733d54920f1355e3b1879096c71a140288270947f18742ce86230b1644fc0f049f187c232da202c4091f810406832908905f241ba055c40913e202ac6ab810120420bdc17d901b20720d4c67241019aae101405584090c3a1674311858b147e39a45b18ce51f8e102c88082fd212e0d440808e669f8f43c417d912499cb166c310861d0b163392734c4090b36188430e858b21e60bdc17d90a3226e0d4c672c7c50fde1cfc3c84a3f8006339430e859d0c46162c51f4d57880a02ac4f88409000618742ce86230b163fc48008fff081640146728a3f86a208ec080c1010479101605580031fee41d4837840b05f60bb483c9089173a41b2055c9f1081202ac51f90171fee41e483784051f8e41a2202c0031bb6187c2cd86210b3a188c2c5840508060ccc1bd828307220e9c1e2824b050a04ac83693a3005202dc3c8876306a61b5483282d7174b1bfca934a3f815627c42048d57205640847348ba5204e000c30e8623047628fc8a5909f203539a68109027000640d49f182b71bb5355e20480030c3a1674311858b1aae43cc11d823d029a55240f183c51cd1355e30f86231aae05340934d578812000c30e859d0c46162c6ab9549078a08ec0f18e6986a23f2c6ed93a30599355e20485990b3618742ce86230b16400ca9b8fdb0272000c7e98ddb0b3616741a8834b200e0b141bc90dd041e548c89d40ab8006355c7348e6707aa10242cd86210c3a188c2c583c5047a2d8c3f787910d9a1d143638a3f1bb602ac0a68fca9cd341d4205906e9ccf10248614d578c42188c6ab8d5f07b2399a6abc3e107b6355a6a0c749066133966728d41212e0bec17690b1173a42526a0c2fd05ee0bc48808b9d21a933967ff8ff905f20bac8078ffd173b1ba41d382e094870ab417b8dda948344bc12c4a3f800616742c58351228e078a4f8c59b0b1633944f890fd13e70d4c3c849f182062e747348ce508121874311823b038208f409693e30bca17842cd859d0b163f641d283a7078a035c3c8875506aa078c0b88a431a8228fc94f89f313e24cda51fca41147e4cda6a0ca39146e4cda521c621148635027ecc4090006166c2c58fd907a151a60fa93aea7c7166c2c5879106a60b348a5c61d0c46452c11e53a38c4218749a5c6cd0fdd33965ce8e690c4618842048103174a3394001914708060e948abc78f06b1453e2049548a28f1a148a34ce58c3a188c0eb823a974b188430e862319ca05743a28ba50fdd1f063e08790a28f0b0c0258270a20b0b048824e699cd24014800840b1ffd39a67349147078a431a8a3ce6916c6040c204859b0c4218742c587ef0f221d1436686c701571024001861d0c4608f411d815d03ae026c1388359212202aa5b1c4090b3618742ce86230b160d341a9835506f21e3c87e823d0476078c0518b629cd31024001861d0c4643cc67291471cd20d4c3c7914321460bdc6ed82cd2297028c11d5147a1e6000c3e2913705f64e1a897c05f210b42144304e698c3e17842cd86210c3a175c2c587ef0f221d1439f8739225e136c89b913b05f612d42708e68a10b204c0444b9d82062e740af906f025a3fdc20480030c42188c83a840b20f22e94310861d07a21fbc1d3873d0e8a41b4846908522330bb4a91509f8552376a5cecff7173a41ba7ecc7c30f212e961e28402973b10240018131173a0bec176908920da41d42059079074e24aa5cec0030c4218743118b77174e2d945d081eb07c217ec9d2931d173a1e541e28ba49fa743cc88c82b51fb53f2e7ec8fcb212e0abc7e94fcb856a0aa47e54fd9a1e2427c1558fd8a287446415490a29b3b367412d5133a1e6446415b9132a27f08f40a881e2a0d341a4837428f8d520a3a56ac6210c462b5457e83e7141d448608390169ea33d446db4f1787ce3c5a490c67512414416354806b051d3f9e36d82d48007188c31083c90786100c0019105218e166c2ce90911fce0d241bc51058c4218743118cf91d6e3af46b393a51d3d3f1e1499075056e0ad47e351038d5a0a2a834d069053a41d2842d085056e41d287dc61f0c462ee46b981071dad43d636b8700a1db0f841f48e8ca18f188431190c71d5a0f846b250c78c42188c1ec83db1aed3f9e14990f322320a7415a82b71fce431a861c61d0c4608ea85ec049015d42de35483069f8f3f1c84d9084a12343f484890bd21e20a5c15790b6a12343f41499097213e0a7415a909121363f2a85ec293052a0aa415590c321363f6285bc29321fa42f484d8fd2a15301ac1464fe785160a24354806b1fcd19460208650a13701ac354828ca0fb017c0455007819e401a82ec12f208b017c0444b638c4654f469c83e91bc127064e0933716c540363bc93e2a00f187c3119121058a0534a9740ab8c4602ac69c83dd11893f0667290789f7b16bc7ba4e1187c20f7c1ed8d8a9b3b52ec07247c18c4218743e087ee99cb1874311823c9107) (q (ReplayFast.packedGroup 6 0x4eeaa2ac8fb1de251429e6c78907ee51541bf93cd07791416228850508e14fce0278194a577181c95d458f8b3e163c36793f2a5771bf4aa5937b0f75147e28f92baaaaf0f8c9ab5555a906528a9abc5f926ad554e034802ea89310449cd820a83fb3d5ca248f5c82e307f40b855518786376aaa7c6050411524e05181e5059a0b140d99492a897131ca25537787ba06ac9bb554d8c9624d2aa5c60501c6082aaa4c3d929f955160fa8ff8a78314cc26c52b5a56a1c0241ac16910691106220856e82cf059c0b493c0aa870cc431d825a906b20d4447553f863210425ffcbff04ba2ff2a9ec0dd0415215642a821485c70f0c17183bca88b1414a2253c1a78246a2a9bc31b082954c62ff9326a25f1e6489787b8aa5f146c31a45358a6a18c2a95d2fd0625508ea1188fcaa4b17e4315530b865e4c2c16a5523895e1eeaa90c3d91d55173e30187bb0b9e12e2a8fd37b0415334e669831b16cd545e679817b18a153361f08e88a7c3141c9f04f1787d23c5a42ec49310b937be18d8deea9931e241fb9454a9771a2422254b5836a529e054928ea92b180ca5c528187c23192379c6f3094d1426284928091b34a4c2f844bd91b212f242ec50909d116d62da885c88b3109c22c54618632395aa2ec6f70e6951262168f64a88f234c427543987c20f747a2543387c23b9aa14c867257a0cc2a13c3dd1d2d4fce053848ca7c7517499350038cca19842149002a003196c2138661085240029e3c5010e7a13f29d1d2ef0fa54e7623e847b059a4dfe02c9430888f111c22292cd009a1a0c16643a3848a091c1d153738dd20b929acc47b278d13be27785f0a5eb041c27452f1895a22ba976c371068d44fe163913f059949e63468053256549863cc87951edd437630d90dca337141ca7541198d1609d208ac115023145963478272a29f149c27f445d88ba14020b2c61f08aa05928a1d143059945368c19326a2971c0c3335143a85202b2455c8ab073d1eaea8887ab0e1d44fe0358290a277162c3e75137a2d6077a85bc3dd07b23c8a708ce11216e36b2897d37f08214496009801502410cde172864f04e903ce213854d0b4903b607680f3005d05c619b81af02e144062c79448a1fb093c125837aa1e70f841ed8d7aa16f0f6485b50f180d2011c0575027a04e40942d249e18a8e17f446949d393c2278c017409193a62744017408f811e000404850dd83ea518286ac1b52871431e5028a09005d287e50f8a21005d345e37e8d5c8bdb0f6c1eb8d168b1b149431a858d0b2213f42f68220a18717f4a5350b787ae0f6c6cd430784960c1a858c24b216d3fd61568ff4a1470bf4a8f509f85424bb2676c5fb29012db65b68ceca12f18149ce42c987be0b2284ac2ed2a2d1d362a4874c8933108c24c508d83d6466a810c62120410e6e346839a86071e5496d40c981920c0a844c0cf05bd41e60de942684af090412b47f7807e1fda836c5a90bea4fca3dbc1b120d91e0e2da87b686af0d5ca5a433986721e0a83ac32707420b3c1a48312a0df1e541f0931c9ff30e7445488a31fc625647fc506d845a4d620b2c54b02c9139e285845109cd41a694d861b0f3246a40fa857d115d13de2f880d109ed41963c49372a08b07ec31187a70c2217c2820c1fb044140d611581b103ca4c6499b502b8926544a810c54d084e17143be85a4a037168c3c84a4d949a2cf2808c0a30da5403e29984d6949b2c5437e8a4ca00f16d430493348e5b10a433084270cb6149439650058a5a121a801c7b30be11cb639684faa0031cb428046ed8a6e121a159c2b30dd93ffe21284270b86122a7fed4c925193fe60fa8ff787ce1f3c7f8c58504293f6e299819a87730ee42f84fd98b86109421386cf24c128fe3c48a3e9fa70f9ca234fcb8a3a066a588c5031f8e066c580cb110a0e14445804b119622142c57f419b884a10a40cd4487884a109c05285c3090d1c9e21484270e4d3f1e212842729293f062fa94ef28f539a60f8876a9ccf16e42b44cef8b8a15342138781147f06d42d249c583624c92499c1bd06f91f0612e82cc8f7b148493c47b78c1215a21cdc56508950e661cd85d307311b1636294328ed716b449947358f6e17243de459da596166e97893a68b3318b499182168b1717242e99356880b04cc822410180a61a2497a40ff94fa29fc33340ab880a0f1405584090006188430e87ef0b3203fc672873f06a60d5487e8a3f1bb6430c7338fc081ff16642048405078a187431087ef0156000c2f185e10b36175c2c5859d0f222d8c3a287390d8e1b2c36090911bb604048618a3f0696013c0c787530896135467780ff004e0324328c6f50ccd16762cc84090156000c1a983550f1e43f451f8ddb218604022ccc409015610141e2858b0b364e8c3c88355147e430c1a98391059a40442cc89c5074e41bc83290892082405c83686770ca116662048405078a4e8c30e86210b16166c3c88353058e0b3403580ab008e092c1aa8a3f218616742f2834d02e21dac3b687ef0b321d0c97a8485015a1cd4077802f0f82399e1d389c5a0ea41bc20590788f83102405584050c3a162c2cd879106aa28fc1a680030bca178c31183bd0f820f544e2899713ee4e545254735881202ac20283c50c3a18842c5859b27461e441aa8a3f06a60b1c166806b008e1fbc3a185990ed61db497a8485015a) (ReplayFast.packedGroup 6 0x3942973c3f525cd233e42588cea6cb1fa472952d384564d9292ac38d25a6579a91fc0350cda11ac2ad843726c61aea91ed255247e19d491e52558cfa19dc92a560f836208bc820560d8f020de2b05c5b106ed54be305952eac134c6c9be80490331581e32686a90ee21e42aebd5d7044d49ae3cc926aac0b51a420854598aea5162aa6d54d0eb9580e3aa890e9ff34efc0b983270eaa0d620b3c79907b207d484688070c0e3fe47fb81672bce1d244a488912b46169c339875cab931e54afe5585a7fa199a28dc51b2b0916fe1a88312819b08bc2df80cd2b914b963c092e4ac031e7cafe55ff80e60a32066c0cd044550362fc85b128d2577a9f1c79927c51a9e45886a7109a4bbc2ba940cabfb0e0c95b53a1a7423fdc47c55fb900221daa11c5970b12078a1e0c5af08a2508a121c3c104850b4e31c864505a6096aafcc6a9261119462a6854f0bce17a432855f78d06112a289c6db0a2557d62588467086957ce23d84448fff156c3ff8696aa8721cc955888b2a8557c63e28710abdf1c3426c55ed8b4e1d72af5c2f31205031e07c80c7044157a60b4817eabcf1d2419755e58cf6010412c55e38ce209628acc35f22b1578614b8258abbf0e0c9b3536d87c221ba0e7c383039d16362d9936c8a4b14942c64b63836608ac08b822090070c2c5b1475f82d2156c3a4817f10061d7aac0c17f2b0210e2aeec01f004a0492a96c4b72145516e2fa85f70bf634c2a2ad4550c594fdea2d857727ed3e6630286071f314fde0f593f72a59576e2fd952d1de223ec316459983d6166268ed5cf028734740a15159a60220fc8ac8641065d576694293baabaf1714066c1e503c201a402480ccabab012c3428272aa0715442a58198a26f16ec0c69136a7e3180c06f93f1294504be02f8033025e022a9c0c50f27bd1e1e3c39503037608a2840c5bb2701402e14e900aa0ff41fc84085f0920323e44508901073924de3ca83e103d621542088585126d574e2ff95b2aabb181c77892832776557499355d1908225249dd93bf2abb05ccaae5183a4ba460c9df43379cce1dc200bc34906020eac00b8345004a0cda91dd23324760a8491454638252518a1b7c77906dd573e2fb85150c59513630b85f7289905b60b68192ab9b152c2a78770a7d708bc0d893eb2b91572e3c487d6a2334b2c48288b911f63bc447c92ef114217ec2d8879f07b607c43e8839f29fa104410583872231163608d858d0466176c2ef84fd0b42088210cc8f9043157260d8822f044d005e00b801507560c04172865f0689571e2358434ab8b0f7c9ba8302ab870f740d581eb10a94e169c281f7206952c60bd94b0ab8317ec31555bf837e0de2ad9c17b10dd55fe0fa83d9042d50de1f09436aa0306d43c090fca74307d43cf93a10c5d50de977929b2b65086610c82170aee55fa9efc5f90c5915ce9ef88f90ae52a463b485b91521384685b8e108b1b08cc2c6458f8a6e163a3c2c785286d430e2d590c2a1e3051c87853618b664d8245ec03f117927064df89c09223091c48840cb8a96032a837c5f920dd3f4e4a6856690a70f9c0fa81070a1e3f4ca808852ab7716bc28b81072b7556f624e86f4a29b17e48a69524ab2b1d9c2b3541380ea1b4424552f58bf2560a7fbc1f525de4a6c3cf8ff68e57188439545c7835656522b9c1070a1e56bc31785cb0b8e15cc10b941325e956aea0595aaab77114442955b98d8e1e42adbd509009a112c3468790a69b0f849a655b58a1e4f7aad9c2170432174c2bf55b18a2e5412ad7c50f0c5a4f7c47c55ad8f221d1439f84d89f0716bc2d48f8292ab115c24249478a1e041c2d7891d08a223e442981d3128d24de4aa88b08fa74a6c97787d10fa6174c7f846a787c222c445b893725de4ccc353857eab5723e431655a9874a0df2220d4b3088209d2ad3c33b06f156963d787b10d8a4a4c3bf8790ab471e543dd55a18eaa24a2acfc38108255676aa6875aa94316c41c194a0ab2f20e49a8929b11fa565a22ec49b08b9566e36282cc870b02041c25599a6663f8cacbd4cf0b964ebaa40c5b1033e0fa43bc94810b16172c93755958ef249ba4abc5c112ad564e2dc933aa89f513c4ae4385870a0742478c7570eb223c29efc1d32536041c10c82170b064f7aac8d4b51d7d563e084871f27ad56364428320ab17029c166547d9cae09746fa47a58a9a51f222dc45b0f494e8e9d188f8812f16242a88097005d56260da8e22812f025c9da55878bf224a204cc099251d561624d84feab07460c3dd55819066230aab0c3d92ac1543603a81e2a8ff126ca3f48d98a96187c24d851d0e4a23629b4c61f26d153b62218568a6bb145c041935ca6c722fc48a472b89361cac9b1485390a64a6c46e88f929da13a246cd50d11b14d8e333929326c555fe2e58628a847142ca119506a8b717eca2d952caafb116c2d2557b82f6157aabcc17b28a155de2129334aaeb00640158192aae71a249595571806e19dc12c556fa572558eab1840eaadb0f84775439b80ae0e6aab5c32706f555a617e920eaacf213420855658d22112a826c8ef209950b6228950511f2074ca165469a8b222da991c3d9264651a20b8c18502e1496e92d933886ff093c125837eaac722cc7789390aac30f7474550b787c242daaafc3d907c23d62aaec7550b69556e14f8feaa4431f54910555982e6))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc461827f00720a4c33a82f505de47848bb82bd088247b434c886d253909fe13782f505de230c174848f0c821a648f091af23da014415e94b3240e45dc13f9212891f0a4c33a826f05ea0bbc46182e9091e47848d7844100a245dca599213247e1aec8ea891506a22052247c293091e19d4137929d0ac2245448d88bf102610d4254829304de0bbc46191e123da038415e812d20fa45da2b0c2930cea1aea247c67510d9110617491e1235e47340258d308683010c33a86970ffe134c320891b0d6909fe33a80390576158421a86fd0eb64c5435e426fa3f2123c8fd867504fe118446191df05d20d04220826d04de0154025868523a645d47fe91ff0576071c61643419186477c24791fb0cea09fc230844105261bdc174920f2cc60144a59920328e61a148ff86bd122a22fc34b91d3068245d405380a92cca159c0cb469780861a5a220c44106a2010c8e9448f84fe118446191df05d21a4402c92b104ea0a4c8fc86cf22ea451c15e91ff23d619ac34c86b9122652cc1a49301107e480c8fb8749091d1b3e8fc88c323be0164174869125620a4c13f84610dee231c8f582bf241e47fcb3186bd110e246c8e98813006a071c36748c79186477c02c82e90d2209d4958829304fe118403088c723a600d40e3808d101a32841a491f6994305a48ac48c79186477c1748691110d205645f834088830d441a991d324061a5c1a992030ab60d2498891f684ff09fc8ba88c323be1bdc174920f23ea598c028844110064ac413691ff23f60d4423582b923a647e40ee81c71865110617488c323be1bdc907966300a252cc901867304fe45d41498441110e0d44342869123fe47ec2358561068300e423584372b8e154c2548199004a0d02220c2e91186477c37b920f2cc60144a5992030ce609fc8ba91d3006a20548fd92cd2aca133c2a98441069247dc8fc81690e92071c0bf95ed106d205601a829305d2230c8ef86f7241e598c02894b3240619cc2ad8ca1118e20548fc81c726221b3c8fb846b069247fc3429472994300d417488c323be1bdc907966300a252cc90186730d2e4b1c23586fd23fe1a1413a91f90692071c3af91f684ff230c8ef86f705d2012c8a391ff0cd6483cb318ca105260af48f586990d6e244c980827f239634c60a3945699430ba402594b32406483cb31914723fe4ac413691fb06920d448fb91d30e92010c2ad93110ffe4b1c23284a923fa054cb3248c385f20bcc8fa47c986b60d1a38ac1691a811b3e046808f00be04b4a2b91ca8cbf0ba43479473241e598a2b7c55b26221fda19bc4b70ab6328208cc119235a0bac8d5411985ee0bb48ef40e1acce599417491f5235e0bc48f0868b110e475401d83370f921c5438b86e3242215bc90980e1259a4ac402c943108c21b3c14981190aa648341a4866d0d2a481435c8749122a23dc3ae40e185d20bc48f0868b110e475401d87c90e2a1c5c2b792132412156c32f8bb501ba038496388c310663c041a4818102d2481232fc2f123c20ba43458887234115be32f835317aa52cc3b8829300b2012c3668553241245dc906866f08d610dc2b0d3630d790cde8d782f123c21a2c17485610f8e0cdc32f87168ac30ba4345888723aa158408c8349240a15bc95993c5259915be90991d5241215bcb344561a426506c02c92090ab62ed406e80e11a610cde443835329661dc419b856129b959a62ad867926222ed407092c6accf0ba407e566585d2483c07e9662a9670d4ca59520fa41e0bec17a91f4a41f4804176920eacc746bc8da82ef235949c60519270ab3f0c6cacf566183d617ecab344a1903a039a22ad2b10ad9059636584550f7a0594250843d269d597e11992d08fa70f843e954ef8bf607c406e94ef0c5949be2be857b24dd59764ac884f0f3e15fc8d4490183e22402b2dc3db29f951b633e843728da095aa6fc06f0249506e02c94de8bdf41e42f7941aacb308fc11e81b1280d49ce1ee838324e5595e300817b07b221bab2ac6cd2611594e041850d028121560fa885489db114428684ecaca343bc875835f21751e8e3d1940ea973181ca5c41438bf6037418c8142ac9f05ec9cf564d87c24e52b25d483265d4e8e9d192caac93067c0f583e124dd591e193964584ba0d62b21d54b0ba65252b20c1732c7d55ee300957aa7cf238c2e993e6ac7f1db4ac9563d8da24912b1dc77d1015142630280df0a11522e30c86010a8e07c49d6879f291558e60c49338ac6f07ac837537ba6f6243ab1ac8411de24bbc47d87cf0aea18aab19c1fb036208ac1115631836208ac820562f8b8a4e12b16c1eb07c2082c420929b25de51942c293ecac57027c0f156298eda42020a1c1430c590516a868144ac4f040c098822907aa1042b12c55b0f71588e05181e2ac431d54ac3524d87b24d5a922c5c1091948e691c9245052a4932a72c4c729c903360d880ccac3f093c1258374ab8f19bcae3561d8016001c1af832f0c820a029a5c67f0e1d4a369a58790835f02a49464185835e0614992561ba0422bf29d4d3a90c554c0e98192caa6ef05cc2da402783d64dda010c021004e0492b0cc49f0249585e127824d0779585603590bc81a303440924a3f8c4228fa277c4ef23c1367617e86771b3948b617a922c89df47d417891ae843f087c277561387c207ac3ca92b92c2316149a34e51a6ca) (ReplayFast.packedGroup 6 0x17cc4b092cb0bf623ec778932f041605d45094a1f884a2cb4a878b469427241445c88f925de22840f883db2bfa0e741cf87d10f9e104405e86df0eea0bb49854961884a49a2414c41f0b5a4eb40bd88451de24d4447d81cf2596211c3cf8828908f2cec56781bd23b920a630b93ad108218042a381f1115e125442288e325de22842d683db0fa20e8c3e7871f0eea33aa2ffc52f084a107c00d802d0052008c4b089bd1446287c0f8879f07b6543c50c85ad0c021dac9d6948b1082211424a88a125de238c1ce87d10e921c7c675452f838214bc2ff89bd2422286447d87832596286a2ffc7990c4617cc2ff81bd23f229ba2ffc01b005a00a40119203084a181c2ff920d156e2afc567817307b6483c94c45ffab92503459d45f3838216f43c191c5165a57f455b452f93961e642ff85ad0a8e19941c886610f6a1ecc30b81f1275a05ec2ae8841108a211c778884b11424bbc4579351105222cc47d89530926125c0e792cb0f761bdc2f9923f0a5e2cec90683db0fa247041cf840f0822138c2e082ef070e2484a8d9653160914be3cc923f084a10a42de91c11566182c26a852f142548fe3b98781159e0f6c3e74a138b7a470474c45f39402284c50d80ab0c160d5a05ac5f3016a26f43ec8a21242223ec96587df143548462128ef125064eb49dd93bf2422286205ac42507b248fc3ef80b524124e54934cb372a1e2c8a904c425003600b4014802313a6543c4f540b5816a4a6c47c9657241148fe3ef921383ea0f649ab80b5109e4a0c778842513ca4eb49dd93bf164648460b9920f8eaa4682902c1f527a517ce2f987df241e48149d68ef111f649743ec8b36a41f1f7c2f985ad13964eb477888fb2a4a29ca904d25d13c948163ec89ea8be729bc3be84252a1e16e48e087df0be615b43b69205153d17ce3ef877d0b72470431080f3033a05cc2dc84252a1e070400d802d03261db499a85f3241a0e0c9048b37128227aa906c01b005a00a40118abf2c960242904d40d07062794997939b26cd4816545940d152d480e4f2940d01211e0e212801b005a1e0c80391ff8eda064a8fed32d1cbd47763c091dca3f716f48e051df8f4e477a8fcc5b90f0203ca8fbc5b90eda15b28fac77d267e1f74a6d51f1a50654c28f6c3df298d47ae3b6893ca3bf188c0fd87a4927b16ec49e51dd8c3a16f407951d387e206f4b0651cb858657528e2c7812383188c0de80f2a37705cc98d51ad8b5e4e620a0c20b028207a4a0c514b82aa03f2384c70922952346343866684db01541a8826c8eb71d24446893b0e2a1d6c1c887b507a10fce36d909487df106c3f687eb1dc61fac1f98eeb07e20fbc3f588d11d523a6468193a70b3a25646308ef10362556499248d18fd61f9c774445388a2114c46851a5a38a46ec17591c0a2cb0d4c8b24de7a34a30ac0418de6a34b02040428c58a33f063c9bc517591f63bc4a51516faa4a15d49f651598b62531a83eca650a1629a27fec6a50f213c060d892709cbb104c9c6858c9c9b0f741f08e629a8304c4a4e47a3852e493a3b2c7650f4534c67fb8841265d33aeabd964f0cf2567246cc79f11b123de96281fb29921eb447b475f8ebe573a5eac0df2b9e4a14102493d831e15b248dc7d325b124660c7963e922718ac2bb91a8912b06ac44a836e91ef4a9c8b783bc91b34dd43e8426f84de33aa463c5b326bd230e3009382917f181406f81eb29e6497a093c21d024d21b62cf877b281121967269462902b0e0c8cf47ff83d61daa3f9c1eb28a2219410a475fa50a425a399d26907791b3e160909a8d7747c415891dc8433041cadd95b504311ae61a98bd48d6b0e0c0d18691a75a4cac9b5465fa48e0ab49204561802a058c0ac84f3025513260f585ad2961123e2d8844183460e121c7c60d11b10d5e014802d04021e921a0c515234909fe30095b284df05ec72e41d99de24eb2070c67f0e661c42012c8c304de0bbc01291e08183131c9ac404380a61fca012c02504de0bbc904826f05ea0bbc174869100b24ac4443827529660a4c1a491af240e484c8ea92050ce61d240b480432416030490682c3057e45dc8f681c7006a3284030880d105e02340bf84610aa65592060c1690e9219cc14980c122ee0af48f6869906be1adc19792bd122903063a4846d038e1af44898915123220fc47b889f0e2a1d6c1c783910f6a10241e8404380b20ba49588293098e4b34a18951d01c211842a99177025a1d740e3808f102624f2012c26f05de230c01291e080730914060805f0fe10096012826f05de4834021826f05ea0bbc37b966305d21a1444380390cea0144a3994b30692481c8ea9213240a071c2ad81690ebe1bf4ac04043804a09bc177804322ee0ba48a3920c8087230c1a0826e804b10ac13782f505de230c174827f08c211ac232804323c201541ab8351235e45dc905815301fa03e4264801d004a02b40cc81d92669010e13782ef0086475221cc35f04f9010e461826f00860d0617791e0808709fc232846b0cea09bc17a82ef0dee010c32f9213235e45dc905930d02a60a4c15e966523da12a434c92c709a6246c35b404384de0bbc1a992130692156c021827f08ca11ac33a826f05ea0bbc37b91af22ee482c902815326225994254843884ff09bc17a82ef11860ba413f91e1235e014498694b306a2484c1a091d484ff)) (q (ReplayFast.packedGroup 6 0x6c4b0d8af70a1e124c29fd44f274d0c1e57b850f07c615ca10cc4870b8a066c05a8a690052008c10c897d155633bc8e28a0f024608f48904219890e17140cd8a690052008c18382190a7e33bc8e287eb02461f6c2a08711165e142c2878be28fb702a43688ffe8e2343ec818453f87aa29a400d802d0052008c55f897b0a1e210a10cc307090e066c1c88a69003600b401480230a7e2afc4bd850f0e221f747ec841b159e2abc86383e704311c460cd8391090e3a6429fc5c514d2109400d84290cc219942a6802d084e00a432d8653004606d451f8cef0f0247141bc85d702460d143f380030e6203e43f5871109ba14fc5269161207213848a943078fd60c1a20dc029004608b40d88125044d0c1e1c8841b1d321984332865b0ca606d43c0830706f9106e20d87db1d31210e2b983ef218d1f6e332802d0cb6008c0da878126360a341bd834b0689121e53480b50336121c2bec7eb14f5124e24989e50c0e18044b0452f884a2c0ca878b0a892717e48e044878fb62bdc212848715f6543c57a85f50a5e4a6c977857d0926283a2bec5c5238a06c455593a72c3514be57b850b2a6a2bd2249d42b28ea2aac0da961a890f2bdc2438af3200a2bbc2d7850b13ba14bc50785f9092650f42be452f8bf21e642e2852e8afb17e4314942b11f62aac77895592635124e2fc822b0c52283c47c929b28562aac0da880f2c35121e57b85f90722124c4ee8843090e08ac8cd8a0f11f24a6c86e942b0afa2aaca328ad519dd210e57b85af0fb72bbc3768af8890f141c2fc87990b8a121c507852fa38a06c4555961b07ca52b2243c4930bf2466c47c929b21ba50ac7db8cef155508061198530833702d43f68a62816b02d4100819a86af08d4a1d42018fca1fa459e40b5833602d442a819b108614bc53483570c3a33bc1c8801b005a00a401182010122181c3ef87990f6a18740fa83910c2e15348018acf0c16284c2498ab286af066c421852f14d20d5c1c8802d005208043f484868f671e6430394a327761eec01d80bd0c07039c9678fe6890f1ed430e83910a9a2c5430587da86af1e640fa861709260d5c4f0884f24bd0d5e3da861d0722198433287df0fd21ecc592860906ad066e421852f090e29a40cd860316761f7459746038f3e124c0fa8617108e25843018a12908f1e7c24981f50c2e17f4509419b890e2c4c2438b2f108614bc24389e5016a26b41ec8409072229a40148023033608f4091897f020e474480b8cef0fba10020cdc5c5084a10a42a684270a66066c59b8607108e2afc51f8cef1676175c26b80d92c59211e0cd8b372856215c4af83030fba2cea421c487016a0e44332802d0c46211c4d98ddd19de0d1c4218b2f16762afc3cf89cf045627944bf8a970fc62cdc3038303252a4adc4ac895f0eaa0e0477888b914724eeca9f81732c8a292a4e7cddd10862cec3118cef157e2cbc0d889ce91db15f447649cf93ca4c940b987e3166e0c0ca4889589087210c3f489e8908737741178623036233bc4e787e50fd22cf474c860706064c94421895893c73bc499749cf8fd22d024d9c9ad10ab1fa44d9484787b60f5c423877d1bba26b48fd899e8fb71f7c80145ff84563c02297c48714361fa450e448794d217fc4e784870a5e28843f18a1c8a5f29a42ff89cf090e109442a852f204206748d4929b11f249744f18bf72a1e1f6c59249e38bf6482242ac3d914d217fc4e78487274251d458885f502cd14be0fa83d90c4a10241c884250cca00b45a3950f0a5e33bc3c080ab068a5622243c7990bf2278c24383d903ea4c7442a81ab159e33bc0558aa0890f278c00d802d0052008c2438a2311f24bbc9d390c719de02ac50049e3a042067442a87dd1439121e2fc95070c5a4e045088503090e25ba42ac5f90f320f640fa91a910aa213c94d88a3250623e41ce839f0f764c9c92e862d0e921b6c17786730a0e1efe3ae87bf0e01269ea8389a70c59273e05a899c8bff02d42ff8ddd1339269e4d385031f8e26ca49ec507289a23e49ef45ff816a29a42ff899d0bf21e6431183910cca00b42e28cef03620d1c079893d11f223ec48292ef1de24a0c45c923f0f761ee49d38755154227b41eb85f929464cbc9b3841105f605cc1c08a4f06b20974522493d8b8a188c0d880f30bf21e64212925d139e210442592ef12a648fc3dc93a70eaa2cb449e8aa0939f188c67785c5139e17e4a838623036203cc3b98425265e18b49c081730a0647741ed91a313c61d542b68ab6a3bb261c2438b0e93c706c494a87550ada07841158bb4939f17e4212801b005a00a401189ed13c6024494a8755127a273a2ffc623016a17fc5a389b519de2b1c9d3895d26662fdc8e0c5fb0bea48225fbca692a0e2c2c31685030a1e2c442438bf68bff02d44ce85c50c4606c4079877319de1094a8785ff159e2adc3cf83db293649722ffc4252a1e17fc92e88f925de4e9c3f18b409bbb06c48104b1194d2142c2818b111f8e2c2a0b3c425164a543c59e40b5816a059c5344a1387b6597493788d2905314dc7e345f388a2142c8d681d108e219bc1c394008a5f2cec59693d3159d059e0e0852f07b217ccb2b939502ce25843c18b290bff1f8c59241679bba0e0cb2b81c12426059c3c18b2c8be714bc4f485f30fd2484a2f9c7e313d514be4e585ff0a5e07c44148a1f0f3e) (ReplayFast.packedGroup 6 0x13540a98cef0bae06d42e2842508524c6c8bf81e282a70fa40a984d519de175c8028425085205cc2f284d701b241f4aed45e582e61894249850328a9135653486250926054c4e5899711f63bc44cf84d48ad320a453d44d583d629bc421899c82a715a41f48a69003600b44de84d502a617944c9899f143206540bd8a1d105214cc508850b23b51796212842919de175c26b85331439054e26a856907d229a406c89bd0c4a124c0a98993133e265c50c88fb02f653c20a9c429200a33bc9be8a110bae178c2f281530a5f142c83f44d5908e15a451183e90c4a29a421284290fb6283c11d852f19de055407b85d701561bc426a47db8ad20efc500452f8c4a124c212801b085200b4507823b0b8a401467781b51422175c055850b2a0a45fc26e88fb03c61bdc94181992b46543c51043e9908e1894534801b005a00a40118493134a14bc3ed89ed01220fa43bc89a70f2a52ac2d7898c934f18942498a41241114be4d286250926211c53489ad136614bc5638fdb134d26ce0f58acf168e287c9e983dd0fce2bf24d3c62509263a64297c1eb07d233b4a05948127a616bc47c89a7200a14ba4d6c9a503d6211c541934914b526964238569003600b401480231446431c4d28a0f0fd628724d2c77907be26948028a110b5e0ddc5108fdb143926964de8993133e068c1c194991431267e212801b005a16e4306933523fe183473348478fba29ea2b4ca690ad247d4423857d14c526364ef85b1200a2632423d2d114b610a42a690450e22211cae48a82908f10a42a6904525a21c44312849312de17fc802864307aa2a0ca638795256e16bc1c08a308ad3198432d8569108e1df4397933e92fb0e0ca4c496182f6073a423c56904621894214854d208a1fba2b4c7dd0a661094118822b0c4a124c214854d208a29a42b48afd13ba269457d8795132e23ec77892830f761bdc9e084d501b21834102817b15e915a63ee842501f208c41158625092610a42a6904514d225849e085690dee25f44cb88fb11fa3bc49419351133e568c3dd89b7108e4e424cfc9b5165216c40bd81cf07a64b9c5634997a596269a4bec625092627ac3ed89ed27be25ee3ca958292c31f741158625092610a42a69045003600b4014802301b20524962896f12c227ac04895c913d925be4da89a7133e26dc47c896da5de0c0a4b0d2cb11f63bc4102817302f6211c4b0963f1652572455b4961953e57245454847908e2a8249ec0290046214e09292c4908717ec9c1476f82e61d5410c47118cc2199432d865301fd15a621284290c1a403a0b3c60f084a006c01681670ad117d611581b126e1106e1eb944887cf520c9d6430787ae481210cc6072776212c4a9932682cf059c99a419ba3e223ea0c9c7991279059e3b7819281f314cc07b95ee816b02d453187e10bea0c1c10c80f90fce26d207cca69033608640b383e701f2143c2d8862f11f24bbc9d38ff70bea0c1c38887e7025a006c0118ac7238a0fc40de85c12c1a02b420d800d0fd61502388c7e7144117d61838a6902ce03e42878711033608641f385f928ea17d44de94ef079227da2fac0f90bf229a40cd821902ce0f9c183850f0e221e7c2fa898d03e253bc4d3853f132e23e447d899f11423bc494183f1037a082c3dd960d01b21bdc83a45f581f217e4534819b0432059c1f38711060e143c00d802d0052008c29f85f5012253bc1e48a488beb03e453481670a1e188c0de91f9139617e49e888fb1de24eec0bd8a6e860f29a40b380f90a1e02d40cd821907ce26942fa8afb0bf251d429f8307141d17d607c8219016a26942d8816714d2143c0cd83e7084a543c57a85f528f6214c47c8a0f25de4e9c183caab238a1704577830713b9106e4da8083161503e610c819b14d2059c1f38493083602d40cd821902ce1c4407c884310ab471455f40f9935a279457b812d003600b401480230b7217045918195015a2c140bd808322e20f24a4780f901ba45a2421c19b13ca08640b38711016a2bdc53483e7025a006c01483e507de0f2407c8a4b01ba10748d8441b833602d457b841b14351c4653480b5033608640b383e709262a5c287802d072219941a294750a7e2a3c50091d315150f9e4db8b3b0a1e27b40f885fb26aa23ec5508ef1108e08220b3c219033629a40b383e70e2226dc4c38b3b13da210c9aa88fb15423bc442393bb0fce2d1a423c42502e605ec8fb8b2c9087142c587882916811f6e28589df105227a2388c7e107cf059c05a8afd043202d44d2819b15ee29a44ee830715de170496588fb1de24a0c1f387d915f50f9e21293bb277e05cc0bd87550ada2bd2183c4250a160f9c9aa950f0b7223ec5478afb1de21db418341678432066c05a8a69084a15f457b89a50b62059c507871115560f944ee94c715f22bec588950f07cd1c463118af7037a47148fc85c115de142c1f389dc890f23e48cd43e795ea17d40f8817b1fc24d52183d5590ad9059e183819b14e60f9c0fa85b126ae4ebc94d88f924ba18bc588816688371faca3a8b2e860f267410cc487060e08641f7841a8433066c2498219090e29a43ed884304321f6c388819b090e124c534884712fe25b49d28986908f50ac42b895f274e56bc59d4843943625bc511850f0a7d1f6e3f083068e230f8c1f28a22860f02d4534819b0432121c4be8307141e))) (q (q (ReplayFast.packedGroup 6 0x29cc53d86610cca196c329857d1f8e299428b851112e6299c3d185f301fd15f653d86650ca6198432d857d0fc603fa2beca7b0bfa2a0c0838a730afa298c03f8427085213ec38d84fd02061e547e38a6529b223e4977943706061f444fd8a5b07aa0f6c0de8a5d25ca294a3d1c07f0852109c27e811b13f629ec2fe8a8309f61c6c081810714e61e547e38a650b5e272cae093f911f21614a69414b818a052c27994de8d4f0f843534785807a36723a6c51527e11cb62d9935c84af011412b472b8066417211cc5a904711c9e30395a28e330114a3647118b5a593a379c6752be9144e17785128ddb0c1438c40e18dc6038235cc14b29c91a5e2d6957a8cdf19e434b465f8bf63e6232bd00100fd18a6396807e81ab035437946278c1a2a422fec72700fd17ce7e5807e8bcb4c2432b87fa8b9b1fac4ab45cb8e521caa2e0d0d52925025e2a680968b331eb49e6458da73a111a2c5c5fd11ad15ce1f08f168ad3145468e44e583d654f2271c1f50bf2559a26ac1b129fe027225cc04728ad125e639817b1a19124e3d78784890f071c04644558d72115212bc67d298a095a203c3ff07de101a219c2f905f646aa153c60d29d90a8e15182a724ee0adc15a918c854f0a8c8c492410572491a151c2a3054e0a7c150919c854f0a8c8c882a7249d0a8e14e82a50546465a158c2b1086648ec14e82a524690ac6243865f05520ac49214487a452489c15b922a88670a5414d87a28863188c2f88597044510be15b86b6883f17ec2cc43e981462e621b5c0f70e1a14cc07c87472a120572085c0b902164aa21a0c59f24890b8e2e2822d285d08e60bd88e48463183c8ef4213acb2532a100c3f70f5a0ccc330802905c5048e0f5821680ff01fc083c7e914f501fe03f8a72816b16f4100407f80fe02d41f491f5150502d61f48107016a01fc5338a6902461de410985070bee185c11c85b1034618a4a5588f90b9a23a42288230847308e42d785070bee18a447c81d32056040cb18899c8473267453d86ed14c9048e0918a5a8427048c1ea823914b60f7c10942398a0e17dca658643133a040c2d8862911f2074c81582318ad22992109c23114c5048e9738a5280ff01fc53d4109814a4a3a03fc9fb14d2041c05a88291602084c3f587dd00fe2a0c08380b510522c040848aff155e17dcad5410990522c04a8288f92816296a03fc7dd1052107c11c85b1033e298c084829315061c7c38e83e10b1618bcacc959711f223ec47e895d286e4d3446a88cb2276042c27284e30b9607cc3ba8a6512ca299c2f9812300fe11bc217958e8213067c0848b1b161e29142fb8087070e189a084c19f0b62107c38f871d07c2162c31795992b2e23e447d88fd12ba50dc9a688d5119644ec085810909ca138c2e581f30eea0d045198a3112c6048c2f9807f27ae10bc2374341870e07440438a648473298c4ce8cef0156294a109c213285a299a109c82914c9069e2d7944503a6121a05aca6912e602d453d81a7035b1f7454141a78a1e27ec2b983e102a71fac53140b594f61f8c08380b50e21048ea00866f0cd612e2079c66f280102d653d87eb14c61ed453480b512e6048c2fc850f0fba18b447c893d11fa4d449778425084e069c079896f0b62054c56781a307060d042c681d1148a2c3c03a86cd0b82122a0a9c50f0bf218b447c92ef0606296a079c7dd03f6188c2e281b101e61dcc0a941a796360c0c5594153836200a4011812504520f549f68a82824717e456b84d511f63bc446a928313b2109406f8509212e08142e981730f721d542ad91a115b5041e0a989730426054c0838625034e15f411e410794d2069c083802302a600a4091865b202e33bc14891c913f6296c28791cf06c615ca083c10713f5069e1f4815314d200a401181b1034e049482041a7885215348228a7f1bba2a0c6ee87b70a1e1894249862d11f64a0c47c92ef0c4617140d880f30ee6471425484250f2a1f3c1ea96590bca040c3ed81a7035a4b6c57a860d2c424cd20d6c425003600b4014802301222adc30696032669069e3ca850f0c4a124c31688f925de1f3438f871d11f64a0c20f801b005a00a401181a70122259c55595a3121e050c33987010eae4b5a0d3c5a90a8e1e5431284930c5a23e497787cd0e3e1c743e781d311fa171430b841f25b625a457784512a2623a424b836b034e06b411c906d07820e160b9950c847310c4219880127ae23c43a64213933a08e40a9802307d2084c014885314d2267c0a9801b005a065401180ad0c4a00a41c28e99155e024455b808302f645c43f5823e870b16c42878625092618a447e935111f2185c00d802d0052008c0d1838513a6277c4f4854708a21f74474877913d90e160d185b1070a05ec5818b250b1a0e0c3f58af4870b068c46381cf160e1fac5774239842616c4534850f0c4a109421385c10fb64714249899f0c5223f49a889e91d3208e40d18385039a504c51e45e59d322d0496d8af884731f6c0bd8b248427054c3128a690926267c11c87db143a16c42878625092618a447c929b033e084c0f589e8847316c4287862911f24a6c00d802d032a189411c8023015a17940cf8213128e07ac4ef45e5942226f450c80830bc913562878425270213523edc52b1f8d17960bd917089ab51ec574950f15b5054e0a983e9816a29720a9c9cb07d2) (ReplayFast.packedGroup 6 0xb3409c8a430112023c189800708c211ac07390df095252ea022d0e321a600c42ca8589008a3f3c0e3904901830d543c8404583823fec00090b9049617ac2f3854d0a96154403580450182437c026802f01ae0534a0a8bb508fa04ec87040c18ce23fec01e82a905ee094c43188f310c2134c00090b90a961c643fb846521ca43840ab8bb50262407c9a080f0808b148482481c10ce200f415482f704a6218c4798861103a00c400090b902f6097c80f814d008a013486f855b21d20d3406080f1a542439a060c5950b2e083c1bc821d2249011601e82a905ee094c430881d04be407c00090b900d6092c2a68551005e505405b846101ca03a47fa813b21ce438423e934121be12dc8724031800242e42ca8589008a41240608fcf0502434c15482990f2201148248041050241ac86982a904a2000485c80c11f9e0a6487195e310c2134c42c8671035a0704035824b0482179c2a6854b0aa200c487282f90306011c2f98151005e450c80f826f016e1184078810524f210dc86f410582f605dc6858b69280a342408289cd0fe1060e018831303050a662a582c11bf605ec66a428181823f3c02290490082000485c854b21a60aa41409509220a437c1ad867d04b2217c44f838c8503011486982a92092010412885950b12438caf1885f113e06b43c887c32b9a19341c6835b227d07962f385930c6614ec9e38542835b0114824804121a60aa487195e310b2000485c80c11f9e01ac12582510482179c2a6854b0aa228ac6fd81c30062439417c8ddb1bfe0c4c07680470be62e2c01780af203e335405b940502f237e408287f08183011482480012172092c2a7854d0a96165c2c48075055e071c0f18c2d18d606b487495e50ab6218486f881303861aa434190d300a6199c0608ffb02720bdc0478c4508c21c1422340c1a1a6094487282f906263112029c54b00a657dc06084610393438409e808e838716542c48790835b1624022859700ea078c82481c7055e30b402080012172094401890e52ae221842698813035a3fec0e1901f00be022409990d28387439403a824b0bd2179c2a6855100de0314017805321be1bcc870814b0dea153c2a6959a835b00c406c81c30d1a1f0cae640458a961544022819900ae06b40e1d0df1ff609442f385d921ca137417e84b70626396a0d6c54b032e07042cb85890aa2066402481e51f9e0abc02b90df0cfa01147fd803d04b210744308813103a1bc4395901f0a960ba486981390112023c003846701ce4384216857c830700c48728ffb0bce17643e195cd0d1a437c26e84b71cb50116027950280631f1c0d64001852e152c01888611026000433e86770cf619c486f90e521d2438c08095091ff63f3c01e8061090e022c0448461038e0e6c8244001800201141af90d70a9e0d6c2a88181874a0d1a022c0451ff600c442c883f26020a5c0c08fcf00c209ea0c0c27d04f619040048065065e407c86b824f0be5011601883af21be0114430885f1066216441f930100020a5c120829920d601d421084d31f72153c2a28551082e1484824862f074a17f41a390e906b64b1c2ad85f701be12cc0c1818103860724004828127aa1a8434f8587119a11d4337462f84ee16542cb837b21ae0d7cb0e8169065620041c8806507fa407a2fec54f0aa20e941a683448bef152c963855b09662ed40ab90e08a43152c2a880490a410a6601883af21be0114430881310b220fc9808001052e09dc2a585950b2e3f3c03084870532022482481c120d6105c0cb8355069643a41bd90d706be4a8c14083910d3a0ffc3ea90e68b1743842a580e501d602e405f84b70b16407c2bec14f17690ebe4308813075e3fec2be886311e60a5c2a585f71f9e542407090e28bef00f414b854b0aa201842438299011241240e081948afb013402b8fcf2092018414c84878272434a1d7c86311e6218440982970a96014c07090e32a1257dc7e78461006e01840468487038213d482440e18d321ada018c0e10061000600080e18cf619c4874878f21c50006000886710b600c6af08031006e01047e790490afa41aa000d0db06c60a5c2a580e1107e216400093d50502438c31b95e1008a00dc86f95091f9d000614b854b00020184af095e31f9e19f4871950921bd038686d8363052e09f486d8363052e190407090d7065e002413d40e18d32438c86d83af21ce0d8c2ca859704ee0df414b854f0aa2093c1a3834306960d341e283c3209243a407095e521ca2184269827b0a960194030901f1f9e54242f990df1ff612dc96345f3808e15342a880c52aa515f62a585510a43075c0ca44f58a9615449f944ef9f9a071c82343bba096071c7e84299853200dc0e390852bc10bae17582f705f60bb491842eb877646f417591c287770bbc17c91b687730bdc17d90ae835b1a1cae64153896a4512090c61f0b2613d42f841198dae428a083c6df1fd64b8416a40ff87760ee2056d2f50c5d00a68d2802924660bb4917402985ee0bc49244023823213ba00dca7b0fc629ec0d68a7f14f6054c0838a7314f601fc07f852114ca16bc281851d14ce53ac47e88cb11f24bbc3ca85f70a4e25cc30f84250036008c1818a5b19de26740568083005227ec0de91f914de10b423885830b0252bca55840b232500a603f8429084e00a401182110fa60484a8540ff820e)) (q (ReplayFast.packedGroup 6 0x2260008685057e09740628293007e09242a7854d01e21a8c33386d50112221c823408982720bb405e8061212a52944398869102209ec1c18088818b03642ec842b0bce1374176854b1fd212dc735855b110e3f0a057c00105da00d405e82490a96165c2c48007015e0a4c15f825d018a03c40b9855b03c6312c0e384ef1fda3f1434e8f85291e21cc1c1886904f903c615f829300020bb405e835120be3f0c0839046818b3f5c8938107218102be124800700020bb401a80af01770d4418690511f860ad46ed40af85da00fc21080bd0a96165c2c481730ab6078c1a4830d1896376c05782b5070e523c7e240af848a3f5c883912700f605a4afd8f84811704c480a40358586451c21580d90bce152c2ec835106920c3426e80350116441c888904f217e43ac25b855b053a38aa045c5950b2e00d41bd80d90bb210ac2f384dd0586022c2ad90512096416c25b9047053a0d7c703408b8002022c018892120b5022e161854b0b2a165c25b90ff224600d41bd90cd053a0d7c70440358586426a018c67926224b1a000c54b0002424c0188035228e472ca84830b061a0d4c1a8834921be3fec87290e92092435c022c6790add00d600090930386153c2a5868f06a61f0c3b84031a1b23f3c00090930b2e1624045904903c6071c01a90e3015e02ec7fd8045006231a205dc0351f9e0004849808b2092071c2c4859703c6434c2a58593027202ec9bf92c9091a14ac2968b5c81773f3c057803521c60004849808b2092071c2c4859703c6164c86f848b08d631a2057c0350002424c028c5890b2a27ca01acfcf0002424c0459049038e16242cb81e321a60ad412485e70a9e15342a585d90d0a00d47fd8051057e1aa461c8667015e0d4c874855b21be4dfc96492b108f61c1426d40af9ff6000484985e70bb2466497e830d21be137487284b71869022e2a5855100aa0d440cc4051a172018401990d302720ad40e38089101a022c028854f0aa216542cb83452b520d0a045d0d3056a0004849834900a3328486b40358002424c3428fcf21a60ad42ca85970b120144185880304ea221c15f83492092078c85c837b21ae00d40e38ca100c20d7c4068899188e022418c838880a712a49bf40458a96164c2c4848b091a131c9bf40378c665302003c6a3000d000600090d88063152c01b400b8ab612dc73540078a9e153433f946e800341ac86982a9000242e42a58007001601ac290804702a24124020803105d20be407e90e50952132c08090e121be19f412c886109a610d42308465015e0b0487140318a4241240208151000242e4023806b0552152c129886311e600c402290e3058254246ed80af21be0c44241825721ca12c4870404585521af2018c52120920104154825310c623cc49380012172092c035804702a217cc23080af0582438c338817721be1194870804503ca439425481048017001c86982a904a2152c7e780530016438c1668031006f1184235846d21be512c8704031806e0aa412988611026000485c8ff50062439ca94901e80a700dc2a582e905f24394080804521be438433e846704b221842698813086a00c4254901f029203f2005cfcf006e0aa400090b9049615342a8825310c2134c409800b0062407c03780c5005e013c8248053038e0722029c54d0aa2092c03780c5005e013c82486a9008a439433b86b90296437c32884370d02156c874403180be04cc045400b9f9e00dc154825310c6249c43088130062000485c854b08c2002c824835509ea013c87481c12bee437c23390e1008a439402990e70296101480f405382aa19ec36b8701095203ec06281e480173f3c01b82a904a6218c49388611026000485c80310a96165c2c48173038e078c02990df0cfa119c870800b0266407c0a590e7008a439436b8701085a1d1465640458622132c8a5400b88ce43840aa8b4d0792507a003d0d3055200c400090b90a963fec01e82f704a62164430883f103a204c02280f11f9e04e409784610016437c34195f7088a015c254904901ce071c0038088801700f412988611026207442f893b1066216441f80310cfa002c0e38089000e0024073842d02fd002e2338fb90a8a41242c58355069643a486b87490eba118c2348557085a039c003800b01760224af38209038a0d84467412f827204bc047808b203e071c004904906aa0d2c87490d72bce0d6c13c40f18d52434c7fd82f7049609442a7854d0a960b04a848ddb21be0c4c33f87090da61184241825709664382022cffb007a434c15482f704a6218440984d3103a00c400090b9049609442f585e90bce17648718045083a03c429090490306437c0d6826f258e095c8748465069a1f0c87081570c6608f4140831309ba0f440f2821d07790a0631985e90bce153c2a685930b2a1d0c34385410fde51ac280821d0fad09be25484b3096e438487281570c661d0c2a141ada1be438c01e82f704a6218426985930b1211842428ff504ae19bc87384a9096e43a439e90e50f8e1a1ca884183800242e403586711ff600f415482f704a6218c479892710c2207412585eb0bce153c2a68551009a00bc05b80d7029a05dc230847d1fea4384873813b0d5a54a407380a918c212d45a6870921c905de026854b27fe112c254868921ca0416a8c86b681e3438c8698ffb05ee00f4128854b1f9e) (q (ReplayFast.packedGroup 6 0x4ce098839307220bb405e854b20be44e48b3803b0e9204cc16a887310ee24e440e80e709524dfc960914882671b6c8af830d083224aa057c353001e0314029800507260e541cb839105da02f42a2854b026602bc7dd905f2272459c0b4815506b6579c44688751fce0b54845915f0dc2105c10e830d1c96354c727957f0ab2511a057c3530b2a1624057952882670d4c1c98391064e0bb405e8245202640ec814903d007605a4356813306b6579c446887503063f9c16a82830daa03ea0c1d0130b2e162414690a900ba078c7df87fd056a071c4ca4177843a100a0aac1332052083c89c41338266083c097908a826740ec80a8417262504be20b83fc80a7003c19385950b2e0dec0628053053a0d7c097813302a22234af3800902d209ec82d886725be0fca0a8c86b10ea052e082863f212904ce097835306be41848b1816907e621cc4458869065e1904082412f86be0924176854f0a9a1a2c09781330dc6199c349810510ce4af496f90950c8a0cbc0b4835320c104ce1a99166825f0924186812f000e451c82f94231fda071c623412f8eaa070a029c2490b2a1624867807d0eaa014c02a90cc80a70bb433980bd1fce21e449386db0a96014a062c00f000a0e4c17680bd0a961b7c7c2887310f221d444588691062249c062812f208e01f4862803b02d2579c833841702664334339805392421c0402990c882670c3472583830f8a1d6caf487591ca904be14e835f0d3a09f2082c29d08710406134871b04920b3c2c985950d620402062c71b018a09a408286a900a1041612482cf02030c3432840c5818a02f41768f8510ee21cc36f82cf1bb64ac415b82b50202451c7ee8353006a3fba080c0bd048a41648a0803b02d20d4c082915c801f00141c9839705da02f4122800f213a040436f8f8510e621dc43c888b124e414488b803b02d20d4c8399129082e579c09782bf04ba447c72592b7011904be2a5810522364dfc95884a9061a448c3398700820b1d2444584210cf2200448586931261040617680bd048a4144893803b02d20d4c3569129018a0a34145805d06b6579c447888d100221d432382d4818b0d4c2ca8589015d023636f8f850d2a21e447a8720801f4274002839307220c9c12482ed017a16542cb858906f6430488b8353001e3f9c7c29123224e01560038790801f02f443b8879104e23d48398417001e10043e587d5224e1b7c34e8720801f084410e902502620194086400585da02f4002800f213a41441a980552251003e00282ed017a00f4007816920a1003e169954305ad001617680bd048a001404688590112031401d8169001e1c54198832b0c9219141ad835f05ae21cc3fc805d27b601f207dc54f0a9a092c356828d0cce09941ac8687215d031617680bd000a023442c808920860d4c00790610e920bb405e808d10b2022482185950b124a8c196904706b602ee88180af857e1e42046d2c305a1001600282ed017a417c0b4808d2166022442c92c3107e0b5c3228330811b0bb405e835322ce015638a800f911a21d4168400585da02f416780d90bce152c2ec8f8510e64b0c955888b10fa001400780550112410c1a9906100624a8c82a904726fe4b24a84847b057e02ec26d4089807a0aa4129405591164aac17680bd048a00ec0b4871506560cc41ad835f0c76192412d87f900ba0154149828f00fb43441a9908e80ab4c5c02a901904f2423a007c2ed017a3e14961887d000a01f4439888b25561b7c122800f20b2457401d816906a60cc4855863b0552495a03ec2b7063d003e3a487150662416400782b70d2a19b4a004005817a0bb47c2887311164aac43c86df059e01f40029059056e1a54a93904306a64184336874912210016408888b064e152c3c7906106b200c43a49055065a0cc4964950907020e0c002800908c202347e1407d817a0bb47c2887309a2222c9558327048a00ec0b4871506560cc41ad835f070218ec324864104b21fe402e86b700fa455c855407d80aa0d4c8ae405580aa0afc12e82632966434202acddb051e099c8b290d0806b1a1401a803100aa0afc12e888721de152c2ca85970b12078c82583bb0692156cb28837b18f101560188035000202f4342824501120ba413880550b12165c0f18679007e10842a58fd121de412c0e383490ab630e48758169262257a4337882f00fa1fc2044c031006a1a14044830d04e201542c4859703c6152c877904b07764aba044c035006203642ec842b0bce13742a585970b1202240f1904b21de43fc1dd8336811300d4018808901b216fa044c6850b2e1624138805503c6002c825804581b2176421585e709ba152c2ad8c4b1cd6071c25b9122801703642ec842b0bce13742a58fe900163f0a018c0350856036434280010bce152c2ec82ed015e137404480451fd212dc01882711cd601542ad8fc280633fa425b80d90b7e0d247e180311fa9011606c800105da152c2cb8589027203142df834903c6011415a80fb20b6156c0e38c3881f70bb401f80bd096e180a078d2c31fcd01168919051008a441a018c55b0061031606c85d90856179c26e854b04e2376c02a82b520a2002c8914089815e00041768035007e02f4342825d018a04e40449123096e0fcc96780e6811300043428035015e097406282ed0a96165c2c4808902e6156c0e381e31895) (ReplayFast.packedGroup 6 0x2417680d90692001c01c80550e76394a02ac2c70562376a01cc34d0692093c16785950b1201541894007849e0bb416780d900ba102c00381310072022415484cc8073406483193410626523a003c40b05da02f4191888110fa4aac96180891fce42bc00390ab056e00e202ec06b05da017485080af01120aa40989546815f4d04035902880bb0bb405e90a1226a0174044403d800a00f41a4909c807b001412780090b2a162401e834d00aa448a01ec03d05da02f433b805d04b50236002800905da0b3c06c85e70bb20d241a6808d09b60c4c04781c301ca02bc00780c481cb176406c85e709b642bc85384b5018b1ce473640af85da0224154885910c24b0c40e82ed1bb6176406c85e709b602f42a5859707e6416c8a8813b0e72039c0728013275654249478446811f00f401d9042811b00141a6824f001216542c48054806f152c2c98589006d00e620594a50c7e18e4192888109a21ada01bd5732976013424640138966054a007d123096a4472002c009000a413c01d82ed017a0b3c0079099011a218440e801304be03a40729071204612a4096813b221a1cf401b401385da00ec16780bd001e42640468861103a152c2c98589002600e4886813b01ce12a425a91112ae652ec00c804d000e1232046c089220d00e600982cf017a0bb4007873d0072023437186892a220f34389408da1324444af5805d81e2216201cd09905da12a426291110cee1b6c95695ea802741c416780bd05da003c84c803b221619f412d885910c2207426988130026445488382a9006a095c0738461025a04ec098910d204613cc39e86330a8100d625484b3096e444488686870f8e1cdca884013884241c401d854b0ab64b1c06f84b3176a44340ab814f1faa408c155803902ea1caa007c5950b120d4c8839115001e442c01a8790801f00ec2a5937f259212a4230800f01ce206c268881100263f5415a81c7011d004e230854b2a12443c15b86bc801f04ec09c910d08fa3f52004c00505da02f42a58597001e004c1a483532226413c85f9107222a1b7c7c2803b0d3a0a744398107048621a44188fd52046402c8569109001241c420b814d043a08dc0e0817f0ab6442c9649509294e04046ed4053a252156c88d4013801e001400982ed017a444c85f90991f0a0a545d2401385da02f42a78551002642cc84e908f1f0a0a7434e887310d2402c13e90a106b60602009c2ed007a004c42c8089015e094a009c2ed017a153c2a8930125863e1489390cf05524254168863f07221f2413e400f800a0bb405e800f209e417c82883491f0a014c821400f800a004c17680bd001e0d241a69167225242d47c280538dfe0222007c00500260d2400280530076004c17680bd00ba3e1443992ab113a2304046800f21390236035824b05da0b3c06c854f0aa2022483190ab0d524284205948f06260f0c3e4867f0a9e15342a5838b05260ad47e4948f2a121c2485286d308c219ba035c54f0aa20e94976405d84960bb405e854f0a9a449c859915b01121aa442c92c305aa1b5436d86670cfe457a029c7550b2a16249f2401385da02f416791131f0a21cc95584d1220e022484c8353222a004c88780318d2a19b4217401386a6445412586a9057e1a14018865122160c34958400f8cf6096a002c0050726004c829800f04a20e4419382ed017a0b3c06c905106b2022442c930125863e1482f814b208e092c35680530189004e007803d05da02f41228169002601ac7c2887310ee4aac445825304b60a4c15682950c7618f4197880106b60174860828f223d01ae009800f000a01ac1c98391064e16542cb808d222e41cc812837b025d023604680af852a4302046c2ed10e24302035c013000a0e4c88b8013001e00141c89127011a01ac8399025082e0fb2046c6ad05260aac8548fd680d704c417695472a4d004e0b4800f007a0944002839307220c9c17680bd048a153c2a682a901120d6442c886310b64c04961883f11e621fc7c2801304963f9c16a86d50c72191c31f86450fe20cbc02e835b27b6457c34386670d521adc8ad40538a9e1534a384013864e16542cb837b017a0bb416a863f020a43148338013026204bc80e401385da0c82007c00f0026410c0b48053211e0d7c0a8888d065e1914320909525c20412029c013208600ec007832706b200141c990a107220bb405e854b00a642cc7c2887310ee2044418881d00d63f2409c82b5038e023c07395e908c212a4216945f214901ae17680bd02d20e4c850839100d61b3c855406b9f0a21cc268888b056e023434a86b70f9618ec203835b065d014e1ac82cf01b21e3c029806b015e031618984190f860f42057c6f70dc603ea029d0ab056e410c2cb85891f92078c16681c71855004e00780c500a600142cb858906a602bc09986ad0176078c00940bb857a42a2009c00506a604cc19385950b2e0e4c05d837906b61ab40988103072a0e5c1c880d902aa004c0c18033038e017c81f841702620bb405e87d528fa100c3e8821112b204347788823067e097caa780e683070bb405e8fef1f861d2401d8169065e223c448888d103a169c43a825f05aa05ec31c875c80270d4c05e824505260adc15a8387051a3fbc7e18fe5002601743a4803b02d21a14138832f0792223c530880082ab2d3c0ae873d18c102ee2ca85890175)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2433f86e90612012c6ed4039802e001400082e90772011401c404b8d8657c2022c67f0dd21cfcaf84039800a000400b83b90dd2001c17b82e90016093406c85e70a9e15342c985950bb200e402280510cce012c35884d70bca40640988df10a662e22028c2f7002e0014000800700160ba41dc8039008a4294821854b0d0e42d42ad8e350e0e38ac0718cde80971ba497440458dd242cc12685e70a9e15342c985950d12199c35885e50a02179480c854b120e37acab984e1098a429a01cc2f7002e001400083b905d2001c01ac0390dd209342a7854d006a23441ac40398756222201ad09d0b261e2c44483bf074e0eac850909908160d74746401780a2002c0038005000203642f3854f0b2e17642c4803500961374180801706a6451c0f1805d05f6376c15f804520be3f0c82a80670dae00e402f40458b2a165c1bd80531fba442c88d80452191014e2a584b71cd631242ad8053038e3fba02ec5890b2e078c06c804b0a96416c7f491452222458c891803b0ab6071caf48c39105e0afc65090cc807300cc09c891f124a4c0440e955b01ce411c05c82bf0d524c2480940358d0a001400080d90bce17643748039060a00d43618741256209c426b80150e2e0f149b94045838e0d7c6234035800a00043e286ec8017002c14a829d213a002c150829f053a00140008fd70602451c88f400b80160a4c00280010a9e411c01a8251008a0ba417d92b100fa433486480170dd21a2c45e90be808b00d400580d90bce152c2ec804500ba4dfc964804b09b6432c23e82b91f9901760058045219a00d41289047000e433c8648675096e007449188c1258e01f2022c03500160a4c00380050002164c2ca86e9060a1a2c01c82710d62005439f82e5078a1bb201ac00b211e0aa4860401d8dae12dc380400b8526001c00280010a96007401d800b006a57e435480090772011415482ab1fae5424891890300ba218481d9149103a02e409884b701cd01762a595090cee240c36b8863124e1c0425b911a808b1aa400483b9052657e42a590b32032011449290af0dae017485295091f920ad484e405d80ba017e33a8700801309342a7854d0011011609880b9007609342a7854d103a134c02290a500ba4b1c07390b507721a1c374866680bb12a425984b7214e42bc3a086e90612079a022c827103a04c405c824d0a9e15342a595090d063f24333805f0dd2043c1dc84e101ce429c25495f2806b002c01a82a9055a447a01ad0ab056e4272005c03501760014000803500720a4c1a980451fd23fbc18082fb2562002c7ee404586a6001400080350072007414985970b120ad418092b12252078c891911b05f60112025c5e70a9617649bf92c908f6136a01cc24d0a9e1534374868b0ccd00d63548035056a0ae488f40358d5200d47f282b71fad00d6149800500021934025830104e1007600e86a920b20adc828401d800a000400e80bb1f860ad4828401d852609342a7854d0a96023c82182f7055a0aac82c8fc32bf21aa4a84901320aa02e4098867d04b6218440e80e700ce00263749392800f00240039050801300140008009254e0f0ca9d4009806a023c00380050002002400e82e9213a409414a80b90262019418482532246216442d87852602208443f827b021a396498b401d80120ba401a808f000e0014000854b06120f0c84e90252182448c05c81310d5a240c93a8861003a207414680e70952003c25b858d2235002600380050002017486080390011017601a8007000a000413b909d05ee00e401ed15700a900d60028001049a1bbc01a80070a9e414488f803d222e0c0400b8353254e00248839129204a43040b483690542550495f95e6807b001400083010079001e0038353000a000412686ef000e070c01ac54f0a9a1a8c3428666801316542cb805c800f001400080090786001c1ac80350a9e15441a386ef0b2a165c04482c70dce0df2044c00907860014000800706b200d4377824d0a9e15342ca85890d5a018ea7c8666806b00d4356828d003a49d201ac54f0aa20d1c37785950b2e0df437381c2800f00140008009078654ec1e483cd06120ba404786ef049a0d340038035058e0ac40319019211e42ac098909e80c716542cb837b0002093437780070eaa54ec044885910c2218c980881d11e6018c05c813104be039c302808d015e42fcaa0910e811b380c0f8808c815f12a42a5835f219a12dc86492750d1a0054959408d9c063814706840b0f3222ac9934063a03a40dc819867701c100d60028001049a1bbc1a68009078654ec18482e9011e153c2a686ad0cce49d4334868d003a02dc146829105260d6c046808910b220fc01a9023202640dc8168169096e0cbc32290a2806b0224430881d0b2a165c1bc80010dde09342a6854f0cce1a3409880e70026019c03180352215019e82d84b720a9018e0448861103a097c09880e710b220fc410824107aa0d6c38d820302d20cac19786490e9620041cf806700c6229c45488dd1fc64d6c10a8110811b023c8219019215e4264852813102d212dc073881b103e222c493832f0c8a1c02004c00500021bbc12685950b2e00e41ac800900bb137c1bc803d874e5102004c00700aa0b1c15882f7001100e61d594408013423c2ca8597069a42641bd835f1bc1001e2a7854d26dd001601e808d000a) (ReplayFast.packedGroup 6 0x7bc0f6808100f64aa2080c411116222dc07dd2ef266645ba078c86506f503ae90b922506d247ca074c60727d1039611789c481c3038409b813d22d903868bb81352399033e905917b027246ca062cec707c235a205ed05b096a415a05dcf8b085a3e9205bc025236a480417891e880ab0c4c02a40af83e2181ca8f93be812f540455d408f8fc21e843d683ce811b212484b408b802e530a044c1f52aad01f63418681266901aea808ac280cf17ec48e40658b620e0c1eb94fc80bf07c42fc86151de2228c94188d32a7a425c1cf87b90f761b7406182d50ce64a9202ec3832605014e0b4803b106a579a025c3871bbd011620483ce807b4eec8d3926a80734cdc0ef40358fba3a6200bc6070f261774778928304124a1c3dc401587b20f747904013914222c2007c86506f9002e1f080099fe24fb2003c79f07b6001620792b928b222da000c0050002001c0058017011e00e4004825310b621fc025800f074e004c8448015064204c481b81192075005601c80050002003c1d38013006a00f4025804502ae508c254854b05be0b847278ce918860054327817b2566019a022c0050002003c1d380132112014a01ec01300724d9401a84a9000a000400783a70026422400580391bb610642cb823f294e079402940358952164c2f38007000a000400783a70026422428084190072392c0058ddb07aa012c00b808f0012094c43189270bd6152c2cb805f26ca088401a8b77176a2e845b68b65173e09fc183806b169a2e6ca4f853a806b0014000800f074e004c844803901b2002c6ed804b002e023c004825310c6249c003854b02b2029c843908b27fe19dc00e907a80270014000800f074e012c0058017011e00e4004825310c6249c430881d000e093406c854d0aa20f3401a8045007a017c032815f02c6033c034802f009a0174009915122aa44f491e801c80bb017484340658bb2162431a80d90bce136c2c984fb0a8a1f74032406b8bd617a42f385d90a0e41fa032cb731dc63ba45ec8bef17d207c40c9403d800e002c00b808f00720024129885b10fe003c02285e70b2613ec190812d024e00f2022c00f0832012c0058017011e00e4004825310b621fc4318927000e152c032863300d60c8409c81311f7e40dc81d86770dae0074851902d09520112035c21d029e08f2032c0070072002c00b808f0012094c42d887f000a000443189270096017c190405da146039c36a80b705cd00d60078419000a00041d3804b0016005c04780390012094c43188f30bd617a42f3854b0b2e176402e84030442033c173864f0daa421c851952d095212d483d844508c21af483f80352105017e126854d0aa204e40458fc5210e422c06780690cee00bc00e804d20f501760078419000a00041d3800b002e023c01c800904a6216c43f885f113e05dc02e863307fe164c2ca85970b120d6c190812d026208fc81381c1071901760028001001e0e9c20c817700a7002c00b808f00720024129885b10fe0c8401ec13b026240ba007c04b0016005c04780390012094c43188f3124e001c2a5800f226a44e402e86770dae428c25484b5225a00d49509130801f014c01e80070096002c00b808f00720024129885b10fe218c49392e30792017c2ca85e90fae003c89191270dae428c19080df19b20f6c673405f801e3792029c03d000e012c0058017011e00e4004825310b621fc4318927000a00046ed805f001e102c725841d2112014a007c54b2246449c33b86d7003a428c88d84a90b1a003a02fc00b0072376c003804b002e023c004825310c6249c2a591352272017436b90a3095212d42c6912c807b001c025800b002e023c01c800904a6218c479800500020eac1e1805f077e392c2ca85e90fae17ac2cb8359007a1e3c484822900ca39346aa83df1abd019689a9139226219dc950405f8b2a165c1bc405da26a44e489586770039012e00280010dd20c243fd800500020c2401c805f077e392c1d58017011e002c004825300ba216c43f8859107e0e44674804b0b2e17ac11490132052408c205832b1cb2354a02fc00500020c24444405d86122e72029c08b063901461ef8eea806b1a0caf94009802e001c00490ab0072002c0028001006a42cc34a854b061242bc33586d70d6e245447988eb110a00743808321214a12a425a8139214e3f24022c47d27fd00d600580391bb6005c0038009000a000401a9063083a42cc85590af008a0f443da8261124e42244429019009704c41904045a91e0e9c850840b2139002600b80390012001c85990af001601143c78745216a429c339813b096a43d4493958c808b005c82180450072152c3c790b500960f3473893ab0ab6508ca8490a48097005c01c878f216a410c0229063083a002c0028001049a153c2a6854b0aa21624028804b06b21b147258f7907560d1c16e817b192a4ed404f80968097005c3c790b5008a418c20e800b000a00041ac80510756012c1e84051a086152c2cb8e3502f6156c61e90a52a122e62025c01700120014000824d01b2179c2a7854d0a9615442ec86c5213a0d6416e840b214201ac1629509012a1374a7b4045802e00e40048007215e410c047854b008a34d43c790b50ab64294a84909d1f92508c0e38c0c808b42cc36b878f0e8a42d48538673027612d495a80ea801300e400580050002)) (q (ReplayFast.packedGroup 6 0xb5c7658391054201a40a88bb505aa0d6c0e087e3054a07c42fd8ee107b658d41058edf05560404172c13b0c590b5616a8edc85c30b0c0c942df8f3e099216ac0f500920e443f182d507a10b7606e831928910b563ee82d4826f19cc09b42d780923ad209bc39f073a1b6c09b95e885ab3b2c07a82a1009201a43f18e9505aa1f8c1528e9505be0e440a88bb51dc209960f885fb25b614fcb1a895f041622e413241518e1a06c429980f901ee08ac0a842d5854a0b7c17481f10bf63dec7be93a712b2228c941926b073e24a43dd83290db619cc3df429181520442034c049054203d476580691db9090e0f885fb07b221342088177041604ec098841e82ef2104778929b11f6244a0a8d37104860542034c7dd05ae01a409ec7e307220f42034c2d7027a05dc312823d176a07c42fd85c50f024df498d81730fc60b541048ef1109623ec4a9862b0c5a4efc28787550f221b343658739217a3e0c034845c82ef0e440bb424382c6057ca84829082ef03dc29981b50e1a090c0bb80a502121b2c0ae85bf052354ec3a341778f02171407c80f70a6606d4adb937d173205741a5817706f104f617481f10bf6189474a82dd176a08f42e287e305aa0a4442088f91292082403393bf02e604f43aa910127910b7e1f283d71ef90b7674a82e903e217ec2e287e305aa0a4442088f91292082431593bf02e616bc3aa813d02121b2c80d413d9eea04f46dc42919d2a4a6c977942b274e0a446db42d59f5e4e946e640498fc203d402482a085a3198c0174151a5920c4a024c5c50fd61f9c0a8950105a208b48c582e3238a01244a142d185a235ba0a8c2a505aa372c7d6918b02e617ec16e8ab5156e054479f42dd8bf60f94b1a93bb1f550b5e6b782d5a74a3eb2169cb27165258ba168d3a51dc10b0e0529010857b41d41ac42b981060f02158c8f925de1e7c1ed87cf0ee62402157c4a1111d0ab60f8953c85430a8476e42ab91f223ec4508ef105534a0c02942a58f3e1e647d742a181ea1fac3ee8c5d0fc63ad45358a6d1dc23b7c14ec3db04b10a6e2ce8ee081eb03d467f429984564b4214bc34f0f210a36312821128a208f48dd427d8e3e054a07acea501ea3b2c138827d05190a462fd86251b2a37346e7830307be1e5495b895912ba531c1c09283266616bc6a4862d1b721b3428185cd01520d02146c2911dba1f8c14692e71add0a363ee87810b8a06d42fd8d6f1dc23b7c96892c507ea4ef4115837d067a2ed40379607051a1b343c88755291a1a344948951266656c49c08ec10f7a3b52148cedd0fba1f8c75a85c50bf60a5c3668e951dc23b7c1488779252a0ddc3aa85af0f223b042cf852b015258f214bce951dc237b41488381081e22c445b92ef266645bc76f42958e1a03e407b83a72a550a461ef8e9484fb09c413e428f9e8258dc79f427d9dba1f743f18eb504f73b84b1b8ede81eb33fc75280f504f64b9c740427b98ba09c413d827c85171f74770427b9d6a59346b7426f91f6570207ac26f18ba09c474a827b19fd03be07780f48503168c2c886cd0f2109ee76f92cb11f24bbc13d827d9dc21f7476e427b86063ad213bc5a1280d09c63f58edc84af0f7c1c185b104ad09be3f18edc84d31e6c14f94291fd5099e1ef85b1081e099cafe425784ae104c133c5c928d1099609d841084c31b4412e80a90599097e936800a80a749ac9df93bb00a6528a12dd5a72c1109663ca85f90b624a64a92837711f223ec3ba877725de4a0c3e895a30ce61b5caa64257a5b60e0c206425397464eea07fc1532b45035606a80fe84a31e5496a894b12b10486305936881a301c42c985f102420342122d45b0c55090e3f183ce84830e04543420f80fe187c3d241e588520792101c427085213ec03f41e7884e10a403f852709f64a9c44b84fc83cb109c03f852709f9077e00c802b033107261b983710ea642c20e2d61f1595070eb0f8a56836706cc21991e905ee46d20d9d1e12ad246ba0d6c11b229d031ea8b8e80808f011c25c80c6820b0bac08241ab87de04d2082c10503560bf491641aba3720bcc8df40e981d223ea0c9c1930d7647ba0c9c193243a0a5c8f3419385360a948f14183a6a6532419986ad02d1010633d804127ad060608e927e82ff1964724416985160a343c495be813306cc04c41558c1a16e499a41538ce64bea005c3e127da1dd43bb857b0f2a186430381eb211a24dc005962d109e4a0c46987270db219cc17d84af25f5002e0f5800a82a304d41ea9635277504d611681b12bae4f3a070c0e11a7104ce25787b281c3378409987b501c21f8409a414ba69238f209ac1eb26921fac72041338f6a038466c81f50fc24d2467340e1826a0f44174813301c2387c932885712be0c0c71e87dd1c7103860f5934901c207ac9a4813d1c4a1f74710413d83560f8c3f9942b109e228c93581691de2528c01d879903d60e7c94d88f92506181ca0693df27a64c9c3dd84b502fe19cc36d81378e02249c41b413599ae382c701860728ea00d4707413399b233842fc947519ce1f7467140e19c361f7470b40cf81c2033a027c04f076a0c3c083412f8b86148a053c0a7268504662fd953d2a7e050c0f48118824f1e5ca1f87ba8233040c9ec4111973207740d8823c821b23ecae741078f5a0ef2082c2eb246e492c17891c680f7081410481cb0066) (ReplayFast.packedGroup 6 0xd3e1a78c7318e231b41aec3df2a650d3e1c1835f29320f7c78743478c020d1c1ae89510ba60d3a1b0c3c31ca90d7e0bd85ad01750d76300876b068e31f463f895112510d3e3dc8f43047231f21a3d33311b6497434b8c7a8687497447d928311aa18041968bd50a12174cb12401380261042157c79903d6186c300854711464a0c469926b073e4c9c3dd80bf2bce0bd415743418702396218fcef111460c7a19fc82302b10cde1ee81eb05b90cbe17d87ba865b145406f8fc08657062cb1543298f120fec499432387f207ec1de40378fba00da112c22518f5066e10783231846309c60c819b2a490c8e3b5869703e21afc6d38dab11f65492183d28b2a4902f605e8cb4848b0e0c1c08c2e844b0e0461d420f8b5216b46114069848a309a01bc7df006e083c77182250fb2102403485a91b0a0c1c74c828d1de223eca928ee8860f0b0c6c24225841e00dc7718069044a0c1c75482431ae50c869328dd51aba36a46a6825d022d0c1e2048601170a2f641838177051a3a62034ce850b5218045dc83210fb218ac47c88fb120a2284778928311720c8c208832500d23a62192c3d71d510c8e774831b06323aa499387991be2394c0f8932f06121d543dd825d02e6036415ec6f705790c865dc81b10b5218542e2877d0c4218042a381fb0f5a0fe497387871d3218ac47c890511720c84208841506c60d9c1b288e9089e42ec2d2432186320f0c729431fa5060c32170c3811bf901a61fd893f03620d343be893f069601a2107cee3041e3a12161c1eb00c5098e1c08dfe841f00dc3ec826305c2171410781b505850b862e285ff045637749c2942f0caa1974125824905c228ea161c5a90c0218ac47d8ef11ae651440b9962303c6042403a85a90c0218ac47e88cb11f24a6c7548ee91be23b141ec91832a9246a4271855b0b060adc239426b85da04ca131d2d3044b4e2c107ce990b52180431588f9253649946b941ffa65e51446b24193845617fc0d885c5270a4c94a1786550cba092c12481730586064c9978a2e832b29c49c241838b8a17fc1158ddd270a17d432a865d0496092451b86d3032505668d6810e815b03846a740378fbe318401b80ac81cf05ec2d680e6815b02b477194871ae504aeae98f4281cf4b2ca4388fb11fa3bc49a893ad039e362a056c17b081208fc30080e7015a41e40f482091de223ec9658ee2824b0494037837c815b05ec2d680ac81cf102411f83f925a2498c0ce8e9907065264771404f9ed2039c79040378fbe013c01b8c60822f0f5c186410783f6498c1128597012902b605692cb11f623f47789351275a031e0e78e8a817b3da435a8f42815b3a5c0d183830d223a9a01bc17b0b5a00dc77192cb11fa4d440e78e9880b7046c28f4037825a1df430081bd07f61f6401b805b017a02b42d4862b11f223ec4508ef1250632e464581f106121e643dd8379064e0e8417a87b2817b016c01b87d90c0202b430a85a90c5623ec77892831972322c3cc94a303e2548c4f040ad806e317a02dc55325ce031c02d40378fb2154c0bd803700b602b477192cb017a23ec0ec8f6c817b180496588fb0d7e1c4421592831de205ec1fd81bd2722210c10287bb03d2036437b90790452053c26c40ad9d9a4b2c47d8ef1275a3a8a02dc3fb0fb21df40de837f0c42102497381fb0f5a501c931933f11ee065c0a4811b022e044c0a7807f0b320cec017805b012a029c39790f70dc60c4c02c84d8814f1ab41be40958c2613da02dd0532096102c828403782f616b43ec84090c02154c2548613006e3b8c96588fb1de21afc9d687111eda02b42598204806f12a41fd87d90efa06f41bf862125ce07ec3d6940724c64cfc47b8197041e052408b814d0226053c27b85511fe602f401787ab0dc64d2c01b826b00b5013e3ec804e80c70f749e9404f814e31843ef804f00c60252073c1a312f902560bd85ad1ae24b2c47e9351039e358a031c4090476013c0bd812d0f9618042a9835b00c6065c6c192cb11f63bc435f93ad0e2202541e7881707ee22b41f591d8812b082410283d303de00fc17480e680c7102411d804f02f6154c6b892cb047223ec3aa8ef1275a0c7c3be83f729924b941999353030616440dc81bf0f220afc1608359040a065406c8560809f521c3ef840904763a0c02792731e86509cae9404facae3a9c3be83f729924b9419993532c3e16440dc81bf0d5a006c0c180630e521bbc08383c303fe0c3c3ff80950256098c3aa8359009e0562031c7630926018a122cdab0d6a366205dc383107a073a053c245014e1f7c6b840a7848a0c840bd85ad03d618042a987ff04121d5442287df26a2238c72f8711070e10ac05d80a71c710c863ef8c5e815b4e4410284b7015909166b98553095216a412288fb1de255e4630431f98aa55e46b2431da8ce0c4608f802e861b49ac7fc93ba861707c420d430983e2082a182c3f904250c069cd820485fb3cf4ae48fa885ef3a54ae48fa900ca3d9a154c8a305510bce06885a485e31b3412e913e827b372409e8fa685d7257499995ce826b33bc09a42e784ba170216bd2831de2590a16acf891f0e4ee479742a1a7723a620a8d3b91e7904f679e93b91f51014e42089491146014a024c0491db9004e009839c81eb188ca808cef2c5d01a62e2879103c61b3c1be4049809203d409e87dd01ea))) (q (q (ReplayFast.packedGroup 6 0x2b8cb17440587be0f6c5e443ef870e481a1c4cdd32cae3daa1afc1f1275a522c1ed879f0ed6210442288a125de238c1cf83ef07390c860d1838306be1a44a4c83df1ed5099e1908b5b04ce2d82190c32116f6521c5e64321834649cc1c1949917050b9e65b8c29058631fa160cd55290e3982135c26b1e8a521c6cd426ba4e60e0c6e994f51b35099e5a99479169503361c1826680133ba417380370c02151c9308ea903e23bac30c83db080e0b742028407006e00241c482e71dd6180475483db03e20b7413581c124c2102418d8a7b1be229dc0668d7306420f9a066c5bd036208bc07280cd285e05cc1ff8219007a1e043aa83270f220b041bd440780122ee2135cea91dd62ee430083db03e20b7430c854718c216b49d6948b0aba1dac53c8a751082212c3ab92ef12a64fb4393812704d50f9e1ed83e686430c0cae294d512b2257418d8ef111464a0c7f1832084a725647788252880b23642089449225e22c445980df0eae228497788af25060e8c9f684230dba1c9c1fec77702a50f9e846961307ce201a1cdcb552b922f221c9c55b119611ca173cee91d0a00dc004838905ce3bac5dc86250c020e5c1cd8e99036a4b941ea83fd03d60b741c943fd806e00241c48bb91dd60e5c6b9439ba77235ca1cbc62525ce3a64ae2831907270f0c72843698b4a04a4aff4357806e2ef2173c2e7006e3bac6308e850c0205ec9b692e71ae5068630081a085cf0b9c77442ef8c32151c0d185ad0ef20e5c41c88e907be0e0c449836f0d4220541b6874910761afc977860106d24b6a173c0371d320e4c77541a18ed64f9c34b40779012212c104820503de07b406d8801034201dc0e642a187b63a9a131c3d71d59096e12d925d2c6e23e44b68b7a84b72f349dc8b82848f0c0c5d542358106145c9b0416f997a3ecca438dd8820b0f7c15081eb24e64f4c65a4055ab924ee41078362801300dc30085530012096c1c48235020a015498d816f02e63ed46ea8d311ed9015611a840900aa10047088247243238fc1c08e988497353c1c08d98848f17142048235079e0b9c1e8405588120154788419383621714a1793250136077c1ff809c82df08d430e816e80ab08d4a8a86292c5e092c02a93ea82df1494078410584b60e2411a8009006e18042a381930c321e5413181f107b6041498d8173265e086401e88411de2212c3ab8759048e228497788af1166254c1cf93ed08461044393812701861ddc17792f91fcd04160c980370012096c1c4826307b605bc11a95150812100490c8e9927720e040828d4c84c705bc11a951504c606d498d937102e636a45728ae71eb63d5400588e12185098e6b293b91d15064e01b800904b60e240b782352a2a18040c981b526364dc40b9839a832700dc004825b071205bc1ab8dd682df08d4314861d0c02154c29285ff01e205bc3ca8e9906064adc4ac819304c50fce3ca85ff1d32385c1f6c381256d064e778819282df18a41f640f1836217143c080f5263658242fa855102de03c21f6cb3f2c5e3c4a1d0c3a1274a40347a143a19ba236642cd925c84b7096c00483a11972002412d83a107da07c49d683db0f3e522c3b58841108a108c45092ef11c60e7c1ce83a307df1b843a485ad0c021f3c3bb8cea87db002412d8f6d07430e8463043eb900e3fdcb2e817d02f2252446982af095e1c9a1f3d54502f249521d0c7950c3218042a3817b0b5a0e843ab8ea903e24eb41ed83bba91615744208ef1109600f421188a125de22cc4a9824707730e7c9f684110e4e049c177826b8eee12b40a9425b806e3ed412d85bd001200dc30085471ede32ec93081f12cae4eb42d68dd71082212c2ae85250466254c7d185310f76185c9788f9e84b7002412d826b18c60ed677280bda4ba23ec77893ad1d55013e05e925d11f223ec9778ef1009e31f49d38c8c809f4eb4027426b8c3204b430085470f2a3b8c2d4925d11f223ec4508ef125061c9c1da8c8b03e20f6c184839f115e09acb0243b5825a446475443af9ee23ecc1f38cbc84b700dc0048ee718ca0f9c75641058b8a3a646e083031b0a256417392831a2e1c9a02ac5ff0b8a58bc2fa942f0caa1974124824d0cc643c438786d3020a0152028c3df18a500260048ee8802309fc638400987120144b2f80370c02154c00881b52a2a08d498d937102e6096c1ea83af1ae607ac104884125364bbc00443af8c020e6e6eb8f9f1f1e07ac8c790c284b706d43c092e504b500460288389025a18042a3839b0c321e541d781eb07c224dcb1695d3136226bc005895912ba3bc494188d31fc6082439380bf0db2085c10a817d02f20bec257810b035200421d7d65f1ae50e869db855e873700dc775405180a23ba21cbc5ad12c10a861ef835f184d01461c480370c02014415083958f2a16f42048e9906064adc1c989590702545411a92832b460e546a68d851b820b9c68b4395846a18a42de93eb0bfe50bc0898dff147605c499b4393ab923182028c03700a20e4c1abce9d0c02245c72c817307020d5c7204393806e3a649398c6480a301443148d771d122a04b1740519d3a32ec028835e871735e4ae48c14871300dc1b9c4090fdd0dc661383871a9d0da63ce8cea86cf07ac1b383e106d23bd4b1b8ef686d34f4c9a48f0c86cf3c3c0318ef886cb58dc63e4363984630a461391ed182d) (ReplayFast.packedGroup 6 0x3b9a00cc01d0362171400480370aa600643c092e707ea4ef41be833d2c0e04640a2925d11f64a0c0c08e868387027ca7341818f020fd41be92c52b0e1d54b2a8790828b4b9c7414119a5ce3a2200cc03700323a247418e8724ba23e497783031cf102862868451280613b442e849504f9008e2ad83c08033006400e8009006e008c08c81c50b52497447c88fb120a4bbc941882d01423a6c004801d0b52497447c92ef11f64a0c48288b9105a028477883df028a091c5dd4145a5b6174c0b8834303621714195898113060d1c1438beb2a963952050c303121e1d540c08bab02e206c42e2801b1bc2295c18d810107aa501c081811f023a00bc0c58b99028a028428b8e8e83030c0c3ca817103621714366832b0f22167c3b983770f9a0f5438d94070386006c0c08310850f1b3412e82c705e21abc14386ad030200ba08cc1b10b8a071492e890511720d7c08c8bbb1d360f7c123d59f1be5046692e88fd119623e4977830302321acc36582471bc23a4c747808523590d7e92e8905117206c42e286cd02322eec74d834387be54fc1b04119a4ba241445c88fb25063bc447c92ef0f2a0c0c48787270eaa1d5c3c887730f9a1b5c5d58a5914aa3a4c1a1850f0e3e04640a941c5838a3b945db8def2b8a3a5a0e2c6011dca052674b86cd0b8a4a54ae287550f221dfc1788bb706323942011c1c51dce05240b881b10b8a0cac3008023280e047c08e82459502006c01741c5838a3b9c7768bbd1da60d0c76c40238b520f5401141d98eaa51720e2c1d91dce0d7c0a4ceed0b5205c40d885c52a4a052448283d5177a22e44169407048a040c08f811d159e0714707802f0636062c5cc81450142145c799435f82e22a0400d834783621714366832b29d2126c28e872528fe13f4391859f1aad076677381d91dd90a565de8e9d048b37d41c0953683b316a4a928905117223ec77881b103b22ef2111c77f05e1076676c850f023206561e18e56829316a430093072c0a37d41c0831b17a1008eb0283c328c22ef200cc01d006e006420f963307aa05242ff8023032a39e474393452a660b820cacf0f1c023be41c09306804701fc11581b10b8a4e1499280230bea05cc2d49443161a2ab4a638b08829305247838f031de654cc782414980fe17149c28023162e2c64a998ab0804701fc2e281948033002400e96330bfe107cb18840900320a541e9401980fe17fc11585c50aa64e142fa942f0caa0064124824d21e2112c01180f9148d007600487e9003902f61228c74807f1e541f6401d80121f8c0048037029200fc05e8c51076a572400e8e82817b31cc78783af0b52549447d81d91df501de06c93c0807f00dc0a483470c3218042a3835f0b52497447c88fb11423bc4941803f18c624a43ca87270eae31540f883db073e0e8ca5188d3024e0ddc4cd82f5095e0ff201fc037001205241a3835f05de02f400ec2390c02497447d86bf0e2219e421584211de24eb40bd88fd26a24a0c47c92ef03a624142d487950e4e210c10286f7096e07a42e881ef01b200fc03b81bd044658142bf87d105f6073400e813909422492111c40907aa088c75193c1047d01de06c86f715463c6c9e084d90736147429580dd00ee3c7478c892509ce1c74380435f806e05241a383bb196a3da459a8b3106bd0eee62f87950c3218042a3817b0b5a06843ab82a11d4e07c41dd93ac87730f6c01e434f83421d5c2d687950c3218042a38f1f157a2ae40f883db275a522c2ae88411de2212c45092ef1166254c1dc4347875e31942d68ee72a4a23ec77893ad1d590bbe1ad82ef009e0f7c1ad84090f2a572418192b712b2257477888a325064ccc92e8c89044a0c86186825d07a10bbe1778f710d6a32f2177c6010642323c65b81f10f320f5c2d49525260e581447c88fb079a22847789283073e528c18682ed04ba313a0a4c009006e0d1c1778e8718a20524300840902f616b40d087591d06549447c88fb120a074c77886bf2506082410287110e4e174406c8421085612dc37b834f047e4b44219434fa78239fa0a4ceed081231cc24b86010b5a3c3c77c9525258a4b4447d823f1de21afc9418149029e4e4410287110f7610ac37b84b709b23c1a177c347006e10341a78a9d15320bbc638434f881a0f7c3bc95c9069e31b42bb8376881b0d3c0d18c72868f002401b840d25ce3a6c9738e9d085e0d1c629875925ce18040bd85ad0852549447c88fb120a074c77886bf2506210c10287110e4e1744210842b096e10ce37b80d914aa2eac748807701ba1364492851d0a561c047498e8f0e3a139a217d2e718a64b9c74d85ad02f64b9c30084292a4a23ec77886bf25060814388872701b212dc21586f727823a42214d2e71d2d103601b840d0852318c181895d2666497462f4429834657241c194991dc9109e2d1859127864a521e6c38307023102004c0090fca0f32179c2f32589107e08d9630879b3b8c74280371dd6497448288b911f63bc400483cd1ae64e9420f43cd801229ec53b80371dd6109c630962f17720f1475483db2a7e0f347294427a75a107e1e28ea881e306c431185c5045640d407881f72951106e20483df21da358a20bc77911cd104e1b4837a881b31940bd83830346250477342e7aa8a0c9c711401383e21e7c1ed80128587357c1618e7484d709ac173440795be)) (q (ReplayFast.packedGroup 6 0x3bc447d95250fd20e22034c0110012006401b806900f60e2c0738c170fd20bba073c011003201a401b807b0012039cae487e9069d01ee6d68c290d6a366a008c0090fc6002400c8037002204cc095807b03be304c3c0925d11fa4d440bd82390eaa4f2c08283711b7a353c04381ca820b180492e88fb0d7e1c44210823902f64a0c77888f925de16a43ca95a30eae081437b84b701b204141ea933102020ddc3e8838705f61ddc36b89ef02a504163c082390eaa4f2c300925d11f61afc388842b02f623f49a884090c4a08ec0cb83871a8a4f04082419782f6154ca4c91d7033a4b940cb41059a762dd46a192e5033a231a03dd25d120a22e447e935111f64a0c35f8ef10c4a180408282c11b32305c5018a071a7a568c0bd8711070e105410284b705f601ea095c03700120064008813302561fa43c080b107c2317cae984c9070e38ea058c4090476154c6e88c231a9605ec0d0838723ae1d5473293cb1b7602c40b7c08722f104ae01b8009003200440958132828b0e04608413382661fa40a2816f290e31920b7cc291aa20e1c6c49499260606741ea92e4828b180471e8dd3196e0e1c0f5817b0b5a47f2099c26b02661fa40a241338fd2374a008c019001200dc0088133033205bc19581dfac6e5934631416f802200dc0048019026605bc0cc925d11f64a0c1ad82930c020ab20ccc7e903be06641e18e82833307846118d5b02f60374180953e82df00dc0048019002204cc0b78625020a0b046b1416f806e002400c8011033204ce204812d046e154c0b78132802300640048037043209fc1338321065658dc008432b80323582190c3e11ac10b06b1b964d18f9099e10c80370012006413f925d11f64a0c149860104ce0d6c156c2ad05820b1c178d63718c50b1e92e88fb250623e497785a90c02309c4c8898f260e0ddc3ca89292b461d5c3ac838d0eee1f4436b890c8583497447d92830d7e3bc447c92ef0b5218040bd964d04721c441e19605040a4e443e887cf0eee1dd416087271ae90b0621086d7096e0bec4fa8152855b0f541f092e51aea56841404267843200dc004801904fe497447d92830d7e3bc43128267020a0ab41608365182d0b0692e88fb25063bc4300817b2c9a366408095a30786081417d8d54855b18041f08d99182e0f0c3ca95a302f60b0438886f7040a525421580d92782364213fc4090c4a08ec2a9816f82de065c24b8c7323ae47546c4840b272905be135827f0b521894300816f2c0a0f0c632925d11f64a0c778860102f6521c1029391065e357a13fc3d525ca0a043aa8239250230a2135c62504d5086601b800900320864099426384c6308c8468cb484c71a5c46f88e32536253ca5e890f1ba108663f481df1ae2078613f8c5e83bf0f846b8419980120064095c7e9032604146cb812b18f5041601b80550209064e1ef83e11b2d04ce3f48dd3286604ca0a2d4390267374c7d995d3196d006600487e3003103c61318e9c815f0b8477a409b863637d2016c3df07b63c7a00ec22b036217140f0942f03be026c0cc802d01e2064a00cc0090fd2007401b8019015e3a0c0998e870b52151ca9288f911f64bbc744805f1cf504ce7418e870b52154ca9288f925de3a241818ba9003629440788e78822f0bd409940af803200740d88623001200dc3008117015e16a492e88f911f62284778814504323aac0f8879f07b60c24156832d073e581406c8e551da20b3c18d870d062609746f9429591f24bbc75593a71d35086692e88fd119623ec94188f925de16a42e286010a8e0c0c487875500be3a2c3c085cd0f223a8435986cd0e8a145c6f1831b010a43e499e405f8f2a017a0a2c5c5028a006c53e93851775051692e88fd119623ec9418ef111f222842d486190b8a18042a38795121e1c9c3aa87570eb205143c080f50b9a1e4435986cd175a07c41ed965b061222bc1cf812702020e8c5c4892112e22ec405f8181895e114c15a8472828b497447d8ef10c02102414a83ff04560512057c117003a006400482f11dca0a8430c81b10b8a188c30085470f2a0c843c0950119de3a9c0f880af1bde004c897841128920c9c3aa88b101b2037c1bd8791115e3b341b487450e7e12442ec84da815f07c416e81b10b8a188c36681810f221d5472893e3043202bc12e832702e6037c00082c727ba529c766834710c90c867538e9706230c0cae289591bde0a1e778828685e300741788b37166658bc5f942f1822e007400c80370c02091c07a8bb6848f10241ff8247157e2aecb178bcc848f091c181934512b20e047788145050e08ac5c940f3a35a1c7c07983c080bf0f6c02f87d0852b497447d9283121e1d5c39388f925de0c0c3ca8ef1114216a430c86010a8e25d42028bc912f20ddc3e881f106121ddc36b88d3073e0bd42578152850f0f6c20493a712b209f645192830641091e2038bd6822f006401b81171dda007407a87810362171400480370c02154c77385a92a4a23ec778928306ae3ab43a6932f06124c9c769817301b21d540e2cb990f22542408c41818b8a1b343c88755225d04663c085c52b59045e00c803702323bb42d4801d006e1804204952511f6241477888b907fe045c0a2822b052905160d88145279d045ea9288fb25063bc447c88a1052617fc5de8e9d1d5a0ab4a3e8116828b4e249924119806e) (q (ReplayFast.packedGroup 6 0x18c00881c12c6e1e541f38e14818300dc00c8011017202b4060806282170d2c1bc40c18812100c0604105836a1e049e5876f021103060da8d7124ba0ac46b240ad8172018c00c8009006e02b406087e31c22041408740c180c624dc085831b0181043e1d08f20820b07ac1d093d31ed103060318011038258dc3ca93b907ce3c7a056c0190172018c00480ad0fc60e846d540ad803200dc05c8e1100c61ed4060825b020a02b418d803f0202365a082c4090f6a02e400c803708020304708823d07a20ba4008921900c617140e080090c020a4c366825d24464794338825510be218c44f88f3071a1af43bc8303084e16ac1bb82531b4d030603187b5003200dc05c8e11081200442e28009018202b43ca86010aa600fc6c58d970b52497494c81012c6a0ddc47c88fb11fa1d5418a877311424a0c46593cb1aaa0c3409992c901f1030603483d0817300243f480090022018c00c810f0172102405580c1036a17143c0833306f60da40ab875503d618040ac925d020a24b447d81731de200041054159815606d42e2878106660dec1b481570eaa42340bc40b980c6002400c8011021e0f840f587e30c0202e40ac817d0b5233b492e9605179e23e447d8d41286d05f67a18bf3066e0d820acd63727723a5a05cc3e103d61f8c3008409025a042c0bc85a919da4974983960515822b1447c88fb11fa4a6ca1b8ef111965194a28820b033a06a40d2817302fa02e403d8b9902121fe470680751e62209415b815882f31f8c772410b87c207ac30c86010a8e58dc84689370f2a1d64b1693b915722af4005895912ba3bc494188d31fc60824ad180bf0db2048c0be817905f612bc380810b0932247a087c19b021d055e0da92e52a0217140ab419b8156102406085c5036a1e04199837b06d24b94a8087e307aa055c3aa8d75253235c20abc7810f221b1c36087390e7e0e9c32840698d9a01a2099c5a90c02531c48783771b221d543b985810b9a1e446c786b30a224e5a087c6010162497447d8ef111f24bbc3f1841b260e043c3aa92991ae9043e3f18d6308120c0c96d824b27220a040b9807a81631f8c20481931ba2365c4029295268a0e044ac95c50eaa352c7789283050201ecad18173040a0bec1e18d5a80c7004400c8009006e02c403187e3008902c600487e300121fa405840c397da567c71840b1806e002400c801100c6102409980c303323b9c2d481b503d61714300840924ba23e447d88fd25363bc4465945104160a340b9817d02f204b408481e300ea02c47b88b451686390c7c883d92a9246a4abf9605035202e415b87f5067d02c62e28553036a497447d8ef128a205cc204828d02121e040f195b72636055c03a812d03d6180410580d902f205f447e88cb250623e494d85a906b6066c0d09465024606a405c810f20d21e64058410f95da2bac7ac8f5f0fea10b42828823021d06861ec955f1ebe14442169253081649420cdd3c103b204620ccc1b50f0217143669589052e01ea061c0631c2206640f5860124ba213420893d311f223ec7918f47159a2b2494d88a120d23bc49418799235255fc1cf80c327761eec0d481a50a2605f4afd419980c638447b58fb31e8a065e932884f2506228c77884091c8a0c341c083d104ba0382099c011006e002400c80630b8a18042a985471b5a37646e981f10f32185492e88f911f622bc77892832776528c99387bb02e603643aa84af1b8a04cc3c081b5038904ce30080371b5a1e6492e88fb25061eec77894a311f222842d48e111b364c1cb02830d07020bec69c825d1abd018e3f1806281e70e9c1d5837880c73a243f48063036a1e04199837b015635dc2e2840901820da40798eec820b16a40da92e507aa1804b0240f3836a4b941ea8ee703d618042d495252cc223ec7789451041605cc00040c1836a1e042e286cd018201ea031cd7700c61fa41b340638fd235dc0f580f31f66018c7a340f39aee03cc08285a92a4a04ae47c929b24ca3a72082cf45068238f2079ce9d03d618042049265122e213c0b98ef12506082c03d82810eaa1cd4ae182fb07860b0a03dc5c52c4608f4992406981461f0202ac77f0ef61c22027cdd12b92365a008c0090fc600243f4804f0f020d6c0088009003201a403d80f307c207ac30d86010a8e0bc46448cb504c601543cf89370eaa0c6cb169613100e3fdcb2e93cb056e0ad40be81790aaa156c46488d3193211dc25582ae80ab322465a879f07cd013e0048019002201a403d80f3006e1fa4027963700aa31ea079c60102f64db203dc069002200dc03d40e786d20df2058c7bb095e0aba03dcc652cae3ab2034c0110012006401b80690f0201ec0738c1907b603cc3f48c1118320f6c61387950c02066c10780b10eaa4974b2d963502020ddc9e588fd27760ad415b858107263072079c01906b6002414987e9058e308a073c00900320044034878101ce1fa42d6817b0c02066c058875524ba4f2c47d8ef1275a367c69f8087070e4ea2073c5ad02f600dc0048019002201a403d87810c02102414986cd0fd2066c3aa93cb0f221644711832701ce497447c88fb11fa074c77886bf2506232c9d6939f141a282c6d58d9f08561d5cad194430412081437b8da10ba2036426c93c10a3a2df46d1808309ce1b5c07940e79ba20ee46d3407b9b5a376461493ad0b5a) (ReplayFast.packedGroup 6 0x6640b9856d259a44fa0ccc0f7265e323a0cac76d0b72152c3118f9b1ebe329496585b100ca23ec47e8f391de2232c3c081bd265e16943c893cb02e6113c35986cd1f0215b4718842b010e11ca0c4c0371f5e2cb47d48b2b1ece1854b1781f1054a32c495d92cb0b620bdc73988f911f623f43c081bd11423bc494188cb29464cbc9df87bb01b205cc3aa86f7096a12dc25793cb20ea22bc7c4837906b215e41ea825d08de11c4a7e82bb1c6d06060c08e8880b30164073418391fe18b202cc1bd0c461e042d283f50d9a4ef41be82cd0676219422c80590911060677081571dce3b4c0b58c6482fb23ec031416b9dda4b2c47d82d70329056636682230f2104ce02e837280e73b9c02ec7d90fba04cc07480450b72152c3be86230eda01740de83fb23f20dfc2d2832906f21e44357807306d20cd4b1d86c90f52117ca3595ca80bb055c02e8c6082af06c4115919e80bb3b8c74c832500b904ce00f8e8525a63b8c6308ecf259623ec1e18ee905ae394a098c383070e382a091c43d0ad903a60048edc8057002476d401f816a002400f87e3095210243ee8037005603a41e74117aa022512074c02b0b72152c29986232c7e1db40c8891902e6159c4cf80e90f0206f43c886cd06d20d2c1bd40e988120ffc7738a8101ee03a408d84a281ef17ec07b40ad9e1e02b463940f7a596031c47d89e31e4503a62fd8c8f1952327c99792852a0d00ae0fd80a7036208ac20f8b6329fe4c6403f824500562512053c0a71d11031e1c194be814f267c0fd862325ce58fc3b6817302aa159c2158ee70bf62a041c7805b014e31fc7998f3b1c1e021c1e040a7879a52fc632405b8eda183431385b90a961b34ad287910be212749a7401f8952002400f85c5036208ac02d87b50fb200dc50f932929fe061c05380b92a0240d205cc40907fe2a0404e40a7836208ac98c81fb16c62cfc017405b88121fbc254840925a6016c48c83ce80b701240c18f08803f12a4004805b003e031c05c93292b2a1f640b98cb7014e323a063c10f265205cc3ec8ee7011f17ec96588fb1de24cbc756401f8c2212a431187d903f61e9c8ef80370a961d9c99495950b72189c8229369093a0f14a3b9575003e05ac9a785a51ffa117a031c5fb259618ac2d78c9e80b7016c1b984a900c6023c62f8c512c7e1db40b9856718aa029e2fd932f1de223ec31585af18b1023e25480630c1a16e43be80e91dc6023c0fb94770e9e045c07b8e78811f023c30685b90a961df431193690be2127405392cb11fa4d4447d92831de2031c3aa81171dee4efc777411780ca39ea063c5b10bf6183499c8173018d03de0de9420814f06f41fd95cb014e1cba074c5b90a9658fc3b681730ace03a40f48ee30bf65212074c1730efa03a477185fb0b624b2c47d88fd1de24d44063d32f018d03a631181bd07f60ca4114811b10c9018e004806280bf002425480371f6217ec2d892cb11f623f4778935100be05ccb1f80ad9df6019477c405fa65e073c791405b86e607ec2548623001210243be83f90f5a4cfcb0b805b00fe02b405c854b0b72183402f86eb01ee1cbc32c86a30d5a1aac2d293ef22d6110c15394dd266a122c0b987552b360a8c61d8c3f186630dc2fc80e92a0d02e60248caa815b0fe402d84a9001202b405c85b900c502e605c83f900b601fc0fd87ad2c2e1df499f84a90c460f0c0de85990676045c3069477014e253208bc0491e1102e605c80f781ee044c24f82d9251102e605c810f8952018a05cc77d0c46152c99f83f900b607ec30686eb0e5e1aac2d281bb033a1a8c32c87ad0f0e01fcb0b93ef22d60a9ca6e81730312566c1598ee312820e0c6fb405b823609dc02d40ad881212a4004805f00c7012476d405f8efa4cfc3d681fb0c46152c30685f10dd6225c39783230d460f4c1a685b90f2100de0248fa880330f84b1689370262097c0914011870a04fa004c0090fd2018c01b80090032004405687e300be02e4084d6371d0d02e62e283670f0207ac30c86010a8e3c345498a95211a24dc3ca96132c5a002c3aa87570eb225644ad93cb0f223bc494188d311963bf435986cd0412568c36c80bf0b5637f42ad818080bf02e43f18d8324ba23ec9418ef111f24bbc45086190c02151c6bd8d8721e607c43cf839f0612017cad18117115d02e608487e30172361a060c0a50a6e491205cc0c1017254043c087950b8a18043aa875709264f2c3c889ff13fa28046c18d7d0d661b1c36085a924ba199c47c88fb11fa241436a92ef2506232c45c95a30642104498387cf062a0ad42c0877708ea11cc2588152821304243f18d868213171469d86cd01721e043c887550183243c4a8933324ba360a05ccd7906ba360a056c0090fd202b2046c08d12b902b605c801100c6006400480370c021024056835b0f0206643f180c107c2043c099815728ea246c92e871b11f250dc081925d11f24a6ca32858311fa232c47d8ef10b5206d4300855308124c1cb02828d28a20adc15a831502e63954084836b1eae07f4239415786b61e0409987e31ed21e7c1f081b50f021024173413387c207ac30c86010a8e423449b87952c261d5418d962d056e0ad49e583eb211a58dc1f081eb0c022b745708f53001616ac4ac895b12ba3bc44658fe3041251942ad858308e5043e0318601021e3864a3a8e3a821f))))) (q (q (q (ReplayFast.packedGroup 6 0x11400e800502ae014462f8c63017b315405bc7950bf60f6c155963522de0aa44ac4051809617ec028803b191a30fc057c381000d00ee2fd83df06b618643ca95c5268a4a5418194c72c6a02f44ac8571265e0c240f8853f11464a0c469803b073e1c9c25582ed026d014602585fb07be1db42048051191a07c43cf93a72c6a256499788a302e60e74b2383d080a310243e580d300960f7c07394c70b5e320c2c78c8a80970f7c1ad8c89196a4d140738224800b001402583c52652543c02b86230a9607ec3d3860f0be208c40d885ff04562d8c0c392fd263204cc01784bf0982093405b83c7270d012e00283c518a1001602585fb00a202bc0d885ff04560a6420f8643263201fc1ea816702ea00143ca8e9a82eb25141208a2c82cf06c4115931902ce2a6c4a24167807e28a44a240af98a20146025815725ce314c0ab80af070230ac3e5840901a6318c02894c70b5e31642c78c60815f4d14631404b80960a6462f404b809631b42ff822b0c8602bc1ea840f11624bbc93d83031dc9012e0ab8c5e8073002400f80390095045e96588fd26a223e497788930b621de41ef83830346095c063836f25b64e8c1b681d102ea09a2025c1c1003a16e408b85fb259623ec778804b2652059c0b9932f036e06a473d41b7a59623ec77885fb265205cc99780cd1d15012e08b92cb11f64a0c00e85b90a961f2c3118409036e07143c081bd009601643aa890f1d0d012e1b481c700964cc20e3c3d506f907160668eef15122a1414e8ef6836f045c066801d0b72152c3e5812d0c4610243b681b70f0206f402c836906fa0dec1ea911926620e1c46241b7822e033409691191d1506962ef81e924b5045e00e81171d0607042dc8167034a06a6a8793290ece183c2dc854b0c461e040de876525221a943f190fd0d0611fc33386d3261e12741a5941106f607e4a9c41a5a65205cc01680bb03430e0c74b4117822e3a0a0cdc3871bf901663c08058822f00742dc854b0f96188c204876d022e1e040de929101a6169435987ef2796113c150836906f60c9c772803d83360e1c70a8e2724d600f42d988a502e6071c465856d085611ca0cdc795081e4ae445888b50b0a15d4450935103a249ac70a80871ea5045e00e80b981723da4b008f42817300b430c86070f2a572478f81f101ce04c420780b9257222c445981730af622bc77892832c7e0c2439384af1e69039e3e5840901a61dcc9f689591de209f2069c76d00b316e494640398012007c01c81fb0382007431180cd022e016406983f51cf1016600e8623033606f41fa92c50236039c02c8ee881cf1e042dc854b259623ec94195870eaa039c007c7810b72152c40c800e8337045c0a7c0cd1cf1045e1e292e7019a3a6c97392cb11f64a0c47c92ef0b62007439386f7022e06241c3814e831303346f0414f819a4b2c48288b9082a378418a83c31c8d045e3ca876d0b721f2c204811303121b343c8877306ee1f341ea871b280e498c0a7874682271db414087ee8073002400f803903f6070400e8623022e0fd408980d38b72152c3d3860f0ece53441de8733078e034a0c4c7cb06e5044e3e584090fde016696892c5029e046c0898781037a0fd41bf814d0b72152c3118058822f0074039c0731de902eeab180b880e71de41ef83832b9255bc0b993291e1900e6004801f25ce3a5c00e877907be0e0cae4956f02e64ca4772401d80e602ec01c87cb0812007462e4039817600e474a80f518b902ee76d8073025a446475240b9a572103c2c28575271d00e603980b901760d6c20487cb07fe01242fd83df0ef202742e281b10bfe08ac1139319036e046c01c807f070228d481a40398bf6001cab78ad915b605cc01c409d990e14fc00385110a0e0e0404e40bb81722c8c58f8cab2c5e3c2205cc3df07064c0c03996011ec101ce74083c500e63a02047c3df070657249988fa680e74b9c74a808f00e60b4c657407387be043c76586050f961e540398303007e58d4a63895912ba16bc94193330f7618b425a8507040a05cc04e81b104564c9204ecca718724fd464b408fab923b7a039cb1f164658bc973805d85fa32aa00fc409003e01743f287df00e6023c1e7801f00ba1f7c039808f0466182429a852500fe16f4204876d261e16d432a807d0322027494883fe811f1fa4789965f072208cc30485350a4a01fc2de876d02ae4c3c2da865502e6064404e8e9d18ca0f5405d85b324f901ce02e80090fbe3b8202ec01f0012017403987b5143e3b9c770854b0c1e4ca4a878057011e06c41158187263204cc08b80b8826706c411593190c4607ec3d3841f16c617c416884a6811f4ca40b98133011e31920c0d3292a1e015c0b987670b72152c31181810f0206f43f187910d4a11fc34194170da5060607b87e3197504ce1e28e8880e7017400f80090812060403983ce81e35404677894480e70174004801f0266060432f86230312152c2dc876d02ae01cc0788781037a47e43c893cb21fa1b3436386c10e721cfc031930f11f224142ed85dd114222e4a07866706d21bd41be837b059e0f54193840f0732323c1c38e1a81e3197c0ab8195033606840789303079a3a720d0c615191e32f463f81f10f320f5c1e6936729fa22cc45c85711de24a0c2ea95232945066e0ab876d0b72197c36687910efe163c03188fb1de2) (ReplayFast.packedGroup 6 0x2b402281bd0f0207142fd84090eda065406993cb2c7e018c085890507aa22e404d8410815b31fc0568f392c8203da032c409047e2d845e88781178e034c3b68b970fde4f2c1c38be5016605ba02fc005003a00ac01a814302ca0d6c2fd80ad0eda071402f81952c7e159c0b98063250a066202fc35b00be019465d405f991e017c7af416597f62f74a068b608287007401580351dcd043e3c0840901a638f418d83ee817759047cd4035800a043c3be803503621f740538e84806b102405d80350fba3aa40328c60814f16e43b6818f014e47aa092d1810f2102ee2dc854b0c461df40de85a507f608fc2f78227098613e409240a792324612015c01d000a00245da802b006e3ea47d78f6701be14548ba93de805700240028bb500561f7402480df0bf6573c47d8ef106123d8a00ec01d078a1f64744409f8fb23b9a01cc78105e500760048005003a00e405d8175013e029c0a1851501be06c42fd85b92b9e2f5447d890502e63bc446a9283105a425c2e885d3097610ac2b687550f723d1c00fc3f5003d050e05381b1013e17ec05d85b90a96188c5fd8bd1130a261c5fc81650f020fd496288f911f6169408193bd06fa074c16b844f067a04a49f08ba717e21c2427c84f106d204463668746814f027c05d8409047e4b440e28bd0813f02ec05381c3020606ec0d181b10b72152c0fd8623081206dc3c083f523f20dfc2d293bd06fa01c419d833d0252041c7d08143023a0da4017809f031a04420a1c54b0b7204a408385a5089e040c2048f9510ca143c9e58143002e1da473785db0bba158c333870305b60a44a9486f4836f16e42a58acf1e8e2b2c79c86270c1a02540998f3b0b4a143c0db41c3a58a3a720ddc1b10b72152c0fd862317da2f444c289870f020fd49de837d067a04a408341a381760dca053c0bb081208fc9688f39014e0dca0bac01d017616e42a581fb0c46102459d8b391e8a1e040de92d107ea4b142d2823f00e24ef40abc37d067604a41b480590ed24a4c06885630522078c0e18864820f152c313860d2526561205dc5b90a96188c204877d060a1f7499f81030e36043c05d8e99037a4b442d2823f09f24bcc0ab832917aa0da40b982908177043c3be933f0e361eb40fd83f92c2e102418281030fba16e42a5862302ea06c46ee85a5089e13e497986ab0176041c5f4417588121f7411f92d11d31043e3ee8ee280730024002801d007205d408781a30a2a037c30287dd0b72573c5ea88fb02e63bc446a9283212e17442e981bb097505964c389850b7218ac31685af0a06141c5f2816517e1071606f86050b72573c5ea88fb02e63bc446a9283212e17442e99259037710ac2b687550eda1ee478a41a38fba2ef20bac7dd1da600740d18174836f113c00b41a3803a24640c1c7dd1d1105d63ee8ed3014f1f7405340178bf618b447c801711f504ce3bf934f25264ff200bc1d3002e13a2087c7dd1dcd00e60048005003a16e401c8605021e3ec45fc80df2b9e2f5447d81731de2235494190970ba2174c92c842b0ada1d543dc8fb4821f18142dc854b000a188c204877d060a4cfc081871b1dc6043c0d885a509f204cc76b41578c0a2fbc099c507030613aa087c4a908120c143be933f2982040c11f8bb901be14542b492210816486a01cc01d081200e43f740178a96174424880170be102569b487b125264d3cabe40398b72152c0fd862308121df418283f90f5a4cfc08196170e36025401c81b11bba169422784f90d564bcc05d8f97020f3e747c993810a1e525a01cc409060a08fc01c8ece81e310fc2b6403987f2498c0dd81fb0f5a585c3be933f133e00e204ac77d267e0fe40fd87ad2c2e102418285b90a96188c04a81b11bba169435592f317d202ee3068fd2812b0fe40fd87ad2c2e1df499f8409060a08fc93181bb012a02ec4b5803916b102ee0638bb302e658fc5d4409587f2498c0dd81fb0f5a585c3be933f17ce25fc01cc6270c1a10c42e59618803b00743ec8ee0803f54340a0401d85162ed40878ecb01be00740fd862308123e947d68cad0a2a2f543be83050f5a4cfc0b994c1012a4024a718110803b0a2c20481c1047e043c7d686230efa0fe43d68107267d00163118009003e00142de87e90fca08cc00e80390266055c74c8781037a02ec98c80f11971055e3f287e902ea32e40ab8f1082eb0d6c3f4830312b255741f98c8a8267002400280b58fd23b7201cc01d016a08cc3f287e90b7a3b7429a860900723a643c0813301763c42099c76d261e01f494840bb8c46149411985350a9606f44328ea900a30f6cae888a12ad649aa01cc38307be011405d876d26ed00763f287e90422597c77487cb0c0e0e52002c01f0c46002400e85b90072001402887672652543c0b9842500ae04cc0d181b70bf6059c0e281b10bfe08ac0c3931901e22a940ba84d5005e0f545b1840f273606920e2d32902e606dc0b3800518a906de0d1950f084a00143e586230812317c0d8822b263203c455d81c4834704cc994950f084a05cc00287cb08120d6c1ef81b70346319c546822b038b0ffc26a41b782664ca41ef877902e631b42ff82e12add04cea878425265205cc002856b035204cc63d8c7502cf0f6c0d14133800a04cc994817307be059c0d1c5fb0f3e58d499741678ad63152099c56b0fc632ca028c01d000a)) (q (ReplayFast.packedGroup 6 0x7e3f4801e80575774933401f8056007c01c8c6e803f00ac01680390f0618242a585bd0c4600d43c081bd07ea0dfc00f4035806a00aa01ccc6125ce00d6ae48e98803f007cb0694d10ed24a4c094837c805b00ac76f87e9176a0e5c785402b8fd200763ef8eea802f16f4294843b0ace1d843c78955020d004e0028009003a005c009802b006a4ca40b98167005900d60158bb50bf6012406f95cf11f63bc4184802d8fc63aa2015c7e31dc5004e00b801d000a00240098045005616e40168035007207048c38919007a3cdc14a95ce807300ac01680350eda16e42a587cb0c46102411f80390f0206f48fc929100b21fbc87e86c70e7e1b041b493cb06fa0dec05983d5066a199c36a803b009a07c40b3875f02e658fc768404d991a38641c39302807710243e5803900b216e402d80bd25320404b058de706360c643bb877522fa289c512815280733a6c05e8e8b14aa296414e40358eda16e43e5840906b600d448c804d007500b6015802d0072461c5d5403980722f6c88c8b5e80732eb488c80bc805b00ac3b685b90f9610241ad80cd005a246401c804d8fde05641e8403d80b602dc78d403b87be00ec02e93a71eba3864ae792ff2b3d00ee1ef879500b600fc1328e128073101401c8bc9016e2f3a01cc5fb00722f6c0578b94807317ec30c8795298e0c0c01f96350ae225645c68b91294607c429f84ab11a500d61ef80cd006a0b7c6464035819a0f7c3ca805b298e099464285af0ace320a016c3df019a2d545af80e70075004e0048005003a005c0158045006a004c0d8802c80271db401a82a10b72152c3e58623081200e462f8781037a4a4402c85a50fde1acc3658369089e0dec193803d1ed22fcc6f78012806b011401a835b1232197c0268ee506223a9a026c7cb048e2fca016d1871232029c0168bcd1e3e3d0c79a877303e202349f6404b8b721db4b1c403998f602e401c403586b600d401cc07318d900d61ad80b9009500ae5da8edb00921d7c0f88ea480373e9c7b093a7007e256471982871e11005e00d8016803f07ec311803880370f143f18e84802f07ec00e87cb000a188c0048409003e152c2dc802b006a06c4026801700d63a6c3c083f5258a47e41bc85a500e2055a00bc04d002e540452b40178b72015c02d801b009a06c42fd854b03f61f2c3118409002e3a443c083f5258a16941be8129261201643aa8769121e4a4c4a880d12666158c48e959080b7573c04d8bd511f610ac0b992832c0615b200bc60d0036189c0d885b90a9607ec3118133002e16941fa805b2589005e30686270b72152c0fd8623012a04cc2d2844f002e3a3c2b384570ec2041a00bc60d0b72188c28b806711f6241477892831172243c3aa8e932b26005c0b996270409015e02681b10bf616e42a581fb0f96188c204805717561e041fa92c523f216941be8129261201643aa8769121e4a4c4a880d12666158c31594b50b5e2ec202dc37d01a204a49494057aa0225da026c04d00ae3a1c8f589190856016a02ec95d12be4ccc45c95cf2b3e38ba02dc09b1da1015e5dd804d87be1de40d885fb0b721e5418195c5007e4a541bb963512b225743aa85af25064ccc393862d0dee140c02695cf027608140b9959303c637a40548ebe809b0c0c4ac92830b7201347428b8b177e1b3405494530b9901360d881fb0f9610240c791eb02e22464053919f21022e64212859f0efe176c2ee87ef0f1a01343a3805709fa047c10e811d2c2e00ba02bc7cb08121cc4327844905222e2201ac005081208fc96880351d3600d40028409047e4b4400e80090056007c5d58c53029e4b443e584090b624b2c47e935114aa296412c83d524c60674089818901020e1c0e84035800a002400e802b006a03346314035800a0074004802b003e07ec31195c9060600fc4ae933318c22d3cae78c2b00362664628805b18b500ae00f85b9005600d442a8ee5006a025c5db81b10b72152c0fd87cb0c46102474b878107ea4b141bc85a506fa040c19e81292612041c02c87550ed2243c949895101a220ac2b19435296a3b3403a93b31d8500d674187cb081224643f78bb70cbe3b941ad95c5029237ba015c02b081208fc9688e9680573b94ae48c5e803f2ed401585c503623b6c2fd804901be1454ae788fb120a3bc4416803517aa05cc00f8e94806b0124ae788f925de0c0c76f402b976a0e443e58409047e4b4401580492b9e23e49778e950606045c657402b80ba3e9a00ec0050012007401580350fb2015c04f856b0bf6543c215932902e62f1c04d805f265e3bc478388fb2b2a247477f405f8fc63dba02bc09f00be102411f87d92652543c02b842b084a1d9c30785b90a96188c0568781037a06a42d294772aea05b404d82211e0e0344aee862708b502b62fd87d9265205cc0cc81811de256540be405f8bf61f64994817317ba592c5b04035976a1f6401b8fa91ece07c43af402b803a1024002802b006a050c02f80ad079e461c8f5891917a210ac04d8f38815b001400e802b006a050c02f81b1177a002474481c10bf6063c8f589190856026c7d08f5f0f3207c41eb82dd1cde02b471880c3063622c4459830b225e2284778928301b64cbc09b87ba815b0974a53831f1f0223ec033409b81be573c3af88fb0ba2235492c405f800a007401580350286017c03281c506e6) (ReplayFast.packedGroup 6 0x15e20480590eaa015c787908d1e190146028809d813a027c052d6372c9a31c204fcc7329423be204ec05f1e1901460278d89071601ea01fc005000200543ee85b9081202ac3b6803f0f02461c9488059279608ec363874500a205840b1810301b2027c0b9809d27ee0294a78884e814b07ac9fd89f1042d0276204823b0f024f2c04e806c813f1db42dc963f284a15b204ec2051de223ec9658c1280e730a46a8806b1b7d01b66118dbb1a9601ae043838722f101462a5806d232900fe0008005002a1f74004840900a2063c48c91eb0cbe10ac039806b013600fc04e809f1e8e383479883e128ea16bcb028f21062a0d8204fc3411c86220c714409d83d658dc04e8f331e7216bc288952511f223ec77888d525060b5c10585cf1cc612bc1e190691e4502769328341109e038471882d72aa100fe04d803f1bb236641258dbd07be16bca7d403f838200fc6cd8d910f2a02dc04b8d8b0786355204dc0a50d9650d406040978dfa038c95d94b90ba212f201fcd7706061de401f83df12ba0ddc6a293330b5e18b46a18507014a1b2c0978d4680d710243ee8073123201ac32f8179287207ac30d80971e8a2ae455e8f350f2a002cb16895912ba4a0c7f1872728ca12bc476409783d60d040a54073831e16e4089962280d7246432f8d971ba2374c0588193007e369c0738d4a80a3000400280150fba002403580730812025404b809b00a231f41a08c3e81371db404a85672c6e026c63f8f39272a05ac85b409b879a396204bc58f01a502560468051197a31f44418c9c811b58dc095806280e71f740398dd900f736640668c2680e701cc3ee808d00f602546cd8c17140e280c12c409587060512046c7dd1ac60f7c6bb40738fba1024069858f01164b2c4828073117237646cc95df022d01ce3ee840901a6163c04585b10ee601cc03d838306ee366a045cc1d0b5e0d8a03dd303182e4d14614407388121f74069858f1c220f0c6b183df00e60e0c614407387be30a40318d5f297e23ec16b807182e658fc6e2406b800a000400a87dd009e00b6204802d00e21dcc069806a80e350e40f59611005901ae0988224805b00b40f5806b00e23d1463d87952c9101c61c19349196d01aeb098e591e89013e611804f1ba501a66c48d79007e34ea033c755211a3b9a02fcef527723c3a02bc05700bb318cb268f1480af58dc029cc65299a4e5200ace85000200142048ee3002a1fbc6b991eb0eda1df48c3891903d616e43c891810bf63a649328e59109e4a6c1c08ef111f2082c31680d90a06057413c8df110164b341624015881200543f74051ac9a4e541ee8f46802b001477180011ae6014400a8c632a424e5200ac0010012001477180150b721db4948835b1ae601443be8409047617ec0298c8b07b205dc15594a3265e570431680d902e616bc28181630ada120464d405383d617ec2d8819f25964e5404593f911f60f54a0787d702063bc4b0f9451041605cc06c933b0ada1094341918128d6056c23d8538802b35cc0288053002a4e5465c405380a63a6464583dd032d014eab0939480a3013401ec76d06721df42dc803c809b1db40268e9924ca396494d838111f230f4ae0963b0b5e326a026d4a11d3101162fd8d6b2c8207fa01ed29106660fdc83294c906ea587c0df86ad02d253e415f8359032200f42ef9577061d00f6a6483f706661eb410083bd28d643da01dc9f9020e35aa016ccb500263d0a00dcc5f284e07ac0cf81a1268d000600280090002006c784802d1add007ea2887f31de2007a016c7dd04f5007e2bb826e803700247858001800a002400d80e90002007c01687dd007637347b293a51f5d00ee0e0835b007658dc7b383d9020a0aac7c485af2b8100ee6d280b71b9d00b600f8001005a37347b28039195d00b601696370fba3d9c658803987b24e52016ca15142e3694610829d00431f746e7401f8002006c1ad8dc91f4e3d841ec801f0fba3ea47fb80532cb9007e1ec8b1d164252f442b895f001600da000c01b0fba000413d8d6e80030ccc3c080ab081237247d38b21163a3ea40f586072c5a24dc00583e112b225747788fe304124ebc10a81731956067403d80010b8a104a00dc02d1d2a3b7400d80490bf61f74010801f05360274658401b9dba00b474a801b006f1f747d4402d9dba1f7476e8391027a007e0168021003d00b61478d948043171402485fb0042245c9328173253623e4ae0862d0b5e140c16a80a50d9650d424640219b9a373c181803f12b2352416b80691ab1007e00f8d9505823d0200fc01f294232c4b1b8cae803f308408b8dce802f012401b81511b91004e1c18e58800b004c3f28013000a00242048017003e02d401d83ce803f004c01c8013003e002400287e90fbe005c01e854b0b7a188c0108781037a007475483db00a255741b4883b12b24fb463085851d0a1db42da881902e6231c7624021804200b475440219ede0084630403d8fd22ee2016d55d12b20c0c74c4021aaba22ccaef8e98803f004c3f480e8802f188c0fd802d0a96182400f81b1045e4ec4b0786310076005c1d4821e802f18243f491370a9601fc010803d283a06bc00b86e504e60354b32936506260ea4a6b403d804201fc31886090fd2152c29e862702664a5c1d480d08077063c072401f803e00e63f48ee8806b1de41ef83832add))) (q (q (ReplayFast.packedGroup 6 0xe42f68d2107be343a01ccd191a560f946884035806a2d5a00fd3a707ca007a01bd37b001100d601a8b8f010e2f7a01ac08301023872019c17302f6564c138402f80023ae2016c3f12c3e188c09a4027800239f2010c07f0236079432b401f863e2562008c0dd0022081200ec0fd0c1a032a00dc26d08a900660a384b8802f1804388401384e234a2007c42308a5002e3bf886c8013181c2724005889a0d542b3400180021fa4000800501d235cc00b80090f0203a4000800b036a4a5c8c386090a9616f430e8005081216d480387df0f2206340c3807d08f21a9422486d32a2a004cac483450ea2100c0bf92eb001e146ca97821b0241002e002800101d235cc00580178eaa1db43b3801d211a3c42005cd730b6a1f7c0b987e51dd63ba41f081eb0c0e08244378841135e26c4977800a802733bca8081b50f02124c083830f25d60a0c1db837a801300040748609000a0024b148d7300261f9478840139d32499442b895f0c1258a418187df1e250026000800900261f9474c87df1e22499442b895f06063c4a009c00903d603a4000876d0fbe16d43f281731d320f74932802f109e214465c8fb51de24d441c181cf0b8e009c44a81cb0b66172414f8207027249944278ef103d60f742e385c9040e105c42893510706009c44a81cb00c2556c01983ac801300146c28005000203a43ef876d0b6a05cc6bb8d63006a304a000c0010fc6000400280091dba4ca40b987d91dc635ccab6801e800300140048409000208f400980170032006c3ee8021005a017498d81730bf610241468ef111f618ac2bb87f307c23bb2016c7dd2c6e3a22010c0050012000400980170032358200dc0191db635c43ee8bc11dca006c7738937063637f200dc40900ce016200cc781081208f400c801b004216e43b6803f25224f2c3ee86cd0e8a02cc0168037007230fc64e831b010a45da01cd64d033e390c7c883870e5900de5fd964d16bd00b601f81eb0bf60d6cb1b806311f223ec94d8ef128a2082c0b980d92c7e01c49fd8103019e0192010c1eb0029006e00c8781081208f43ee8d6f0eda00fc06993cb016601cc00d8021184e353c1b8808122f100862dc876d25221ce43a282030d82304c2dc805b0eda17ec05592cb11f63bc40d280450eda124c01d401b81662d2c5ba806b17010066204823d00361e0420487dd00323e9c5f98fb30eda00fc06983e1279632d471d8f8d033e0e1c18d8e5c80331f743c08607004200b401f8037135626a400c8cb6806f10243c080d30c0e043c9b696132c5a05cc1c380df2c7e38b2016c60716422c7400c8fa8804310245da8bf5007e034cb098b5b070e2e4a00dc781081237243b6803f0fba4f2c02c80b300d9005e7428013000a00040048ee3081208f43f78d7303d6005401f803d002e006c1218eaa80372d7c01c8bda802f00f400b82431d51005e01e81eb169e49345d6401580ae2ed2009c001000a00240098017004200543ee802d00363a1cb1b8e9c805b2f1cb1b8bc48043005478687dd00bd005600a8d711b022de46bc8d870fba17146c483df00b64a64a638d7f0eaa16bc2b38d7c802f001400080131ae63b8c5e1801b1d31005600a80170fba027200bc015009a35e43ee8d89019a305200acd85002a3a6400b801b8bf607ac932884f1de2082c94d88f905ca570a00bc3dd272a2d4200ac01b1b09004e0028409000208f40048015002600fc5da80210f96005c016813c802f1f2c6e68d951b92005c17583028043008401b802d83d6015a009c0130f96013c029876d005a17ec16096372c9a56ac5af80950a2a159c651402d8f9600b2027c0130f96013c028876d00f601442dc87cb009e17ec03495c9259628245038a03140a2dec47d825900b63bc47088d91034a159c0aa838f1b1e10ac15c8d9280d31f2c027808b1696159c02d8c1e80a330840478d948027014402980690bf61f740098f4717f6245c45f81732c7e3e82009c76d03d602342b3807100262f443af8f3880e32d843af8ca480d31f747d98cb71e8a50e45fa8607117e02ec437405383d62ed402980578ebe0122029cf3d002632aa028cd6f009a1f745c38d9b1852071403880c6809b1f740274015800a1024000823d0012005401f8bb51d32372c45f80491f4900fe2e2876d031e24648f581dd2202049200ac009002a0dcc01f804d003500fe65680131d3100560028d728003005401f800103060424741402f8c0e245a000c0050002005401f805300a235c403487dd08120f3c3c08057036a16e42a5802f014a02a46ba81b5013e1e0402b95010b724a643aa84930f224f2c36087390e7e4a4c33383a70dea56f42ed92dd267102a63c0840906fa0de41b4833d075602a43aa878f253244cc6a740a98bc617843c88ce50e721bd485840a58a960f541be8d3906d2175c84894dd04e500be0da809f0f02015ca8084090146016436683e9059a0b2c3aa87610aca061c0c68275050a0a0c3338709296e03e4076830f005e4a4c25282db01ae1bd408a871b014a4a646de8dc3034e371a052c0c51ad6069c6b6409f80fe187c8fc40698fba35da02bc5b90ed256e2029c005007e000400a87dd1b06001402980691ae9014e2dc8d770836361c36692990eaa1e443b9858f06ee16bc6be40518fba01446b08057013e0294029809f9e1e31b40cd96131e19) (ReplayFast.packedGroup 6 0x392c1c8802d0166003c0628065003e531c1a885af013601a2007c5f90c2a06d43c0918700d6151c2d4925d001e453406580bd11f205cc2ad86cb01022e646d784910e721d1403a814d078213fc6d9400f8b8a06d43c0931b26fa4dc4adb81731b5e03e4a218db0801700c40d881f100de0134725802d01661714038807d001e02b400a818f123258a405391eb0eda078c05a808d010e02642ed85dd0ee6109423e934f00160154041857103e21e641c885f90c2a01841ff802b01761bd438d87cd12b22574778928311a64ccc10595a327be12bc022408381060f941bb40ada4ba23e497793a71d19003e2e281f1001e24648f592cd003e2f2c3af8f26801f07c42fc8615002a03042a3925d229a032c47c88fb11fa1d5c3ac81730ab64bbc0408ef12506232c0f193a70416568c093807517962a9c79280bf095e145c007847080fb06c411585f5007e4c9406080cc80e317140f885f90c2a03d43c09187002a151c2d4925d229a032c05e88f911f623f43aa87570eb205cc2ad86b30d960204778928311964ed4adb820b2b46049c03a80d9017e12bc08c8f7315e2003c23940678b8a06c407a878125224f2c1bd86cd2c2900c62fc80b30062019c0388001181e334499194ce80e302cc0198067806217e4a3a80570bf2013401894751acd00c601880670166014a033c0b3006200ce0268ebc806301bc3cc85f9005a018403e803307b6001c02e95a3006216c41c3952506ee23e43b992ef0b9a1f4436b85b12a4a23f49a888cb06ee1ddc3ba92990bf20174ad1867300022d9c4e489c719f60964a008234806317e400383db00021e645a480311806531c29f85a90b5e14540388c0a806701f40268c570b62549447c92ef274e019c6888bcb03e200cc065875f002a05ccb1f8f2680cf17e4030804d00ce01f40168c570b62549447d92830f02173467c85b1229a1d540f88033019600540b985b90ada58fc96680ae80fb01bc3cc85f9005a04b403e800107b6001c94c810100ba568c33980ad0b620e1ca92837711f21dd43bb92ef0fa21b5c4e489c7209902b600080311806531c1c085af17fa2ffc60386cd2b1500c6000898913164a642fc805d2b4619cc080806106b61e042e68c070b5e54941bb88f911fa16043ba877725de232c3e886d700b223bc288889b122a0e3401882b508e901f602687990bf2185401680b318ae16c48a695250eaa23e447d92ef25064e9cad18673015a34445538aa9006655540658f2b02e616e4b1f933900fa176c37c84af010215ec2a487cd0eba1c6c49a81ad0c961c7c79440ad809a019c62b804d19f21e040de8003015e09741a4837b016e02b204fc2e907a101be1748067872201341e8405d929203ec4a8404d8fd600b2025c5f9259600944bd40338b5200ca016c061005a3b8a023c061009900b6774802f005a011c20e8066805b00bc1df802d1d5100ce0bd80ca805b17e4016947507920efc3ca80470166106420e804b0186333c61281f10b624b2c06892bb019623e4019805c80971e042fc81bd26424c7c11384c306fa07a4844806f009609c492e88fb1de24a0cad1802519e2230c626408fa632008499b40678b8a02cc030806708321fba025c78121fa027c025402d808e02cc69b80011efe033c65d802d1bae06d404740cf816634dc0008f7f077e3dbc1e480cf1ced034e0598ebc811f023c20e9324818f06c42ff93191381011e02380c7077e3aa2044c1eb299e23ec77888c328a205cc03dd63f0091011e2fc80c70112011c74c93a712ba4ccc03d80d324ba09c203dc07b28ea333a03dd3a50b3a3092023c3c90bf23a649d383e512b2257477888a30d7e4a0c99995a30dee03540d8822d05c6462c069817304e216a4a3d939f0a0610ac258807b13ce27a4699962f008e136203dc6f703e201ec10680d905ea136473640d587ca03548ac8c0c81ab17e49d389592506568c4518ef107ca0f240f8859d00f6313417a94a281a31d543b68e6904e1022605980d11bae3a640fa808907c632ec9e9827101a7107401f40d1879202cc69b8e77167e2d0406781ab1975033e0f887990b624aec8a680cb1f3e1d5401940cd82e6032eaec9524818f02cc03087ee818b36349d28d10818733c49d28d5c818316a47de40bd8b8a1e443aa914c81770934a44892e817317e418340a991f602a205bc54b0b720da205ac24f04920d62056c0ad19f102ce3f087dd005d02c62dc930502a902be3cc81f10bf64b2c47c88fb11423bc494193bb29464efc3dd817301b21d5415e40ad83e24b2c47d8ef111863ad2054d2cb2a4a16bc64840a599d20f0c67b40839a222f2c795874d031e16ec99d8f268047020c01188c6813b0b5c086409586a20b32047c173031e51443858270811b16dc078408b85ae23ea043c5b7024502063cc81f1115d01f67bb93a71e4d01ee3cf839e80e70d4c8a3879080e3301c0028c0880db000467b406b9b6a000466640699b5e000466440678f0245cc0da810a801b3f7c006841280cb01947a88f2c80cb15cc1648d8c80c731dc9dc8c1a80c31fa43f6802e80bf000460095fd19e901767cf8dc11fee3d6a02dc3192b89016607f892880af000466040538002341a028c0011a09013e5d7800116cd00be0178d02809b3adc0008d00808b3b245d9850f1d9900f60ed81d50b4900ee6698cf88073)) (q (ReplayFast.packedGroup 6 0x7ac98e83d51d1a00360da92e48017001c02b800b000500262e281b506661e0494892e506f603cc36386cd0e720ea4ade81c88007001400380030bf200b40078001001233141f086a7253e040402e840f0eaa568c0068d0f25ee531c1c08d1f0b5e33640c78d1b0502529a006c00107c217144eb89d50eaa1e04948918727961acc3668d1f1a3633642d4925d12361d5c15a837711fa1b5c2c087771196054c2888474801300240074005800e000c0028001001a0294030840904760f0c05587950bf2015c1f0906f253e040402e81e903e6568ca4a82f905f600941d383b3075641dc8d891e5242a0d4406487490662476444784d300224b1c90f4011899e010a006c00300da0012004c409013d001600783bf19f2003c1e183bf1c96001400380090059002e1df80071acd00262fc800b259623ec77882d7001a02240048be0801b2dfc6d880dd040a05cc0bd807a80172d5c60d8063006e00243c087551de24f2c05440058f2a001c2fc802d00c2003c1e183bf1c9608ec00289db13ba331c6029481299e16c468888fb01721e0494187552b461bf40128d25074e03cc2999353037e06e414085e501de057a002c00700c2003c1df823b005a315c1e183bf1c964b2c47d82d71de21afc2fc92832b461bdc00580490096079c1d983b1049a225c75883bf0a6602241c7860d000a36bc2978db2801755e40058db0800f02cc0038053001a0efc00380d2801b001c00180b31d59001e003800d00220f0c973800119d200045b3805b19e9004600683c3000e0044b199631083e0a641d3807f045600042e285ff2c5e50bc12489c3137e274400c83810051004600680070f2a4b9c02f400d800601b4003c0070f2a17e400783c3077e392c00691eb0856004404b8cf8802324641df8eb0801b003c97383bf000e1db40168061002208fc0068d1116de30143bc85b12c1654941ea88fd24c64d44140844119b5003603083bf047e0f0c725876d0b72188c2fc800d2596012c47d83a707664a0c931801d2b460a0437b801b0365004600783bf19f2003c1df83c31c9600342d892cb11f623f416b88cb001e07ec1df80070eda152c311802d0166008452f8eb1000a189c306838f1d5e04cc759850b08a202c2006c3bf18ad001e0168007001a1fac00783c31c96004400a801280231fac67c87eb009e17e492e88fb2506568c37b8905105a3bc447c92ef0f2a16a405c87550786392c2e281b101ba08140b98b9900220f541d2837706b21dcc039401183621fac1e18e4b01ba08140b98b9900ea4b9c2e280610426050408185030a2e004418b80170ef21f3438d87470d9a1b2c70e40179e4a529c702400f805a1fac0018e9e801b001c3ca8003005a01843f5823f001a4b9c0078c0500262dbc68885b124ba531c05c88fd07aa1d549a89263091e0a0466d400f8786392c0078015976a0274024400f8786392c97387950bf201842a385a924ba02e447c88fb11fa24143aa87571de221ec9419351105a568c37d8025059e0e9c1d59263299606742d1828102062424953800f02f608140e680dd0b9a00d2007c795017217e430a8b571342268c6188c7701ba54f418b877901d6081417f81ed03de04fc474869b00f20102006c061047e17e46408ad315a23d3c68c83d117a608e40bd92cb05d21d5c5ea88f911f623f47a581d31de21afc94193510e1a230c10280172b4607a406c842b09b214742958f4d1e92008ca7080a0800f02cc00381b10b8a08aca178185009a297c0474007805a1fac67c802d00061fac00383c31c960034649804901164b2a006c3c31c96497447d82d71d6217e492e88fb2506568c37b86bf1de2315c005c17b002e08142158076800f17e46408f4f07a205ec96588fb1de21afc9418205002e568c25b842b01f23d2a001c0030166014c059804d1d7a000e005800300620134016800d000e17e4a3a8061047a003c01f85a900d50036026800b000e00c42fc800328ea00040168cc3274e2574999925d00d6063c48c809b199614fc2888cc8800f00c48c38781001617e4001947507b60004026806f0f3200b403089b9137601ac2d480070202017494c80bd24ba0ddcad185cd0eae1acc36688f911fa16043bb8cc9197e4bbc46582b50fa211cc23a86d709620162005c0310362000c1ed8001009a1e641c885f9005a0f44003810125321d54005800d001e15d42d485af0f9e25749998015031e246400f94a70075007e5b895cf1a5900560008d151a5e0e041308cde801f0f6c080800106ee531c3b98b6b017a0c6c3668cd6801b171400092910d9a00ea005c1b1016604b411580f5030a4c940c583510b8a50bc0d880010bfe4c64063809301220e0414483ff2471000e02685f90016000ca3a8cc6800700c40d8804d00de392c00589dd13b6000c3cc83910bf200b4059962f16de003c0068d11007214fca6385170a2a16a46918d25000a004a006c5c50f02461c00985a924ba453405e88fd0d661b3436588cb19b6348c3a280850a2e003423b847503ae156c22790570079003e4ed89dd2c5e2dbc2e281b1005a02cc01f8185285e4c94009818b06aa0d2c2d480671a2200e43bc94ab0a2e143c28a8d231a4e349418e85188017002c407804d00620184007823d007e01ac2d4925d019623e40b992ef26364e9c062400f8062002c407806f009a) (q (ReplayFast.packedGroup 3 0x40268eba800300b43f580470166000c0008052800702cc019800180060f0c1df80051c9600046744005800600143ca80070bf200b4005800d07c21a9c080805d2a7e0c54a4a85f907c20174ad186f7253e1d5400083bf00c20024007803f123208f466e80a3050222ea007c001001e2dac97b8bb4801f17e41f0805d2b461bdc94f87550002003c66f80a30d9a0a0404a83e8801f000497b891b1a26335c38d8533022100260048cfc801b00b4002800300160efc2fc800f001a344497b825100261bf448c8d24801b0efc3ca85f9230e003400983d50b52017405c95a30eaa1bdc37e80091a49003e3ca85f92772) (ReplayFast.packedGroup 1 0x119e6000c000802680071fac7428001800600041e5802e80071f8c000c00100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34141 : (runProg 6 (evenMask 217) (s34141,get4 s34141 0) p34141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h56 h64 h78 h87 h88 h92 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R Z6064 u92 92),(R u1 Z3 1)⟩,⟨(R Z665 u78 78),(R Z4204 u26 26),(R Z7328 u16 16),(R Z665 u78 78)⟩,⟨Z1621,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1621,Z1621⟩,⟨(R u45 Z2336 45),(R Z5351 u26 26),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z158,Z3547,(R Z6272 u16 16),Z158⟩,⟨Z960,(R (R Z4418 u23 23) u87 87),Z960,Z960⟩,⟨Z1879,Z5002,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R (R (R Z5515 u23 23) u26 26) u87 87),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3762,(R Z6480 u88 88),(R Z299 u78 78)⟩,⟨(R u94 Z1126 94),Z4596,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2048,(R (R (R Z5110 u23 23) u78 78) u87 87),Z2048,Z2048⟩,⟨(R Z2757 u56 56),(R Z5626 u26 26),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z484 u26 26),Z4042,(R Z6781 u88 88),(R Z484 u26 26)⟩,⟨Z1418,Z4775,Z1418,Z1418⟩,⟨(R u43 Z2222 43),(R Z5241 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z5795,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3382,(R Z6124 u88 88),(R u65 Z26 65)⟩,⟨Z772,Z4248,(R Z7371 u16 16),Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4931,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5378 u56 56),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z182,Z3589,Z6318,Z182⟩,⟨Z996,(R Z4468 u26 26),Z996,Z996⟩,⟨(R u109 Z1930 109),Z5030,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),(R (R Z5533 u23 23) u87 87),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3811,(R Z6552 u92 92),(R Z347 u87 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4675,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2081,(R Z5147 u78 78),Z2081,Z2081⟩,⟨(R (R Z2809 u23 23) u56 56),Z5661,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4081,Z6863,(R u43 Z521 43)⟩,⟨(R Z1491 u30 30),Z4808,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2239 107),Z5260,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3134 109),Z5837,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R Z6172 u16 16),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4308,(R (R Z7502 u88 88) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z4951,Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z5414 u56 56),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R Z6362 u92 92),(R u1 Z206 1)⟩,⟨Z1025,Z4505,Z1025,Z1025⟩,⟨Z1976,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1976,Z1976⟩,⟨(R u124 Z2659 124),(R (R Z5553 u23 23) u87 87),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3854,Z6634,(R Z375 u16 16)⟩,⟨Z1302,(R Z4720 u56 56),Z1302,Z1302⟩,⟨Z2100,Z5198,Z2100,Z2100⟩,⟨Z2878,Z5697,Z2878,Z2878⟩⟩,⟨⟨Z565,(R Z4128 u78 78),(R Z6961 u92 92),Z565⟩,⟨(R u94 Z1547 94),(R Z4833 u26 26),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5288 u56 56),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u128 Z3195 128),Z5960,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6226,(R u1 Z91 1)⟩,⟨Z922,(R (R Z4383 u23 23) u87 87),Z922,Z922⟩,⟨Z1837,(R (R (R Z4975 u23 23) u56 56) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z5449,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3708,Z6426,Z263⟩,⟨(R Z1090 u87 87),Z4535,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2006,(R Z5083 u78 78),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R (R Z5576 u23 23) u87 87),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3906,Z6692,(R Z404 u88 88)⟩,⟨Z1364,Z4750,Z1364,Z1364⟩,⟨Z2195,(R (R (R Z5222 u23 23) u26 26) u87 87),Z2195,Z2195⟩,⟨(R u124 Z2975 124),Z5738,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4166 u78 78),(R (R Z7295 u16 16) u88 88),(R Z614 u92 92)⟩,⟨Z1582,Z4860,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R (R Z5328 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6007,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z6078,(R u1 Z9 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4208,(R (R Z7336 u16 16) u88 88),(R (R Z694 u16 16) u30 30)⟩,⟨Z1625,(R Z4913 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z5357,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z162,Z3555,(R Z6280 u16 16),Z162⟩,⟨(R Z983 u87 87),(R Z4423 u26 26),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1886,Z5007,Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R (R (R Z5520 u23 23) u26 26) u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z3767,Z6502,Z315⟩,⟨(R u94 Z1130 94),Z4614,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2053,(R (R Z5120 u26 26) u78 78),Z2053,Z2053⟩,⟨Z2773,(R Z5638 u26 26),Z2773,Z2773⟩⟩,⟨⟨Z495,(R Z4049 u78 78),(R Z6796 u92 92),Z495⟩,⟨(R Z1434 u26 26),(R (R Z4785 u23 23) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2226 107),(R Z5246 u26 26),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3044 107),Z5806,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3395,Z6138,(R u65 Z30 65)⟩,⟨Z776,(R Z4262 u26 26),(R Z7401 u92 92),Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4936,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z5388,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3595,Z6328,Z187⟩,⟨Z1000,Z4475,Z1000,Z1000⟩,⟨Z1943,Z5041,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R (R Z5538 u23 23) u56 56) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3818,(R Z6562 u92 92),(R Z351 u87 87)⟩,⟨Z1267,Z4688,Z1267,Z1267⟩,⟨Z2086,(R Z5151 u78 78),Z2086,Z2086⟩,⟨Z2827,Z5665,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),Z4101,Z6872,(R u43 Z530 43)⟩,⟨(R u94 Z1496 94),(R (R (R Z4813 u23 23) u26 26) u87 87),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2243 43),(R Z5264 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),Z5856,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z6182,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4324,(R (R Z7568 u88 88) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z4958,Z1780,Z1780⟩,⟨(R u49 Z2502 49),(R (R Z5420 u23 23) u87 87),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,Z6374,(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),Z4509,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,(R Z5064 u78 78),Z1984,Z1984⟩,⟨(R u124 Z2669 124),(R (R Z5559 u23 23) u87 87),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z381,Z3873,Z6642,Z381⟩,⟨(R u94 Z1338 94),(R Z4733 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5202,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),Z5708,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z581,(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7054 u16 16),Z581⟩,⟨(R u94 Z1556 94),Z4838,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2300 45),Z5298,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u94 Z3204 94),Z5970,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R Z6240 u16 16),(R u65 Z115 65)⟩,⟨Z927,(R (R Z4396 u23 23) u87 87),Z927,Z927⟩,⟨Z1852,(R Z4982 u26 26),Z1852,Z1852⟩,⟨Z2522,Z5481,Z2522,Z2522⟩⟩,⟨⟨Z272,Z3716,Z6442,Z272⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨Z2018,(R (R (R Z5088 u23 23) u78 78) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R (R (R Z5582 u23 23) u56 56) u87 87),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3934,Z6714,(R u1 Z414 1)⟩,⟨Z1371,(R (R Z4755 u26 26) u78 78),Z1371,Z1371⟩,⟨Z2203,(R (R Z5226 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u124 Z2986 124),Z5745,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z618,(R (R Z4176 u56 56) u78 78),(R Z7303 u16 16),Z618⟩,⟨Z1591,(R Z4879 u56 56),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R (R Z5332 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6014,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z6096,(R u1 Z18 1)⟩,⟨Z724,Z4220,(R (R Z7340 u16 16) u88 88),Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z4921,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z5363,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z167,Z3561,Z6296,Z167⟩,⟨(R Z988 u87 87),(R Z4440 u26 26),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1890,Z5012,Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R (R Z5524 u23 23) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3774,Z6518,(R Z324 u23 23)⟩,⟨(R u94 Z1141 94),Z4624,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2060,(R Z5128 u78 78),Z2060,Z2060⟩,⟨Z2782,(R (R Z5648 u26 26) u56 56),Z2782,Z2782⟩⟩,⟨⟨Z505,Z4055,(R (R Z6819 u88 88) u92 92),Z505⟩,⟨Z1466,Z4791,Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z5250,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z5816,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z6148,Z35⟩,⟨Z811,Z4280,Z7419,Z811⟩,⟨Z1745,Z4942,Z1745,Z1745⟩,⟨(R u128 Z2480 128),Z5396,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z191,Z3614,Z6336,Z191⟩,⟨Z1004,Z4482,Z1004,Z1004⟩,⟨Z1955,Z5046,Z1955,Z1955⟩,⟨Z2626,(R (R Z5543 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨Z356,Z3830,Z6610,Z356⟩,⟨(R Z1279 u26 26),Z4701,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2090,(R Z5166 u78 78),Z2090,Z2090⟩,⟨(R Z2839 u87 87),Z5678,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4107 u56 56),(R Z6924 u16 16),(R u107 Z545 107)⟩,⟨(R u94 Z1500 94),(R (R Z4817 u23 23) u87 87),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2249 43),Z5269,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z5865 u56 56),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R Z6194 u92 92),(R u65 Z67 65)⟩,⟨Z883,(R (R (R Z4370 u23 23) u26 26) u87 87),(R Z7667 u88 88),Z883⟩,⟨(R u43 Z1789 43),(R (R (R Z4966 u23 23) u26 26) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R (R Z5426 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z6394,(R u65 Z233 65)⟩,⟨(R Z1063 u23 23),Z4513,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1988,(R Z5072 u78 78),Z1988,Z1988⟩,⟨(R u124 Z2674 124),(R (R Z5564 u23 23) u87 87),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z390,Z3878,Z6658,Z390⟩,⟨(R u94 Z1350 94),(R Z4738 u26 26),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5207,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z5716,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4142 u78 78),(R Z7060 u16 16),(R Z590 u16 16)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z4848,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2310 45),Z5305,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R Z5982 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R Z6250 u16 16),(R u65 Z127 65)⟩,⟨Z932,(R (R Z4402 u23 23) u87 87),Z932,Z932⟩,⟨Z1859,(R Z4989 u26 26),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z5495 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3735,(R (R Z6456 u88 88) u92 92),Z283⟩,⟨Z1101,Z4557,Z1101,Z1101⟩,⟨Z2029,(R (R Z5098 u56 56) u78 78),Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z5588 u26 26),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,(R (R Z3995 u23 23) u87 87),(R Z6748 u16 16),Z455⟩,⟨Z1397,(R Z4759 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2210 43),(R (R Z5230 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2997,Z5752,Z2997,Z2997⟩⟩,⟨⟨(R u45 Z628 45),Z4190,(R Z7315 u16 16),(R u45 Z628 45)⟩,⟨Z1604,Z4888,Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R (R (R Z5336 u23 23) u56 56) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z6032,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z6110,(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4232,(R (R Z7354 u16 16) u92 92),(R Z749 u16 16)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z4926,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5371,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3581,Z6306,Z176⟩,⟨Z992,(R Z4461 u26 26),Z992,Z992⟩,⟨Z1913,Z5024,Z1913,Z1913⟩,⟨(R u49 Z2579 49),(R (R (R Z5528 u23 23) u56 56) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,Z3797,(R Z6540 u92 92),Z333⟩,⟨Z1215,Z4646,Z1215,Z1215⟩,⟨Z2076,(R Z5138 u78 78),Z2076,Z2076⟩,⟨Z2786,Z5654,Z2786,Z2786⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4066 u23 23) u87 87),Z6833,(R Z510 u78 78)⟩,⟨(R Z1487 u30 30),(R (R Z4799 u23 23) u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2235 107),Z5256,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3115 45),Z5830,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z6156,(R u1 Z39 1)⟩,⟨(R Z825 u78 78),Z4296,(R Z7445 u92 92),(R Z825 u78 78)⟩,⟨Z1756,Z4946,Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z5408 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,Z6350,(R u1 Z195 1)⟩,⟨Z1008,Z4493,Z1008,Z1008⟩,⟨Z1964,(R Z5052 u56 56),Z1964,Z1964⟩,⟨(R Z2651 u56 56),(R (R (R Z5547 u23 23) u56 56) u87 87),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z365,Z3845,Z6618,Z365⟩,⟨Z1287,Z4706,Z1287,Z1287⟩,⟨Z2096,(R (R Z5194 u23 23) u87 87),Z2096,Z2096⟩,⟨(R u128 Z2871 128),Z5686,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4121 u78 78),(R Z6934 u88 88),(R u107 Z554 107)⟩,⟨Z1506,(R (R (R Z4822 u23 23) u56 56) u87 87),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5279,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),Z5903,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z6214,(R u65 Z71 65)⟩,⟨(R Z907 u26 26),(R (R Z4375 u23 23) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z4970 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),(R Z5433 u26 26),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3677,(R Z6410 u92 92),Z247⟩,⟨Z1076,Z4530,Z1076,Z1076⟩,⟨Z1992,(R Z5077 u78 78),Z1992,Z1992⟩,⟨(R u49 Z2687 49),(R (R Z5571 u23 23) u87 87),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3882,Z6676,(R Z400 u88 88)⟩,⟨(R Z1357 u92 92),Z4743,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2174,Z5216,Z2174,Z2174⟩,⟨Z2963,Z5724,Z2963,Z2963⟩⟩,⟨⟨Z606,(R Z4148 u78 78),(R Z7180 u16 16),Z606⟩,⟨Z1575,(R Z4855 u56 56),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z5312,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z5992 u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨Z147,Z3525,(R Z6264 u16 16),Z147⟩,⟨Z956,(R (R (R Z4407 u23 23) u56 56) u87 87),Z956,Z956⟩,⟨Z1866,Z4996,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R (R (R Z5509 u23 23) u26 26) u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3758,(R Z6470 u88 88),(R Z294 u78 78)⟩,⟨Z1108,(R Z4576 u56 56),Z1108,Z1108⟩,⟨Z2041,(R (R (R Z5105 u23 23) u78 78) u87 87),Z2041,Z2041⟩,⟨Z2742,(R Z5597 u26 26),Z2742,Z2742⟩⟩,⟨⟨Z466,Z4003,(R (R Z6769 u16 16) u92 92),Z466⟩,⟨(R Z1409 u92 92),(R Z4771 u26 26),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5235 u26 26),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3018 43),(R Z5775 u56 56),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4198 u23 23) u87 87),(R (R Z7322 u16 16) u92 92),(R u109 Z659 109)⟩,⟨Z1614,(R Z4900 u56 56),Z1614,Z1614⟩,⟨(R u45 Z2332 45),(R Z5345 u26 26),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,Z6044,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z6070,(R u1 Z4 1)⟩,⟨Z676,Z4205,(R Z7330 u16 16),Z676⟩,⟨(R Z1622 u87 87),(R Z4909 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2337 45),Z5352,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z159,Z3550,(R Z6274 u16 16),Z159⟩,⟨Z970,(R (R Z4420 u23 23) u87 87),Z970,Z970⟩,⟨Z1882,Z5003,Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R (R (R Z5516 u23 23) u26 26) u87 87),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3763,(R Z6484 u88 88),Z300⟩,⟨Z1127,Z4600,Z1127,Z1127⟩,⟨Z2049,(R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87),Z2049,Z2049⟩,⟨Z2764,(R Z5627 u26 26),Z2764,Z2764⟩⟩,⟨⟨(R Z485 u26 26),Z4044,Z6787,(R Z485 u26 26)⟩,⟨Z1419,Z4779,Z1419,Z1419⟩,⟨(R u43 Z2223 43),(R Z5242 u26 26),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z5796,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3384,Z6126,(R u65 Z27 65)⟩,⟨Z773,Z4252,(R Z7372 u16 16),Z773⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4932,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5380,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z184,Z3591,Z6320,Z184⟩,⟨Z997,Z4469,Z997,Z997⟩,⟨(R u109 Z1931 109),Z5034,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R (R Z5534 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z3813,(R Z6554 u92 92),Z348⟩,⟨(R (R Z1225 u23 23) u56 56),Z4676,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2082,(R Z5148 u78 78),Z2082,Z2082⟩,⟨Z2816,Z5662,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z4083,Z6869,(R u43 Z522 43)⟩,⟨Z1492,(R Z4809 u56 56),Z1492,Z1492⟩,⟨(R u107 Z2240 107),Z5261,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),(R Z5849 u56 56),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z6174,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4310,(R Z7507 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R (R Z4952 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2497 49),Z5417,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R Z6364 u92 92),(R u1 Z213 1)⟩,⟨Z1031,Z4506,Z1031,Z1031⟩,⟨Z1979,(R Z5061 u78 78),Z1979,Z1979⟩,⟨Z2661,(R (R Z5554 u23 23) u87 87),Z2661,Z2661⟩⟩,⟨⟨(R Z377 u16 16),Z3861,Z6636,(R Z377 u16 16)⟩,⟨Z1304,Z4729,Z1304,Z1304⟩,⟨Z2101,Z5199,Z2101,Z2101⟩,⟨(R u128 Z2880 128),Z5700,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z568,(R Z4130 u78 78),Z6967,Z568⟩,⟨(R u94 Z1550 94),(R (R Z4834 u26 26) u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u107 Z2277 107),Z5290,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z5962,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R Z6234 u16 16),(R u1 Z99 1)⟩,⟨Z923,(R (R Z4384 u23 23) u87 87),Z923,Z923⟩,⟨Z1841,(R (R Z4977 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2517 113),Z5453,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3710,Z6430,Z267⟩,⟨(R Z1091 u87 87),Z4536,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2012,(R (R Z5084 u56 56) u78 78),Z2012,Z2012⟩,⟨(R u113 Z2708 113),(R (R (R Z5577 u23 23) u56 56) u87 87),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3910,Z6694,(R Z405 u88 88)⟩,⟨Z1365,(R Z4752 u78 78),Z1365,Z1365⟩,⟨Z2200,(R (R Z5223 u23 23) u87 87),Z2200,Z2200⟩,⟨(R u124 Z2976 124),(R Z5739 u56 56),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4168 u78 78),(R (R Z7297 u16 16) u92 92),(R Z615 u92 92)⟩,⟨Z1584,(R Z4872 u56 56),Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R (R Z5329 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6008,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z6080,(R u1 Z12 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4209,(R (R Z7337 u16 16) u88 88),(R (R Z695 u16 16) u30 30)⟩,⟨Z1630,(R Z4915 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2357 109),Z5358,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3557,(R Z6282 u16 16),Z164⟩,⟨(R Z984 u87 87),(R Z4424 u26 26),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1887,(R Z5008 u56 56),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R Z5521 u23 23) u87 87),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,Z3769,Z6506,Z318⟩,⟨(R u94 Z1138 94),Z4616,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2054,(R (R (R Z5123 u26 26) u56 56) u78 78),Z2054,Z2054⟩,⟨Z2774,(R (R Z5639 u26 26) u56 56),Z2774,Z2774⟩⟩,⟨⟨Z499,(R Z4051 u78 78),Z6800,Z499⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4786 u26 26),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2227 107),Z5247,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),(R Z5807 u56 56),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3397,Z6140,(R u65 Z31 65)⟩,⟨Z808,(R Z4263 u26 26),Z7406,Z808⟩,⟨Z1731,(R (R Z4938 u23 23) u87 87),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z5391,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3596,Z6330,Z188⟩,⟨Z1001,Z4476,Z1001,Z1001⟩,⟨Z1947,Z5042,Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R (R Z5540 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3820,Z6602,(R Z352 u87 87)⟩,⟨(R Z1275 u26 26),Z4690,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2087,(R Z5156 u78 78),Z2087,Z2087⟩,⟨Z2830,Z5666,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),Z4103,(R Z6917 u16 16),(R u43 Z531 43)⟩,⟨(R u94 Z1497 94),(R (R Z4814 u23 23) u87 87),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2244 43),Z5266,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R Z5858 u56 56),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R Z6186 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4352,(R Z7574 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z4960,Z1781,Z1781⟩,⟨(R u49 Z2505 49),(R (R Z5421 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,Z6382,(R u65 Z227 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4510,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1985,(R Z5065 u78 78),Z1985,Z1985⟩,⟨(R u124 Z2671 124),(R (R Z5560 u23 23) u87 87),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z383,Z3874,Z6644,Z383⟩,⟨(R u94 Z1339 94),Z4734,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5203,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2911 49),Z5709,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7055 u16 16),(R Z586 u16 16)⟩,⟨(R u94 Z1558 94),Z4839,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2301 45),(R Z5299 u56 56),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z5972,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R Z6242 u16 16),(R u65 Z117 65)⟩,⟨Z928,(R (R Z4397 u23 23) u87 87),Z928,Z928⟩,⟨Z1853,(R Z4985 u26 26),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z5482,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z273,Z3721,(R Z6450 u88 88),Z273⟩,⟨Z1096,Z4549,Z1096,Z1096⟩,⟨Z2020,(R (R Z5089 u26 26) u78 78),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R (R (R Z5583 u23 23) u56 56) u87 87),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3976,Z6725,(R u65 Z434 65)⟩,⟨Z1372,(R Z4756 u78 78),Z1372,Z1372⟩,⟨Z2204,(R (R Z5227 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u124 Z2987 124),Z5746,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4184 u78 78),(R Z7307 u16 16),(R u45 Z622 45)⟩,⟨(R Z1598 u23 23),Z4881,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2324 109),(R (R Z5333 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6016,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z6102,(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4224,(R (R Z7341 u16 16) u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z4923 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2381 u78 78),Z5365,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z172,Z3572,Z6298,Z172⟩,⟨Z989,(R Z4449 u26 26),Z989,Z989⟩,⟨(R u45 Z1892 45),Z5015,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R (R Z5525 u23 23) u87 87),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3793,Z6522,Z328⟩,⟨(R Z1144 u88 88),Z4632,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2062,(R Z5130 u78 78),Z2062,Z2062⟩,⟨Z2783,(R (R Z5649 u26 26) u56 56),Z2783,Z2783⟩⟩,⟨⟨(R Z506 u78 78),Z4056,(R Z6822 u88 88),(R Z506 u78 78)⟩,⟨Z1477,Z4794,Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z5251,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R Z5819 u56 56),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z6150,(R u1 Z36 1)⟩,⟨Z812,Z4284,(R (R Z7424 u88 88) u92 92),Z812⟩,⟨Z1746,Z4943,Z1746,Z1746⟩,⟨(R u128 Z2481 128),Z5403,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z192,Z3615,Z6338,Z192⟩,⟨Z1005,Z4484,Z1005,Z1005⟩,⟨Z1956,(R Z5047 u56 56),Z1956,Z1956⟩,⟨Z2628,(R (R Z5544 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨Z359,Z3837,Z6612,Z359⟩,⟨Z1281,Z4702,Z1281,Z1281⟩,⟨Z2091,(R (R Z5168 u56 56) u78 78),Z2091,Z2091⟩,⟨Z2867,Z5679,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z547 107),(R Z4108 u56 56),(R Z6926 u16 16),(R u107 Z547 107)⟩,⟨(R u94 Z1501 94),(R (R Z4818 u23 23) u87 87),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2251 43),Z5270,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3153,Z5868,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z6202,(R u65 Z68 65)⟩,⟨(R Z904 u26 26),(R (R (R Z4372 u23 23) u26 26) u87 87),(R Z7748 u92 92),(R Z904 u26 26)⟩,⟨(R u43 Z1792 43),(R (R Z4967 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),(R (R (R Z5427 u23 23) u56 56) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,(R Z6402 u88 88),(R u65 Z237 65)⟩,⟨(R Z1064 u23 23),Z4515,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1989,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1989,Z1989⟩,⟨Z2677,(R (R Z5565 u23 23) u87 87),Z2677,Z2677⟩⟩,⟨⟨Z392,Z3879,Z6660,Z392⟩,⟨(R u94 Z1351 94),Z4739,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2155,(R (R Z5208 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2942,Z5720,Z2942,Z2942⟩⟩,⟨⟨(R Z591 u16 16),(R Z4144 u78 78),(R Z7175 u16 16),(R Z591 u16 16)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z4849,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u45 Z2311 45),Z5306,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),(R Z5984 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R (R Z6254 u16 16) u92 92),(R u65 Z130 65)⟩,⟨Z933,(R (R Z4404 u23 23) u87 87),Z933,Z933⟩,⟨Z1861,(R Z4990 u26 26),Z1861,Z1861⟩,⟨(R u49 Z2527 49),Z5498,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3739,(R Z6464 u88 88),Z285⟩,⟨Z1102,Z4560,Z1102,Z1102⟩,⟨Z2032,(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z5590 u26 26),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,(R (R Z3996 u23 23) u87 87),Z6758,Z459⟩,⟨Z1404,(R (R Z4764 u56 56) u78 78),Z1404,Z1404⟩,⟨(R u43 Z2212 43),(R (R (R Z5231 u23 23) u56 56) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z5753,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z631 45),Z4192,(R Z7317 u16 16),(R u45 Z631 45)⟩,⟨Z1608,Z4896,Z1608,Z1608⟩,⟨Z2329,(R (R Z5338 u23 23) u87 87),Z2329,Z2329⟩,⟨Z3318,Z6034,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z6112,(R u65 Z23 65)⟩,⟨Z752,Z4236,(R (R Z7356 u16 16) u92 92),Z752⟩,⟨(R u128 Z1661 128),Z4927,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5372,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3582,Z6308,Z178⟩,⟨Z993,(R Z4462 u26 26),Z993,Z993⟩,⟨(R u109 Z1918 109),(R Z5025 u56 56),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2587 49),(R (R Z5530 u23 23) u87 87),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z335,Z3799,(R Z6542 u92 92),Z335⟩,⟨Z1218,Z4648,Z1218,Z1218⟩,⟨Z2077,(R Z5139 u78 78),Z2077,Z2077⟩,⟨Z2787,Z5655,Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4067 u23 23) u87 87),(R Z6842 u92 92),(R Z511 u78 78)⟩,⟨(R Z1488 u30 30),Z4801,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2236 107),Z5257,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3117 45),Z5831,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z6158,(R u1 Z40 1)⟩,⟨(R Z826 u78 78),(R Z4298 u56 56),(R Z7448 u92 92),(R Z826 u78 78)⟩,⟨Z1768,Z4947,Z1768,Z1768⟩,⟨(R u49 Z2492 49),Z5410,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3620,(R Z6354 u88 88),(R u1 Z199 1)⟩,⟨Z1009,Z4494,Z1009,Z1009⟩,⟨Z1965,(R Z5053 u56 56),Z1965,Z1965⟩,⟨(R Z2652 u60 60),(R (R Z5549 u23 23) u87 87),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z369,Z3847,Z6620,Z369⟩,⟨Z1292,Z4708,Z1292,Z1292⟩,⟨Z2097,(R Z5195 u26 26),Z2097,Z2097⟩,⟨Z2872,Z5692,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R Z4123 u78 78),(R Z6936 u92 92),(R u107 Z556 107)⟩,⟨Z1507,(R (R Z4824 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z5280,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z5943,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3489,Z6218,Z87⟩,⟨(R Z908 u26 26),(R (R Z4376 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z4971 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),(R Z5435 u26 26),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3680,Z6418,Z258⟩,⟨Z1077,Z4532,Z1077,Z1077⟩,⟨Z1993,(R Z5078 u78 78),Z1993,Z1993⟩,⟨(R u49 Z2688 49),(R (R Z5572 u23 23) u87 87),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z401,Z3883,Z6678,Z401⟩,⟨Z1360,Z4746,Z1360,Z1360⟩,⟨Z2175,Z5217,Z2175,Z2175⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z5728 u56 56),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z609,(R Z4150 u78 78),(R Z7182 u16 16),Z609⟩,⟨Z1576,Z4857,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R (R Z5313 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3292 128),Z6000,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z149,Z3528,(R Z6266 u16 16),Z149⟩,⟨(R Z957 u23 23),(R (R (R Z4408 u23 23) u56 56) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1875,Z4997,Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R (R (R Z5510 u23 23) u26 26) u87 87),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z6472 u88 88),(R Z295 u78 78)⟩,⟨Z1111,Z4584,Z1111,Z1111⟩,⟨Z2043,(R (R (R Z5106 u23 23) u78 78) u87 87),Z2043,Z2043⟩,⟨Z2743,(R Z5607 u26 26),Z2743,Z2743⟩⟩,⟨⟨Z472,Z4004,(R Z6773 u16 16),Z472⟩,⟨(R Z1410 u92 92),Z4772,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2217 43),(R Z5236 u26 26),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z5777,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4200 u23 23) u87 87),(R Z7325 u16 16),(R u109 Z660 109)⟩,⟨Z1617,Z4903,Z1617,Z1617⟩,⟨(R u45 Z2333 45),(R Z5346 u26 26),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3322,Z6050,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z6072,(R u1 Z5 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4206,(R (R Z7332 u16 16) u88 88),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1623 u87 87),(R Z4911 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2338 45),Z5353,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z160,Z3551,(R Z6276 u16 16),Z160⟩,⟨Z971,(R Z4421 u26 26),Z971,Z971⟩,⟨Z1884,Z5004,Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R (R (R (R Z5517 u23 23) u26 26) u56 56) u87 87),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z307,Z3764,(R Z6488 u88 88),Z307⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨Z2050,(R (R (R Z5113 u23 23) u78 78) u87 87),Z2050,Z2050⟩,⟨Z2770,(R Z5630 u26 26),Z2770,Z2770⟩⟩,⟨⟨Z488,Z4046,Z6788,Z488⟩,⟨Z1421,(R Z4780 u56 56),Z1421,Z1421⟩,⟨(R u43 Z2224 43),(R (R Z5243 u26 26) u56 56),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),Z5797,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R Z6130 u92 92),(R u65 Z28 65)⟩,⟨Z774,(R (R Z4257 u23 23) u87 87),(R Z7374 u16 16),Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4933 u56 56),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z5381,Z2435,Z2435⟩⟩,⟨⟨Z185,Z3593,Z6322,Z185⟩,⟨Z998,Z4470,Z998,Z998⟩,⟨(R u109 Z1936 109),Z5035,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2603 113),(R (R Z5536 u23 23) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3816,(R Z6556 u92 92),(R Z349 u87 87)⟩,⟨(R Z1227 u56 56),(R Z4680 u56 56),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2084,(R Z5149 u78 78),Z2084,Z2084⟩,⟨Z2819,Z5663,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z525 43),Z4084,Z6870,(R u43 Z525 43)⟩,⟨(R u94 Z1493 94),Z4811,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2241 107),Z5262,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3139 109),(R Z5853 u56 56),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z6176,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4312,(R Z7523 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z4953 u26 26),Z1778,Z1778⟩,⟨(R u49 Z2499 49),(R (R (R Z5418 u23 23) u26 26) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,Z6370,(R u65 Z221 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4507,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1981,(R Z5062 u78 78),Z1981,Z1981⟩,⟨(R u124 Z2663 124),(R (R (R Z5555 u23 23) u56 56) u87 87),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,Z6638,(R Z378 u16 16)⟩,⟨Z1305,Z4731,Z1305,Z1305⟩,⟨Z2102,Z5200,Z2102,Z2102⟩,⟨(R u128 Z2883 128),Z5701,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z573,(R Z4132 u78 78),(R (R Z6972 u88 88) u92 92),Z573⟩,⟨(R u94 Z1552 94),(R Z4836 u26 26),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5291,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z5966 u16 16),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R Z6236 u16 16),(R u1 Z100 1)⟩,⟨Z924,(R (R Z4388 u23 23) u87 87),Z924,Z924⟩,⟨Z1849,(R (R Z4978 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z5456,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z268,Z3712,Z6434,Z268⟩,⟨Z1093,(R Z4537 u56 56),Z1093,Z1093⟩,⟨Z2015,(R Z5086 u78 78),Z2015,Z2015⟩,⟨(R u113 Z2712 113),(R (R Z5579 u23 23) u87 87),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z406,(R (R Z3918 u23 23) u87 87),Z6696,Z406⟩,⟨Z1366,(R Z4753 u78 78),Z1366,Z1366⟩,⟨Z2201,(R (R Z5224 u23 23) u87 87),Z2201,Z2201⟩,⟨Z2979,Z5741,Z2979,Z2979⟩⟩,⟨⟨(R Z616 u92 92),(R Z4172 u78 78),(R Z7299 u16 16),(R Z616 u92 92)⟩,⟨Z1585,Z4875,Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R (R Z5330 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6010,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,Z6084,(R u1 Z14 1)⟩,⟨(R Z696 u30 30),Z4211,(R (R Z7338 u16 16) u88 88),(R Z696 u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z4917 u56 56) u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z5361,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z165,Z3559,(R Z6284 u16 16),Z165⟩,⟨(R Z985 u87 87),(R Z4426 u26 26),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1888,Z5010,Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R (R Z5522 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3771,Z6510,(R Z321 u23 23)⟩,⟨(R u94 Z1139 94),Z4618,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2056,(R (R Z5126 u26 26) u78 78),Z2056,Z2056⟩,⟨Z2776,(R Z5645 u26 26),Z2776,Z2776⟩⟩,⟨⟨Z500,(R Z4052 u78 78),Z6801,Z500⟩,⟨(R (R Z1437 u26 26) u60 60),Z4788,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2228 107),Z5248,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z5809,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,Z6142,(R u65 Z32 65)⟩,⟨Z809,Z4266,(R Z7411 u88 88),Z809⟩,⟨Z1742,(R Z4939 u26 26),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z5392,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3606,Z6332,Z189⟩,⟨Z1002,Z4478,Z1002,Z1002⟩,⟨Z1949,(R Z5043 u56 56),Z1949,Z1949⟩,⟨(R u113 Z2614 113),(R (R Z5541 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3823,Z6606,Z353⟩,⟨(R Z1276 u26 26),Z4692,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2088,(R Z5157 u78 78),Z2088,Z2088⟩,⟨(R Z2835 u87 87),Z5671,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z532 43),Z4104,(R Z6919 u16 16),(R u43 Z532 43)⟩,⟨(R u94 Z1498 94),(R (R Z4815 u23 23) u87 87),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2246 43),Z5267,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),(R Z5859 u56 56),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z6188 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4356 u56 56),(R (R Z7644 u88 88) u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z4962 u56 56),Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R (R Z5423 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3656,Z6386,(R u65 Z231 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4511,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,(R Z5067 u78 78),Z1986,Z1986⟩,⟨(R u124 Z2672 124),(R (R Z5561 u23 23) u87 87),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z384,Z3875,Z6648,Z384⟩,⟨(R u94 Z1340 94),Z4736,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5204 u56 56),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2916,Z5710,Z2916,Z2916⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4139 u26 26) u78 78),(R (R Z7056 u16 16) u88 88),(R Z587 u16 16)⟩,⟨(R u94 Z1563 94),Z4844,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2307 45),Z5301,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),Z5974,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z6244 u16 16),(R u65 Z118 65)⟩,⟨Z930,(R (R Z4399 u23 23) u87 87),Z930,Z930⟩,⟨Z1856,(R Z4986 u26 26),Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R Z5484 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z3724,(R Z6452 u88 88),Z276⟩,⟨Z1098,Z4551,Z1098,Z1098⟩,⟨Z2021,(R Z5090 u78 78),Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R (R Z5586 u23 23) u87 87),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3980 u78 78),(R Z6732 u16 16),(R u65 Z437 65)⟩,⟨Z1383,(R Z4757 u78 78),Z1383,Z1383⟩,⟨Z2205,(R (R Z5228 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u124 Z2988 124),(R Z5748 u56 56),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4188 u78 78),(R (R Z7308 u16 16) u88 88),(R u45 Z625 45)⟩,⟨Z1599,Z4882,Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R (R Z5334 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6018,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z6106 u16 16),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4229,(R Z7345 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z4924 u26 26),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5368,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z173,Z3575,Z6300,Z173⟩,⟨Z990,(R Z4451 u26 26),Z990,Z990⟩,⟨(R u45 Z1904 45),(R Z5017 u56 56),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2576 49),(R (R Z5526 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z330,Z3794,Z6526,Z330⟩,⟨Z1212,(R Z4636 u56 56),Z1212,Z1212⟩,⟨Z2064,(R Z5132 u78 78),Z2064,Z2064⟩,⟨Z2784,(R Z5652 u26 26),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u78 78),Z4059,(R Z6823 u88 88),(R Z507 u78 78)⟩,⟨Z1483,Z4797,Z1483,Z1483⟩,⟨(R u107 Z2233 107),Z5252,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),Z5822,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,Z6152,(R u1 Z37 1)⟩,⟨Z821,Z4290,(R Z7429 u88 88),Z821⟩,⟨Z1754,Z4944,Z1754,Z1754⟩,⟨Z2483,(R Z5404 u56 56),Z2483,Z2483⟩⟩,⟨⟨Z193,Z3616,Z6342,Z193⟩,⟨Z1006,Z4490,Z1006,Z1006⟩,⟨Z1959,Z5049,Z1959,Z1959⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5545 u23 23) u87 87),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z360,Z3842,Z6614,Z360⟩,⟨Z1284,Z4703,Z1284,Z1284⟩,⟨Z2093,(R (R Z5179 u56 56) u78 78),Z2093,Z2093⟩,⟨(R u128 Z2868 128),Z5682,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4116,(R Z6928 u16 16),(R u107 Z548 107)⟩,⟨Z1503,(R (R Z4820 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z5271,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3158,(R Z5871 u56 56),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z6206,(R u65 Z69 65)⟩,⟨(R Z905 u26 26),(R (R Z4373 u23 23) u87 87),Z7819,(R Z905 u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z4968 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R (R Z5429 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R Z6404 u88 88),(R u65 Z239 65)⟩,⟨(R Z1065 u23 23),Z4516,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1990,(R (R Z5075 u26 26) u78 78),Z1990,Z1990⟩,⟨Z2681,(R (R Z5566 u23 23) u87 87),Z2681,Z2681⟩⟩,⟨⟨Z394,Z3880,Z6662,Z394⟩,⟨(R u94 Z1352 94),Z4740,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2171,Z5210,Z2171,Z2171⟩,⟨Z2946,(R Z5721 u56 56),Z2946,Z2946⟩⟩,⟨⟨Z596,(R Z4145 u78 78),(R (R Z7176 u16 16) u88 88),Z596⟩,⟨Z1572,Z4851,Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z5308 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3246 128),Z5986,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z141,Z3522,(R (R Z6256 u16 16) u92 92),Z141⟩,⟨Z934,(R (R (R Z4405 u23 23) u56 56) u87 87),Z934,Z934⟩,⟨Z1862,Z4991,Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z5502,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3741,(R Z6466 u88 88),Z286⟩,⟨Z1105,Z4568,Z1105,Z1105⟩,⟨Z2035,(R (R (R Z5103 u23 23) u78 78) u87 87),Z2035,Z2035⟩,⟨Z2731,(R Z5593 u26 26),Z2731,Z2731⟩⟩,⟨⟨Z460,Z4001,(R Z6766 u16 16),Z460⟩,⟨(R Z1407 u92 92),Z4768,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z5233 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),Z5755,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4193,(R (R Z7320 u16 16) u88 88),(R u45 Z634 45)⟩,⟨Z1610,Z4897,Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R Z5339 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z6036,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z6114,(R u65 Z24 65)⟩,⟨Z758,(R Z4240 u56 56),(R (R Z7357 u16 16) u92 92),Z758⟩,⟨(R u128 (R u94 Z1667 94) 128),Z4928,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5373,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z179,Z3583,(R Z6310 u92 92),Z179⟩,⟨Z994,(R Z4463 u26 26),Z994,Z994⟩,⟨(R u109 Z1924 109),Z5027,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R (R Z5531 u23 23) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z3800,(R Z6546 u92 92),Z341⟩,⟨(R Z1222 u23 23),Z4673,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2078,(R Z5140 u78 78),Z2078,Z2078⟩,⟨Z2801,Z5656,Z2801,Z2801⟩⟩,⟨⟨Z512,(R (R Z4068 u23 23) u87 87),(R Z6843 u92 92),Z512⟩,⟨(R Z1489 u30 30),Z4802,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2237 107),Z5258,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3119 45),(R Z5833 u56 56),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z6162,(R u1 Z41 1)⟩,⟨(R Z827 u78 78),(R Z4300 u56 56),Z7468,(R Z827 u78 78)⟩,⟨Z1771,(R Z4948 u56 56),Z1771,Z1771⟩,⟨(R u49 Z2493 49),Z5411,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3632,(R Z6356 u88 88),(R u1 Z200 1)⟩,⟨Z1018,Z4495,Z1018,Z1018⟩,⟨Z1968,Z5056,Z1968,Z1968⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z5550 u23 23) u87 87),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z372,Z3848,Z6630,Z372⟩,⟨Z1293,(R Z4716 u56 56),Z1293,Z1293⟩,⟨Z2098,Z5196,Z2098,Z2098⟩,⟨(R u128 Z2874 128),Z5693,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4124 u78 78),Z6942,(R u107 Z557 107)⟩,⟨Z1518,(R (R Z4825 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5283,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z3184 u30 30) u64 64),Z5956,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z6220,Z88⟩,⟨Z920,(R (R Z4380 u23 23) u87 87),Z920,Z920⟩,⟨(R u107 Z1828 107),(R (R Z4973 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z5437 u26 26),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3684,Z6420,Z261⟩,⟨Z1078,Z4533,Z1078,Z1078⟩,⟨Z1994,(R Z5080 u78 78),Z1994,Z1994⟩,⟨(R u49 Z2693 49),(R (R (R Z5573 u23 23) u56 56) u87 87),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3885,Z6682,(R Z402 u88 88)⟩,⟨Z1361,(R Z4747 u56 56),Z1361,Z1361⟩,⟨Z2177,(R Z5218 u56 56),Z2177,Z2177⟩,⟨(R (R Z2970 u26 26) u60 60),Z5730,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4152 u78 78),(R Z7293 u16 16),(R Z612 u92 92)⟩,⟨Z1578,Z4858,Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z5321,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6002,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨Z151,Z3545,(R Z6268 u16 16),Z151⟩,⟨(R Z958 u23 23),(R (R Z4414 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1876,Z5000,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R (R (R Z5511 u23 23) u26 26) u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3760,(R Z6476 u88 88),(R Z297 u78 78)⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z2044,(R (R (R Z5107 u23 23) u78 78) u87 87),Z2044,Z2044⟩,⟨Z2754,(R Z5620 u26 26),Z2754,Z2754⟩⟩,⟨⟨Z477,Z4012,(R Z6775 u16 16),Z477⟩,⟨(R Z1411 u92 92),Z4773,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2218 43),(R Z5238 u26 26),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z5778,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4201 u26 26),(R Z7326 u16 16),(R u109 Z663 109)⟩,⟨(R Z1619 u87 87),(R Z4905 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2334 45),(R Z5347 u26 26),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z6052,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z6076,(R u1 Z8 1)⟩,⟨(R Z693 u16 16),Z4207,(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z693 u16 16)⟩,⟨(R Z1624 u87 87),(R Z4912 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2339 45),Z5355,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z161,Z3553,(R Z6278 u16 16),Z161⟩,⟨Z972,(R Z4422 u26 26),Z972,Z972⟩,⟨Z1885,Z5006,Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R (R Z5519 u23 23) u26 26) u87 87),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,Z3765,(R Z6494 u92 92),Z309⟩,⟨(R u94 Z1129 94),(R Z4608 u56 56),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2051,(R (R (R Z5114 u23 23) u78 78) u87 87),Z2051,Z2051⟩,⟨Z2772,(R Z5631 u26 26),Z2772,Z2772⟩⟩,⟨⟨Z489,Z4048,(R Z6794 u88 88),Z489⟩,⟨Z1430,Z4783,Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R Z5245 u26 26),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),Z5805,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,(R Z6132 u92 92),(R u65 Z29 65)⟩,⟨Z775,(R (R Z4259 u23 23) u87 87),(R Z7399 u88 88),Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4935,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z5385,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z186,Z3594,Z6326,Z186⟩,⟨Z999,Z4473,Z999,Z999⟩,⟨Z1939,Z5036,Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R (R Z5537 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3817,(R Z6558 u92 92),(R Z350 u87 87)⟩,⟨Z1254,Z4686,Z1254,Z1254⟩,⟨Z2085,(R Z5150 u78 78),Z2085,Z2085⟩,⟨Z2821,Z5664,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z528 43),Z4088,Z6871,(R u43 Z528 43)⟩,⟨(R u94 Z1494 94),Z4812,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨Z2242,Z5263,Z2242,Z2242⟩,⟨(R u109 Z3141 109),Z5855,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z6178,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4314 u23 23) u87 87),(R Z7526 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z4954,Z1779,Z1779⟩,⟨(R u49 Z2500 49),(R (R Z5419 u23 23) u87 87),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,Z6372,(R u65 Z225 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4508,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1982,(R Z5063 u78 78),Z1982,Z1982⟩,⟨(R u124 Z2665 124),(R (R Z5558 u23 23) u87 87),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z380,Z3868,Z6640,Z380⟩,⟨Z1306,Z4732,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5201,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2889 u88 88),Z5707,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z579,(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z6978 u88 88),Z579⟩,⟨(R u94 Z1554 94),(R Z4837 u26 26),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2299 45),Z5296,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u94 Z3202 94),(R Z5968 u16 16),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R Z6238 u16 16),(R u1 Z101 1)⟩,⟨Z926,(R (R Z4392 u23 23) u87 87),Z926,Z926⟩,⟨Z1850,(R Z4980 u26 26),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z5463,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z3713,Z6438,Z270⟩,⟨(R Z1094 u87 87),(R Z4539 u56 56),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,(R Z5087 u78 78),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3926,Z6702,(R u1 Z408 1)⟩,⟨Z1367,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1367,Z1367⟩,⟨Z2202,(R (R Z5225 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u124 Z2984 124),Z5742,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4174 u56 56) u78 78),(R Z7302 u16 16),(R Z617 u92 92)⟩,⟨Z1588,Z4878,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R (R Z5331 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6012,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z6088,(R u1 Z16 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4216,(R (R Z7339 u16 16) u88 88),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z4920 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z5362,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z166,Z3560,Z6294,Z166⟩,⟨Z986,(R Z4432 u26 26),Z986,Z986⟩,⟨Z1889,Z5011,Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R (R Z5523 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3773,Z6514,(R Z323 u23 23)⟩,⟨Z1140,Z4620,Z1140,Z1140⟩,⟨Z2058,(R Z5127 u78 78),Z2058,Z2058⟩,⟨Z2781,(R Z5646 u26 26),Z2781,Z2781⟩⟩,⟨⟨Z501,Z4053,Z6812,Z501⟩,⟨(R (R Z1439 u26 26) u60 60),Z4789,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2229 107),Z5249,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z5813 u56 56),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z6146,(R u65 Z34 65)⟩,⟨Z810,Z4270,(R Z7413 u92 92),Z810⟩,⟨Z1743,Z4941,Z1743,Z1743⟩,⟨(R (R Z2460 u16 16) u64 64),Z5395,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3613,Z6334,Z190⟩,⟨Z1003,Z4480,Z1003,Z1003⟩,⟨Z1953,Z5045,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z5542 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3825,Z6608,Z354⟩,⟨(R Z1278 u26 26),(R Z4696 u56 56),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2089,(R Z5159 u78 78),Z2089,Z2089⟩,⟨(R Z2836 u87 87),Z5674,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4105 u56 56),(R (R Z6920 u16 16) u88 88),(R u107 Z542 107)⟩,⟨(R u94 Z1499 94),(R (R Z4816 u23 23) u87 87),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2247 43),Z5268,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),Z5862,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z6190,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4368,(R (R Z7647 u88 88) u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z4965,Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R (R Z5425 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z6390,(R u65 Z232 65)⟩,⟨Z1042,Z4512,Z1042,Z1042⟩,⟨Z1987,(R (R Z5069 u56 56) u78 78),Z1987,Z1987⟩,⟨Z2673,(R (R (R Z5562 u23 23) u56 56) u87 87),Z2673,Z2673⟩⟩,⟨⟨Z388,Z3876,Z6656,Z388⟩,⟨Z1343,(R (R Z4737 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5206,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z5711,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4140 u26 26) u78 78),(R (R Z7058 u16 16) u92 92),(R Z588 u16 16)⟩,⟨(R u94 (R Z1568 u78 78) 94),Z4847,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u45 Z2309 45),Z5302,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),Z5978,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R (R Z6248 u16 16) u88 88),(R u65 Z126 65)⟩,⟨Z931,(R (R Z4400 u23 23) u87 87),Z931,Z931⟩,⟨Z1858,(R (R Z4987 u26 26) u56 56),Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z5487,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3733,(R (R Z6454 u88 88) u92 92),Z277⟩,⟨Z1099,Z4556,Z1099,Z1099⟩,⟨Z2026,(R Z5091 u78 78),Z2026,Z2026⟩,⟨(R u113 Z2720 113),(R Z5587 u26 26),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3984,Z6742,(R u65 Z440 65)⟩,⟨Z1385,(R Z4758 u78 78),Z1385,Z1385⟩,⟨Z2206,(R (R Z5229 u23 23) u87 87),Z2206,Z2206⟩,⟨Z2991,(R Z5749 u56 56),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z627 45),Z4189,(R (R Z7310 u16 16) u92 92),(R u45 Z627 45)⟩,⟨Z1601,(R Z4885 u56 56),Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R Z5335 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3314 128),Z6022,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z6108 u16 16),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4231,(R Z7350 u16 16),(R Z748 u16 16)⟩,⟨(R u94 Z1654 94),Z4925,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5369 u56 56),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z175,Z3578,(R Z6304 u88 88),Z175⟩,⟨Z991,(R Z4452 u26 26),Z991,Z991⟩,⟨(R u45 Z1905 45),Z5023,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2577 49),(R (R Z5527 u23 23) u87 87),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z331,Z3795,(R Z6538 u92 92),Z331⟩,⟨Z1213,Z4642,Z1213,Z1213⟩,⟨Z2067,(R Z5137 u78 78),Z2067,Z2067⟩,⟨Z2785,Z5653,Z2785,Z2785⟩⟩,⟨⟨(R Z508 u78 78),Z4064,(R Z6824 u88 88),(R Z508 u78 78)⟩,⟨Z1484,Z4798,Z1484,Z1484⟩,⟨(R u107 Z2234 107),Z5253,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3113 45),(R Z5828 u56 56),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,Z6154,(R u1 Z38 1)⟩,⟨(R Z824 u78 78),Z4294,(R Z7430 u88 88),(R Z824 u78 78)⟩,⟨Z1755,Z4945,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z5407,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3618,Z6344,Z194⟩,⟨Z1007,Z4492,Z1007,Z1007⟩,⟨Z1962,Z5050,Z1962,Z1962⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z5546 u23 23) u87 87),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z363,Z3843,Z6616,Z363⟩,⟨Z1286,Z4704,Z1286,Z1286⟩,⟨Z2094,(R (R Z5189 u56 56) u78 78),Z2094,Z2094⟩,⟨Z2869,Z5685,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),Z4120,Z6933,(R u107 Z551 107)⟩,⟨Z1504,(R (R Z4821 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u107 Z2270 107),Z5276,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z5890 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z6210,(R u65 Z70 65)⟩,⟨Z906,(R (R Z4374 u23 23) u87 87),Z906,Z906⟩,⟨(R u107 Z1818 107),(R (R Z4969 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),(R (R Z5430 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3675,Z6406,Z244⟩,⟨Z1067,Z4524,Z1067,Z1067⟩,⟨Z1991,(R Z5076 u78 78),Z1991,Z1991⟩,⟨(R u49 Z2682 49),(R (R (R Z5568 u23 23) u56 56) u87 87),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z397,Z3881,Z6664,Z397⟩,⟨Z1353,Z4741,Z1353,Z1353⟩,⟨Z2172,Z5211,Z2172,Z2172⟩,⟨Z2952,Z5723,Z2952,Z2952⟩⟩,⟨⟨Z602,(R Z4147 u78 78),(R (R Z7178 u16 16) u92 92),Z602⟩,⟨Z1573,Z4854,Z1573,Z1573⟩,⟨(R u109 Z2313 109),(R Z5309 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z5990 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z146,Z3524,(R Z6262 u16 16),Z146⟩,⟨Z936,(R (R (R Z4406 u23 23) u56 56) u87 87),Z936,Z936⟩,⟨Z1863,Z4992,Z1863,Z1863⟩,⟨(R u49 Z2529 49),(R Z5505 u56 56),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3756,(R Z6468 u88 88),Z289⟩,⟨Z1107,Z4572,Z1107,Z1107⟩,⟨Z2038,(R (R (R Z5104 u23 23) u78 78) u87 87),Z2038,Z2038⟩,⟨Z2734,(R Z5596 u26 26),Z2734,Z2734⟩⟩,⟨⟨Z463,Z4002,(R (R Z6767 u16 16) u88 88),Z463⟩,⟨(R Z1408 u92 92),Z4769,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z5234 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),Z5767,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4196,(R Z7321 u16 16),(R u109 Z657 109)⟩,⟨Z1611,(R Z4899 u56 56),Z1611,Z1611⟩,⟨(R u45 Z2331 45),(R Z5340 u26 26),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z6040 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z6118,(R u65 Z25 65)⟩,⟨Z764,Z4246,(R Z7370 u16 16),Z764⟩,⟨Z1678,Z4929,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5377,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z181,Z3585,(R Z6312 u92 92),Z181⟩,⟨Z995,(R Z4464 u26 26),Z995,Z995⟩,⟨(R u109 Z1925 109),Z5028,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2590 49),(R (R Z5532 u23 23) u87 87),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z344,Z3810,(R Z6550 u92 92),Z344⟩,⟨(R (R Z1223 u23 23) u56 56),Z4674,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2079,(R Z5142 u78 78),Z2079,Z2079⟩,⟨Z2804,Z5658,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z519 43),Z4076,Z6857,(R u43 Z519 43)⟩,⟨(R Z1490 u30 30),Z4806,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2238 107),Z5259,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),(R Z5834 u56 56),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R Z6170 u16 16),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4306,Z7475,(R Z829 u78 78)⟩,⟨Z1772,Z4950,Z1772,Z1772⟩,⟨(R u49 Z2495 49),(R Z5413 u56 56),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3633,Z6358,(R u1 Z201 1)⟩,⟨Z1019,Z4496,Z1019,Z1019⟩,⟨Z1975,(R Z5057 u78 78),Z1975,Z1975⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5551 u23 23) u87 87),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z3849,Z6632,(R Z374 u16 16)⟩,⟨Z1301,(R Z4718 u56 56),Z1301,Z1301⟩,⟨Z2099,Z5197,Z2099,Z2099⟩,⟨(R u128 Z2877 128),Z5696,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4126 u78 78),(R Z6959 u88 88),(R u107 Z558 107)⟩,⟨(R u94 Z1546 94),(R Z4829 u26 26),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u107 Z2275 107),Z5284,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u94 Z3193 94),Z5958,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z6222,(R u1 Z89 1)⟩,⟨Z921,(R (R Z4382 u23 23) u87 87),Z921,Z921⟩,⟨Z1833,(R (R Z4974 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z5446,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z3707,Z6422,Z262⟩,⟨(R Z1089 u87 87),Z4534,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1995,(R Z5082 u78 78),Z1995,Z1995⟩,⟨(R u49 Z2694 49),(R (R Z5575 u23 23) u87 87),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3886,Z6690,(R Z403 u88 88)⟩,⟨Z1362,Z4749,Z1362,Z1362⟩,⟨Z2178,Z5221,Z2178,Z2178⟩,⟨(R Z2971 u26 26),Z5731,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z613,(R Z4156 u78 78),(R Z7294 u16 16),Z613⟩,⟨Z1579,Z4859,Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R (R (R Z5327 u23 23) u26 26) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6006,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨Z156,Z3546,(R Z6270 u16 16),Z156⟩,⟨(R Z959 u23 23),(R (R Z4416 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1877,Z5001,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R (R (R Z5513 u23 23) u26 26) u87 87),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,(R Z6478 u88 88),(R Z298 u78 78)⟩,⟨(R Z1116 u30 30),Z4592,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2046,(R (R (R Z5109 u23 23) u78 78) u87 87),Z2046,Z2046⟩,⟨(R Z2756 u56 56),(R Z5624 u26 26),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z483 u26 26),Z4032,Z6779,(R Z483 u26 26)⟩,⟨Z1412,Z4774,Z1412,Z1412⟩,⟨(R u43 Z2221 43),(R Z5239 u26 26),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z5785 u56 56),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4203 u26 26),(R Z7327 u16 16),(R u109 Z664 109)⟩,⟨(R Z1620 u87 87),(R Z4906 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2335 45),(R (R Z5348 u26 26) u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,(R Z6056 u88 88),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34141 ok34141)
