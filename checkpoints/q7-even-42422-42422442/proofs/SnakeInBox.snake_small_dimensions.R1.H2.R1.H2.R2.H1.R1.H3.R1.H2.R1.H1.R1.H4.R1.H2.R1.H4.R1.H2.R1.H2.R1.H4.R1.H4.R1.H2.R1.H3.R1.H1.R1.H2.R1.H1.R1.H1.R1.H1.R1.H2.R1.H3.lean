import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963645616186) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 6936741473815424745508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1495254455284219972) (lf 16443654372)) (node (node (lf 7379454317793297612932) (lf 14966718512) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833297) (lf 8560118009296671146032) (lf 132503030833297) (lf 132503030833297)) (lf 1827033) (lf 3162407)) (node (node (lf 10268876947) (lf 1153049057083326472) (lf 10268876947) (lf 10268876947)) (lf 33539064487979) (lf 193520556769360) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 17181229094) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197728441) (lf 16040943787) (lf 131951596797976))) (node (node (node (lf 1122437) (lf 116562057658446) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 1153022670682914852) (lf 59926403964965) (lf 59926403964965)) (lf 7583965263) (lf 138004951548090)) (node (node (lf 94567664795780) (lf 950356289404665892) (lf 94567664795780) (lf 94567664795780)) (node (lf 102266796662930) (lf 8781713125362212110384) (lf 102266796662930) (lf 102266796662930)) (lf 6510288969) (lf 3350935)) (node (node (lf 10671546515) (lf 6936741461720796839950) (lf 10671546515) (lf 10671546515)) (lf 9224227824150620029082) (lf 7852597349) (lf 3187075)) (node (node (lf 127005875298439) (lf 114361021104176) (lf 127005875298439) (lf 127005875298439)) (lf 1026937276696404100) (lf 7584211023) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 113262180548666) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 8781442903887011250214) (lf 12684992677) (lf 12684992677)) (lf 132505178595529) (lf 3482023)) (node (node (lf 927828394321764486) (lf 96766150443016) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107859607) (lf 8560226103384309628990) (lf 101717107859607) (lf 101717107859607)) (lf 1007699) (lf 3391821)) (node (node (lf 972861642219094152) (lf 107762072190996) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362592287) (lf 16443547813) (lf 94567664025616)) (node (node (lf 31339370061861) (lf 107764756545596) (lf 31339370061861) (lf 31339370061861)) (lf 57729259970569) (lf 62129722499121) (lf 94569274638376))) (node (node (node (lf 79791760605869320014209028) (lf 950356287525617672) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3288703017) (lf 1153018273038991402) (lf 3288703017) (lf 3288703017)) (lf 1990867) (lf 3375385)) (node (node (lf 14027202705) (lf 8560036922513145774088) (lf 14027202705) (lf 14027202705)) (lf 4362543129) (lf 2056347) (lf 3490139)) (node (node (lf 1548443) (lf 107763145932836) (lf 1548443) (lf 1548443)) (lf 105565935583390) (lf 7584161833) (lf 8265069165716397735952)) (node (node (lf 128104984289447) (lf 17181573200) (lf 128104984289447) (lf 128104984289447)) (lf 7969930299079227113608) (lf 141303419314353) (lf 105564659515436)))) (node (node (node (node (lf 1138821) (lf 131953878499386) (lf 1138821) (lf 1138821)) (node (lf 10994736881380184383498) (lf 8781415881189735350308) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 12322785372643846045710) (lf 16577880247)) (node (node (lf 1171595) (lf 14161510460) (lf 1171595) (lf 1171595)) (node (lf 132504104607889) (lf 7010609521500759752752) (lf 132504104607889) (lf 132504104607889)) (lf 2023635) (lf 3391789)) (node (node (lf 117108257235077) (lf 103363622961166) (lf 117108257235077) (lf 117108257235077)) (lf 94905178124558541550600218) (lf 1153045214564909264) (lf 3506545)) (node (node (lf 1315106069726666756) (lf 103365502009386) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1153027620231151800) (lf 7584194661) (lf 109961363914776))) (node (node (node (lf 1220741) (lf 1736788) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 8781505953182282924068) (lf 59927477755949) (lf 59927477755949)) (lf 53331750412305) (lf 25636487230)) (node (node (lf 5301739535) (lf 140752454975524) (lf 5301739535) (lf 5301739535)) (node (lf 34638441930803) (lf 8707908135768241799218) (lf 34638441930803) (lf 34638441930803)) (lf 5973286937) (lf 3506497)) (node (node (lf 6715326495144419672198) (lf 7010609502809062080526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026797) (lf 7315693605) (lf 3383707)) (node (node (lf 1035927981128999046) (lf 134152230699056) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12027736546106405347334) (lf 131957436268750) (lf 116558836432926))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (node (lf 3288686607) (lf 7010609516003201613862) (lf 3288686607) (lf 3288686607)) (lf 132505178595473) (lf 3211529)) (node (node (lf 44533509398537) (lf 127552476479496) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 8707908145663846449220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12765696388744587329562) (lf 3408207)) (node (node (lf 972878684850651272) (lf 17181081620) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228341815) (lf 7047274535) (lf 109960827043856)) (node (node (lf 57728185999397) (lf 17181409340) (lf 57728185999397) (lf 57728185999397)) (lf 99135754527527676485861384) (lf 132507192107217) (lf 109962437656616))) (node (node (node (lf 110511187370119) (lf 140752454746120) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477585) (lf 8560136020396645777450) (lf 4362477585) (lf 4362477585)) (lf 64327135043605) (lf 3522841)) (node (node (lf 82814444134824463330082835) (lf 6789194527430081380360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115288719513) (lf 761941) (lf 3440993)) (node (node (lf 120958896783508) (lf 130852890460196) (lf 120958896783508) (lf 120958896783508)) (lf 11806208975238779568176) (lf 128108474212521) (lf 8855446040869469945872)) (node (node (lf 97318121808009) (lf 130857722298476) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443753096) (lf 1990771) (lf 1409068)))) (node (node (node (node (lf 1204363) (lf 116561118134336) (lf 1204363) (lf 1204363)) (node (lf 128654404575370) (lf 8560081973902582349860) (lf 128654404575370) (lf 128654404575370)) (lf 131405666967695) (lf 206715971502136)) (node (node (lf 11476787339) (lf 14161576004) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863632) (lf 1153025970023153712) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1630359) (lf 3359031)) (node (node (lf 1677910035) (lf 6125057700878335901710) (lf 1677910035) (lf 1677910035)) (lf 138001394393267) (lf 1925349) (lf 3252619)) (node (node (lf 1026915284316102788) (lf 127554758180906) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5704851525) (lf 132507057823917) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 8707908128071660404772) (lf 11879686315) (lf 11879686315)) (lf 7584096337) (lf 17248944320)) (node (node (lf 87420906365063) (lf 1062977069569114216) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437260579666835849238) (lf 8707800052675719594040) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14564368537) (lf 3260741)) (node (node (lf 10330573028832560988180) (lf 8707908115977032499214) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953559227) (lf 15906709733) (lf 3506559)) (node (node (lf 31338833174565) (lf 107764085456946) (lf 31338833174565) (lf 31338833174565)) (lf 15503843527) (lf 62129856946281) (lf 102265185058846))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (node (lf 2886000655) (lf 8781695105466144456742) (lf 2886000655) (lf 2886000655)) (lf 132506252353681) (lf 3440913)) (node (node (lf 1225023082331250696) (lf 17180983304) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 9076653868811560468630) (lf 1153049061915164752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 3375445)) (node (node (lf 1302683) (lf 8707908119275567382548) (lf 1302683) (lf 1302683)) (lf 516151) (lf 15638257831) (lf 131951059927056)) (node (node (lf 57727649128457) (lf 127556503011396) (lf 57727649128457) (lf 57727649128457)) (lf 114912455614601) (lf 132507191877809) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 11006533668) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605713) (lf 8560172049193664806954) (lf 35737416605713) (lf 35737416605713)) (lf 8117540287063797563540) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 8560117987306438590472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105565532897448) (lf 1843423) (lf 3539297)) (node (node (lf 1288063580368977934) (lf 96768163708966) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1441187618913452080) (lf 1049465172316979368) (lf 86871619387416)) (node (node (lf 128104447385737) (lf 17181868148) (lf 128104447385737) (lf 128104447385737)) (lf 7181262859) (lf 16443662515) (lf 113261241024556)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 7674674287159932289060) (lf 26941055131685) (lf 26941055131685)) (lf 8781650092566125265038) (lf 1007723)) (node (node (lf 1417355) (lf 16376389748) (lf 1417355) (lf 1417355)) (node (lf 1378133375436873746) (lf 1153035865627951152) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 6510288981) (lf 3277113)) (node (node (lf 10268893331) (lf 8560027918612425900046) (lf 10268893331) (lf 10268893331)) (lf 105015911211163) (lf 1990891) (lf 3449251)) (node (node (lf 6912663591) (lf 97868346441776) (lf 6912663591) (lf 6912663591)) (lf 125907571875973) (lf 131957302050988) (lf 8264898036627138740254))) (node (node (node (lf 2617319431) (lf 116560447045686) (lf 2617319431) (lf 2617319431)) (node (lf 11879686309) (lf 6494019617145101828134) (lf 11879686309) (lf 11879686309)) (lf 53331750363153) (lf 3162371)) (node (node (lf 113810124955783) (lf 8559928836122088685576) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669491) (lf 8707718990081450033212) (lf 135802102669491) (lf 135802102669491)) (lf 761931) (lf 3293511)) (node (node (lf 84122774184073) (lf 91269397528596) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 16443613413) (lf 86871082516496)) (node (node (lf 57727649128487) (lf 127555697705016) (lf 57727649128487) (lf 57727649128487)) (lf 57729796874311) (lf 62129856913457) (lf 113260301500446))) (node (node (node (lf 40134926082057) (lf 131955220676686) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228177935) (lf 7010555475006696325162) (lf 4228177935) (lf 4228177935)) (lf 696403) (lf 3178773)) (node (node (lf 114908697059465) (lf 8560027915313891016712) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 1153051262549065832) (lf 31339772715033) (lf 31339772715033)) (lf 2056403) (lf 3424599)) (node (node (lf 10671579283) (lf 97867541135396) (lf 10671579283) (lf 10671579283)) (lf 106115691405471) (lf 1908841) (lf 7600923328666862616592)) (node (node (lf 92919941079177) (lf 127557308317776) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906181) (lf 141303419347153) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 14966636582) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 9003074050948594499626) (lf 106114751766697) (lf 106114751766697)) (lf 729111) (lf 3227941)) (node (node (lf 1243006692703223812) (lf 1153029265873731592) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 105565532782744) (lf 1585320401323098192) (lf 3178857)) (node (node (lf 999886538786652302) (lf 107763280150566) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115691389105) (lf 16846266603) (lf 100065759117336)) (node (node (lf 6789194545579406164104) (lf 8781397866791225835556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7315480645) (lf 2007157) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 113262180548666) (lf 155655) (lf 155655)) (node (lf 8560118009301034107016) (lf 7674611236765148987428) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1495254456089575498) (lf 16443654356)) (node (node (lf 7379454317793767399558) (lf 14161428530) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751733905) (lf 8707691961886615994416) (lf 106114751733905) (lf 106114751733905)) (lf 1777863) (lf 3260711)) (node (node (lf 14295408787) (lf 1153051256106614792) (lf 14295408787) (lf 14295408787)) (lf 33539064487963) (lf 1013431976714764496) (lf 3375473)) (node (node (lf 1351717) (lf 96768432144426) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 16846250155) (lf 1245208))) (node (node (node (lf 10000343173) (lf 123159127523406) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 8560136017098110894116) (lf 59927477723179) (lf 59927477723179)) (lf 5436465169) (lf 25636585582)) (node (node (lf 1171471) (lf 1004399484933111844) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 9003074054247129382960) (lf 133053122240658) (lf 133053122240658)) (lf 794713) (lf 3375425)) (node (node (lf 10671546503) (lf 8560054940210190172174) (lf 10671546503) (lf 10671546503)) (lf 9224227824150619963546) (lf 7047258149) (lf 3219847)) (node (node (lf 100066833784966) (lf 127555160834096) (lf 100066833784966) (lf 100066833784966)) (lf 125358554259588) (lf 925807) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 116560715481146) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 1153018272770555942) (lf 15906218149) (lf 15906218149)) (lf 114912858284177) (lf 3514795)) (node (node (lf 1187857) (lf 101164197019656) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 8707908142365311565886) (lf 135802102669479) (lf 135802102669479)) (lf 1007691) (lf 3457357)) (node (node (lf 972878684850667668) (lf 114359142055956) (lf 972878684850667668) (lf 972878684850667668)) (lf 532543) (lf 15369543845) (lf 100065222246416)) (node (node (lf 26940786647049) (lf 114361826410556) (lf 26940786647049) (lf 26940786647049)) (lf 57729796874249) (lf 62129454063665) (lf 100066832859176))) (node (node (node (lf 84122371432583) (lf 1004399483054063624) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288702993) (lf 6936804527508742930474) (lf 3288702993) (lf 3288702993)) (lf 1728659) (lf 3424537)) (node (node (lf 114910844559497) (lf 8781397851398063046664) (lf 114910844559497) (lf 114910844559497)) (lf 3825541145) (lf 9224371956932425629850) (lf 3318163)) (node (node (lf 1548437) (lf 114360215797796) (lf 1548437) (lf 1548437)) (lf 105565935550622) (lf 7047028777) (lf 8855364976076177129488)) (node (node (lf 128105521160359) (lf 129757942218856) (lf 128105521160359) (lf 128105521160359)) (lf 8560226109437932765320) (lf 132506789224625) (lf 109962706092076)))) (node (node (node (node (lf 1204357) (lf 1523770) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 9002776810074652622884) (lf 102815948431499) (lf 102815948431499)) (lf 12322920481182758551566) (lf 16577781943)) (node (node (lf 1269899) (lf 14966816828) (lf 1269899) (lf 1269899)) (node (lf 864788446778294416) (lf 8560136023695180660784) (lf 864788446778294416) (lf 864788446778294416)) (lf 1728663) (lf 3162419)) (node (node (lf 14295408773) (lf 104463134605326) (lf 14295408773) (lf 14295408773)) (lf 105016045559987) (lf 942183) (lf 3539313)) (node (node (lf 125905692598437) (lf 104465013653546) (lf 125905692598437) (lf 125905692598437)) (lf 1153027620231151792) (lf 7584194605) (lf 113259898847256))) (node (node (node (lf 1351813) (lf 1835104) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 8560172045895129923620) (lf 59927477723173) (lf 59927477723173)) (lf 6510223433) (lf 210014909087806)) (node (node (lf 5301854223) (lf 1044951123838697520) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 8707718987882426777656) (lf 31339772796967) (lf 31339772796967)) (lf 729113) (lf 3522881)) (node (node (lf 1253401) (lf 8707709957593427836942) (lf 1253401) (lf 1253401)) (lf 173727132655674) (lf 7852564549) (lf 3408255)) (node (node (lf 126456052375686) (lf 17181311024) (lf 126456052375686) (lf 126456052375686)) (lf 13893181639) (lf 131957436235982) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 113262583201856) (lf 11208417415) (lf 11208417415)) (node (lf 7449485355) (lf 8560145025396877279270) (lf 7449485355) (lf 7449485355)) (lf 132506252353737) (lf 3293449)) (node (node (lf 1225023080250851336) (lf 129751499767816) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 1153051260133146692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3440975)) (node (node (lf 1269787) (lf 6493992585651732906004) (lf 1269787) (lf 1269787)) (lf 516155) (lf 16040927463) (lf 113259361976336)) (node (node (lf 57727112224777) (lf 129755123646526) (lf 57727112224777) (lf 57727112224777)) (lf 114912455614661) (lf 141303419363561) (lf 116559507521576))) (node (node (node (lf 110512261111943) (lf 950349690858405902) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583834161) (lf 8707709972986590625834) (lf 7583834161) (lf 7583834161)) (lf 102762089264516544363790356) (lf 3359007)) (node (node (lf 10134659219) (lf 8560081958509419560968) (lf 10134659219) (lf 10134659219)) (lf 101717107875993) (lf 15101305045) (lf 3473761)) (node (node (lf 1302559) (lf 134151425392676) (lf 1302559) (lf 1302559)) (lf 1441187619047702584) (lf 132506789159081) (lf 131951059927056)) (node (node (lf 128104984289445) (lf 134156257230956) (lf 128104984289445) (lf 128104984289445)) (lf 1663051) (lf 7852679219) (lf 100067101294636)))) (node (node (node (node (lf 80273610948740) (lf 123158187999296) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053944578930204810) (lf 8707655926492527198244) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 8781650092566125297862) (lf 206715971371064)) (node (node (lf 11476885643) (lf 15839420524) (lf 11476885643) (lf 11476885643)) (node (lf 1080969475564830864) (lf 8560226095687728234544) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 2023575) (lf 3424567)) (node (node (lf 2080579607) (lf 6789140487533087719438) (lf 2080579607) (lf 2080579607)) (lf 103916399583387) (lf 1990885) (lf 3375481)) (node (node (lf 125355601207428) (lf 129753781469226) (lf 125355601207428) (lf 125355601207428)) (lf 11953940565910847266820) (lf 131957302051044) (lf 131951596797976))) (node (node (node (lf 13221798021) (lf 7822320307239519846454) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 8781695104366632828964) (lf 11611234469) (lf 11611234469)) (lf 6510223377) (lf 17248813248)) (node (node (lf 113809185431687) (lf 140753059340392) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015777091763) (lf 8707908139066776682552) (lf 105015777091763) (lf 105015777091763)) (lf 15101272265) (lf 3293509)) (node (node (lf 84628054252196339615170568) (lf 1153049057485979662) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12685107373) (lf 16443580645) (lf 83572547584016)) (node (node (lf 22542605918217) (lf 114361155321906) (lf 22542605918217) (lf 22542605918217)) (lf 13893165191) (lf 62129856946257) (lf 7600923336363444011038))) (node (node (node (lf 22541666230281) (lf 131954818023496) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449436199) (lf 1153049059096592422) (lf 7449436199) (lf 7449436199)) (lf 1080978823360086160) (lf 3457297)) (node (node (lf 9731956873) (lf 6125057697579801018376) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 8781713142954398154832) (lf 1515577) (lf 1515577)) (lf 2056415) (lf 3391829)) (node (node (lf 1269907) (lf 91270471270436) (lf 1269907) (lf 1269907)) (lf 4228309023) (lf 16040911015) (lf 1179664)) (node (node (lf 57728185999369) (lf 129755526299716) (lf 57728185999369) (lf 57728185999369)) (lf 119311039013061) (lf 141303419347177) (lf 7600923341861002149928))) (node (node (node (lf 92919001391241) (lf 14161313828) (lf 92919001391241) (lf 92919001391241)) (node (lf 62125695672337) (lf 8560226092389193351210) (lf 62125695672337) (lf 62125695672337)) (lf 9003002018649834406036) (lf 3522847)) (node (node (lf 1220629) (lf 8707691939896383438856) (lf 1220629) (lf 1220629)) (lf 105565532897432) (lf 1827023) (lf 3162467)) (node (node (lf 10551816850382935736334) (lf 97867675353126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115691421881) (lf 1080992019110232232) (lf 92369177608216)) (node (node (lf 101716705222793) (lf 6494001601647080685604) (lf 101716705222793) (lf 101716705222793)) (lf 15772278987) (lf 16846348531) (lf 116559775957036)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 8560118002699601379364) (lf 33538393350187) (lf 33538393350187)) (lf 8781650092016033906830) (lf 1007675)) (node (node (lf 1187973) (lf 2097235) (lf 1187973) (lf 1187973)) (node (lf 1378164161762451474) (lf 8707908134668730171440) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 5973385289) (lf 3391803)) (node (node (lf 10671562903) (lf 8707601871202370748430) (lf 10671562903) (lf 10671562903)) (lf 138001528610987) (lf 133056612319460) (lf 3473785)) (node (node (lf 10847144912192706764806) (lf 101166881374256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 125358554284229) (lf 130307833233580) (lf 92369580261406))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (node (lf 12685025453) (lf 6936741474914936373286) (lf 12685025453) (lf 12685025453)) (lf 62127843385361) (lf 3195139)) (node (node (lf 711647915559436422) (lf 90169080578056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 7674728343549600366652) (lf 105015777091751) (lf 105015777091751)) (lf 1007709) (lf 3408201)) (node (node (lf 101715094462613) (lf 93468420816916) (lf 101715094462613) (lf 101715094462613)) (lf 4362592315) (lf 15906676933) (lf 7822176171160722800656)) (node (node (lf 31338833174537) (lf 129754720993336) (lf 31338833174537) (lf 31338833174537)) (lf 57729259986953) (lf 62129856716849) (lf 116558836432926))) (node (node (node (lf 79791760605864921497911300) (lf 131955623329876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449403407) (lf 8560081977201117233194) (lf 7449403407) (lf 7449403407)) (lf 942163) (lf 3277077)) (node (node (lf 114910844559503) (lf 8781388844198808289288) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655849) (lf 1153052362060709992) (lf 3825655849) (lf 3825655849)) (lf 1728667) (lf 3473751)) (node (node (lf 10671579275) (lf 101166076067876) (lf 10671579275) (lf 10671579275)) (lf 106115691372703) (lf 7584161895) (lf 105562780467216)) (node (node (lf 128104447402149) (lf 129756331606096) (lf 128104447402149) (lf 128104447402149)) (lf 128106595131529) (lf 141303419347121) (lf 113260972589096))) (node (node (node (lf 6198790635083801870468) (lf 14161362986) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030833321) (lf 6936804530807277813808) (lf 132503030833321) (lf 132503030833321)) (lf 581655) (lf 3260709)) (node (node (lf 10182981044251920580612) (lf 8560226073697495678984) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1531963) (lf 1585320401323098192) (lf 3211625)) (node (node (lf 999903581552459926) (lf 114360350015526) (lf 999903581552459926) (lf 999903581552459926)) (lf 141300197744825) (lf 15906726091) (lf 102264782405656)) (node (node (lf 8560118009301034123428) (lf 1153012775078117412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7315529797) (lf 7852679253) (lf 131953610063926))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116560715481146) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3959791659) (lf 8560054952304818077732) (lf 3959791659) (lf 3959791659)) (lf 1495254456089575492) (lf 134706416615636)) (node (node (lf 7379454317793767399556) (lf 14966734898) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607913) (lf 8781478938181588418608) (lf 132504104607913) (lf 132504104607913)) (lf 2023641) (lf 3326247)) (node (node (lf 10268876933) (lf 90169483231246) (lf 10268876933) (lf 10268876933)) (lf 67624059232307) (lf 1153045214564942040) (lf 3457393)) (node (node (lf 10773348923201055662084) (lf 97867943788586) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 141300197695665) (lf 15772246187) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 1687630) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 8707709969688055742500) (lf 33538393350181) (lf 33538393350181)) (lf 53331750412361) (lf 25636585534)) (node (node (lf 2080514063) (lf 1044957720103157796) (lf 2080514063) (lf 2080514063)) (node (lf 133053390676114) (lf 1153051258790969392) (lf 133053390676114) (lf 133053390676114)) (lf 6510288921) (lf 3408193)) (node (node (lf 12282224791) (lf 8707628892800135020558) (lf 12282224791) (lf 12282224791)) (lf 9224218816401005428890) (lf 7852630117) (lf 3416479)) (node (node (lf 126456052383911) (lf 129754184122416) (lf 126456052383911) (lf 126456052383911)) (lf 1630279) (lf 909391) (lf 109961766567966))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 8560118003799113007142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 132506252353743) (lf 3547567)) (node (node (lf 26939175854089) (lf 107761266884616) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 9003074061943710777406) (lf 135801968418983) (lf 135801968418983)) (lf 614427) (lf 3490125)) (node (node (lf 7969822186296669536392) (lf 127553281785876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362592287) (lf 9003074085041038983332) (lf 102264245534736)) (node (node (lf 57727649128485) (lf 127555966140476) (lf 57727649128485) (lf 57727649128485)) (lf 99135754527527676485877828) (lf 13577312605488242360368) (lf 102265856147496))) (node (node (node (lf 92918464454791) (lf 1044957718224109576) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703085) (lf 1153022671085568042) (lf 7583703085) (lf 7583703085)) (lf 1744981) (lf 3473689)) (node (node (lf 936845489248256136) (lf 1153012773199069192) (lf 936845489248256136) (lf 936845489248256136)) (lf 11511056563710617518104) (lf 6510321749) (lf 3375457)) (node (node (lf 1810581) (lf 127554355527716) (lf 1810581) (lf 1810581)) (lf 105015844192414) (lf 108807456308923179341512744) (lf 113259361976336)) (node (node (lf 128104447402121) (lf 134155988795496) (lf 128104447402121) (lf 128104447402121)) (lf 8560262138234951729288) (lf 141303419117745) (lf 116559775957036)))) (node (node (node (node (lf 1138823) (lf 109964048269376) (lf 1138823) (lf 1138823)) (node (lf 102266125508746) (lf 6789194542823244169252) (lf 102266125508746) (lf 102266125508746)) (lf 12322920480632667160590) (lf 135805928259766)) (node (node (lf 1400971) (lf 14161526846) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863656) (lf 8707709976285125509168) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1826967) (lf 3309875)) (node (node (lf 954846693886673028) (lf 129751902421006) (lf 954846693886673028) (lf 954846693886673028)) (lf 105016045559979) (lf 1594336947366314084) (lf 3309941)) (node (node (lf 94569275629700) (lf 107763548586026) (lf 94569275629700) (lf 94569275629700)) (lf 1153027620096901296) (lf 7315693613) (lf 8265096191712208519192))) (node (node (node (lf 1613957) (lf 1966192) (lf 1613957) (lf 1613957)) (node (lf 11068316686594672508964) (lf 8560226089090658467876) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 7583965257) (lf 141303419248833)) (node (node (lf 87420906365067) (lf 1044957720908464176) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930791) (lf 1153025970560024632) (lf 34638441930791) (lf 34638441930791)) (lf 15101272277) (lf 3547567)) (node (node (lf 31337759285257) (lf 8560172033800502018062) (lf 31337759285257) (lf 31337759285257)) (lf 173727132655660) (lf 7852564517) (lf 3441023)) (node (node (lf 1384489) (lf 103366038880306) (lf 1384489) (lf 1384489)) (lf 15503794375) (lf 131407344877774) (lf 1294366))) (node (node (node (lf 13356032135) (lf 116561118134336) (lf 13356032135) (lf 13356032135)) (node (lf 7449485327) (lf 8560226090190170095654) (lf 7449485327) (lf 7449485327)) (lf 123709085524113) (lf 3326217)) (node (node (lf 1225023082331250702) (lf 130851011411976) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076626847213796245654) (lf 8707908152260916215888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3457359)) (node (node (lf 3959676955) (lf 6936768486617095995412) (lf 3959676955) (lf 3959676955)) (lf 4228341791) (lf 16577798375) (lf 116557896908816)) (node (node (lf 31339370061833) (lf 17181425726) (lf 31339370061833) (lf 31339370061833)) (lf 128106595147973) (lf 141303419363537) (lf 131952670539816))) (node (node (node (lf 92918464454789) (lf 14161182740) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 8707718980185845383210) (lf 7583703057) (lf 7583703057)) (lf 119311307415701) (lf 3440927)) (node (node (lf 12013707411) (lf 1153018270757289992) (lf 12013707411) (lf 12013707411)) (lf 106115288604825) (lf 1843421) (lf 3490145)) (node (node (lf 1288063580369010710) (lf 17181212708) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 1441187619047702576) (lf 1080992019110461640) (lf 86871619387416)) (node (node (lf 101716168319113) (lf 17181802604) (lf 101716168319113) (lf 101716168319113)) (lf 647243) (lf 16577896691) (lf 102266124582956)))) (node (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099466) (lf 9002803831672416895012) (lf 128655344099466) (lf 128655344099466)) (lf 8191291231262545068174) (lf 206715166064696)) (node (node (lf 13624500363) (lf 15839518828) (lf 13624500363) (lf 13624500363)) (node (lf 8855301943827363070096) (lf 8707800048277673082928) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9076798002143725928598) (lf 3506487)) (node (node (lf 3691192343) (lf 7010501416418004992014) (lf 3691192343) (lf 3691192343)) (lf 138001394393259) (lf 1925351) (lf 3408249)) (node (node (lf 125355869642884) (lf 134151828045866) (lf 125355869642884) (lf 125355869642884)) (lf 125908377215173) (lf 1080994218402152620) (lf 7084306415907579953182))) (node (node (node (lf 1006706695) (lf 109963377180726) (lf 1006706695) (lf 1006706695)) (node (lf 15906218155) (lf 1153049058962374692) (lf 15906218155) (lf 15906218155)) (lf 7583965201) (lf 141303352131776)) (node (node (lf 113810124972175) (lf 140753059438696) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957927) (lf 8781695115361749106744) (lf 101717107957927) (lf 101717107957927)) (lf 15101272217) (lf 3342661)) (node (node (lf 10330573028832560988168) (lf 1153051256509267982) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12953559213) (lf 15638241477) (lf 86871082516496)) (node (node (lf 57727112241189) (lf 129754318340146) (lf 57727112241189) (lf 57727112241189)) (lf 1035941177416278150) (lf 62129856946225) (lf 105563719991326))) (node (node (node (lf 40133852274697) (lf 116562057658446) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228210703) (lf 6789194546121779052586) (lf 4228210703) (lf 4228210703)) (lf 1080987069898670224) (lf 3522833)) (node (node (lf 11879456911) (lf 6493992579054663139336) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558553) (lf 1153051260938453072) (lf 35737953558553) (lf 35737953558553)) (lf 1826971) (lf 3473749)) (node (node (lf 1269899) (lf 93469494558756) (lf 1269899) (lf 1269899)) (lf 516127) (lf 16577781927) (lf 100065222246416)) (node (node (lf 97318121824421) (lf 134153572876356) (lf 97318121824421) (lf 97318121824421)) (lf 128107132035269) (lf 132507057856721) (lf 7822284270745919422504))) (node (node (node (lf 110511187435657) (lf 14966620196) (lf 110511187435657) (lf 110511187435657)) (node (lf 62125695639569) (lf 8707908131370195288106) (lf 62125695639569) (lf 62125695639569)) (lf 9003002017000365523092) (lf 3178789)) (node (node (lf 46730922074131) (lf 1153022668803866632) (lf 46730922074131) (lf 46730922074131)) (lf 101717040758936) (lf 1826975) (lf 3309923)) (node (node (lf 105014032031887) (lf 101166210285606) (lf 105014032031887) (lf 105014032031887)) (lf 106115691421873) (lf 1080992018976014504) (lf 92369177608216)) (node (node (lf 128105521225897) (lf 7674593222366639472676) (lf 128105521225897) (lf 128105521225897)) (lf 13893197963) (lf 16577880243) (lf 102266795671606)))) (node (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 8707691955289546227748) (lf 59926672416811) (lf 59926672416811)) (lf 1712209) (lf 16846315707)) (node (node (lf 1417361) (lf 2097363) (lf 1417361) (lf 1417361)) (node (lf 1378164162030886930) (lf 8781695110963702595632) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 729173) (lf 3244349)) (node (node (lf 10268893319) (lf 6494001589552452780046) (lf 10268893319) (lf 10268893319)) (lf 7010609527555859234970) (lf 1876069) (lf 3506553)) (node (node (lf 100616656707719) (lf 103365904662576) (lf 100616656707719) (lf 100616656707719)) (lf 116561655931012) (lf 131957302001836) (lf 94568603549726))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 6789194543922755797030) (lf 130304812916909) (lf 130304812916909)) (lf 62128917192721) (lf 3318163)) (node (node (lf 927820697673220230) (lf 91268592222216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 8560172059089269456956) (lf 105015777091735) (lf 105015777091735)) (lf 761883) (lf 3424585)) (node (node (lf 101715094446217) (lf 96766955749396) (lf 101715094446217) (lf 101715094446217)) (lf 4362592311) (lf 15906676901) (lf 92368640737296)) (node (node (lf 57728185999399) (lf 17181376568) (lf 57728185999399) (lf 57728185999399)) (lf 57729796874309) (lf 62129722695761) (lf 123155906297886))) (node (node (node (lf 79791760605869319544422404) (lf 14161084424) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600015) (lf 8707655929791062081578) (lf 7449600015) (lf 7449600015)) (lf 679955) (lf 3293461)) (node (node (lf 11879456905) (lf 1153011673687425032) (lf 11879456905) (lf 11879456905)) (node (lf 3825655833) (lf 1153052362329145452) (lf 3825655833) (lf 3825655833)) (lf 2056395) (lf 3359067)) (node (node (lf 12550660251) (lf 103365099356196) (lf 12550660251) (lf 12550660251)) (lf 105015911309471) (lf 7047274569) (lf 7822320286348798918672)) (node (node (lf 101716705222823) (lf 130855843250256) (lf 101716705222823) (lf 101716705222823)) (lf 128107668971721) (lf 132507057660081) (lf 116559507521576))) (node (node (node (lf 7379382255801213173892) (lf 14966669354) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766673) (lf 7010591507102250238000) (lf 106114751766673) (lf 106114751766673)) (lf 1540279456575832086) (lf 3309861)) (node (node (lf 1243039678052057092) (lf 8707908112678497615880) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 34638710399027) (lf 193520556802136) (lf 3309929)) (node (node (lf 999903581552459918) (lf 129753513033766) (lf 999903581552459918) (lf 999903581552459918)) (lf 141300197744817) (lf 15906726059) (lf 105563317338136)) (node (node (lf 8560081976655523119240) (lf 6494019616045590200356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7315628101) (lf 7852564565) (lf 1490998))))) (node (node (node (node (node (lf 1106053) (lf 123157785346106) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 8707628904894762926116) (lf 58827831877675) (lf 58827831877675)) (lf 12322920481182758551622) (lf 16443539668)) (node (node (lf 2885804043) (lf 14161477688) (lf 2885804043) (lf 2885804043)) (node (lf 132503030800529) (lf 1153022671488221232) (lf 132503030800529) (lf 132503030800529)) (lf 1777815) (lf 3162411)) (node (node (lf 14295441557) (lf 91268994875406) (lf 14295441557) (lf 14295441557)) (lf 34638576115755) (lf 1153045214564942032) (lf 3482023)) (node (node (lf 1315106069458231300) (lf 101166478721066) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 869299194305118384) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 7674701308757696561188) (lf 59926672416805) (lf 59926672416805)) (lf 62128917192783) (lf 210014909087806)) (node (node (lf 43432789811215) (lf 140751649669156) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 1153052358302613552) (lf 1499191) (lf 1499191)) (lf 729161) (lf 3440961)) (node (node (lf 12282159239) (lf 8560081961807954444302) (lf 12282159239) (lf 12282159239)) (lf 1548349) (lf 7315693637) (lf 3359103)) (node (node (lf 126455112851590) (lf 130853695766576) (lf 126455112851590) (lf 126455112851590)) (lf 5302198343) (lf 131957436268774) (lf 113260301500446))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (node (lf 3288686631) (lf 1153022670817132582) (lf 3288686631) (lf 3288686631)) (lf 123709085573265) (lf 3178761)) (node (node (lf 44533509398543) (lf 114358336749576) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802505322663) (lf 8707800059272789360708) (lf 135802505322663) (lf 135802505322663)) (lf 1007643) (lf 3359055)) (node (node (lf 972878684850667656) (lf 129752305074196) (lf 972878684850667656) (lf 972878684850667656)) (lf 34638576148511) (lf 7449944167) (lf 105562780467216)) (node (node (lf 31338833158153) (lf 129754989428796) (lf 31338833158153) (lf 31338833158153)) (lf 99135754527527676485877768) (lf 13577312604388730732592) (lf 105564391079976))) (node (node (node (lf 92919001325703) (lf 140751649439752) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703081) (lf 7010609518202224869418) (lf 7583703081) (lf 7583703081)) (lf 48933972254741) (lf 3490073)) (node (node (lf 3422724115) (lf 8560054936911655288840) (lf 3422724115) (lf 3422724115)) (lf 106115288719529) (lf 794717) (lf 3408225)) (node (node (lf 1810621) (lf 129753378816036) (lf 1810621) (lf 1810621)) (lf 1581121) (lf 128108608430249) (lf 116557896908816)) (node (node (lf 101716705222821) (lf 17181769832) (lf 101716705222821) (lf 101716705222821)) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 131952938975276)))) (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (node (lf 128655344107691) (lf 6936768495413189017636) (lf 128655344107691) (lf 128655344107691)) (lf 114912858300559) (lf 7852597305)) (node (node (lf 1663115) (lf 14966833214) (lf 1663115) (lf 1663115)) (node (lf 1080961228892078224) (lf 8707718983484380266544) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2023623) (lf 3326259)) (node (node (lf 1237015) (lf 17181032462) (lf 1237015) (lf 1237015)) (lf 138001528627387) (lf 1892581) (lf 3342709)) (node (node (lf 125355869667493) (lf 114360618450986) (lf 125355869667493) (lf 125355869667493)) (lf 1613893) (lf 132507057873069) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 7822257256844736544822) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8781587017975575740452) (lf 97318390292645) (lf 97318390292645)) (lf 5436416017) (lf 17248944352)) (node (node (lf 113809185431691) (lf 140750642372676) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437260579666835947542) (lf 8560226100085774745656) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14564368585) (lf 3195205)) (node (node (lf 10330428896601853558792) (lf 8560226076996030562318) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115557187757) (lf 6778560549) (lf 3473791)) (node (node (lf 26940786663461) (lf 104465550524466) (lf 26940786663461) (lf 26940786663461)) (lf 13490512007) (lf 1974385) (lf 6863008537417445982238))) (node (node (node (lf 7305658333200028598407) (lf 113263120072776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228210727) (lf 8707908129171172032550) (lf 4228210727) (lf 4228210727)) (lf 132505178546321) (lf 3375377)) (node (node (lf 10035389090457605750792) (lf 134149546344456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651826838) (lf 8781695128555888640080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056413) (lf 3539279)) (node (node (lf 3959644179) (lf 8707655917696434176020) (lf 3959644179) (lf 3959644179)) (lf 4228309023) (lf 15638257863) (lf 123154966773776)) (node (node (lf 57728186064937) (lf 114362363281476) (lf 57728186064937) (lf 57728186064937)) (lf 128107132035271) (lf 141303419363505) (lf 1376296))) (node (node (node (lf 92919001325701) (lf 14966489108) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695672361) (lf 7674728333653995716650) (lf 62125695672361) (lf 62125695672361)) (lf 9003002018649834406084) (lf 3473695)) (node (node (lf 12013723795) (lf 7231952413996934955016) (lf 12013723795) (lf 12013723795)) (lf 864792845495894168) (lf 1810645) (lf 3514795)) (node (node (lf 1288063580369010702) (lf 93469628776486) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1441187619047669808) (lf 1080992019110461608) (lf 7600770210677578252312)) (node (node (lf 128105521160357) (lf 17181818990) (lf 128105521160357) (lf 128105521160357)) (lf 876619) (lf 16846332147) (lf 109962706092076)))) (node (node (node (node (lf 2483101701) (lf 113263120072776) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 6936804524210208047140) (lf 1417261) (lf 1417261)) (lf 8781650092566125297806) (lf 2056315)) (node (node (lf 1187979) (lf 16376291444) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8781587024572645507120) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3178809)) (node (node (lf 3691241495) (lf 7674584203072756809742) (lf 3691241495) (lf 3691241495)) (lf 105015911276715) (lf 1990887) (lf 3424633)) (node (node (lf 3691323431) (lf 17181261866) (lf 3691323431) (lf 3691323431)) (lf 117111478853765) (lf 1080994218402152620) (lf 7822176178857304195102))) (node (node (node (lf 1543577607) (lf 113261912113206) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 9003074047650059616292) (lf 103915728511141) (lf 103915728511141)) (lf 62128917192777) (lf 141303352131776)) (node (node (lf 113810124955787) (lf 78074452492296) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107957911) (lf 1153049060304551992) (lf 101717107957911) (lf 101717107957911)) (lf 14564270233) (lf 3162439)) (node (node (lf 10330573028832560971784) (lf 90169885884436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 105565801365676) (lf 15638241445) (lf 7084261372214724771856)) (node (node (lf 26940786663433) (lf 107764488110136) (lf 26940786663433) (lf 26940786663433)) (lf 1646665) (lf 62129856913489) (lf 109961766567966))) (node (node (node (lf 40134926016521) (lf 8855446074954330406990) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449436175) (lf 6936768498711723900970) (lf 7449436175) (lf 7449436175)) (lf 1080987069898621072) (lf 3522835)) (node (node (lf 14026940559) (lf 6789140484234552836104) (lf 14026940559) (lf 14026940559)) (node (lf 4362543159) (lf 8781713156148537688168) (lf 4362543159) (lf 4362543159)) (lf 1728715) (lf 3359063)) (node (node (lf 1532059) (lf 96768029491236) (lf 1532059) (lf 1532059)) (lf 106115691405495) (lf 15503777959) (lf 102264245534736)) (node (node (lf 101716168335525) (lf 17181474884) (lf 101716168335525) (lf 101716168335525)) (lf 114912455598217) (lf 132507057856689) (lf 105564391079976))) (node (node (node (lf 110512261177481) (lf 14161330214) (lf 110512261177481) (lf 110512261177481)) (node (lf 62126769446929) (lf 8781695107665167712298) (lf 62126769446929) (lf 62126769446929)) (lf 729159) (lf 3195173)) (node (node (lf 46730922074117) (lf 7231970428395444469768) (lf 46730922074117) (lf 46730922074117)) (lf 864792845495894168) (lf 1843297) (lf 3342691)) (node (node (lf 105014031999119) (lf 103365233573926) (lf 105014031999119) (lf 105014031999119)) (lf 141300197744829) (lf 7315742763) (lf 94568200896536)) (node (node (lf 128104984289417) (lf 8560036937906308562980) (lf 128104984289417) (lf 128104984289417)) (lf 128656686538890) (lf 16846315699) (lf 105565330604086)))) (node (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 8781478931584518651940) (lf 33538124898341) (lf 33538124898341)) (lf 6510223439) (lf 16846250171)) (node (node (lf 1417349) (lf 2097375) (lf 1417349) (lf 1417349)) (node (lf 102816619585683) (lf 1153049059767681072) (lf 102816619585683) (lf 102816619585683)) (lf 5973385241) (lf 3326269)) (node (node (lf 12282175639) (lf 6936723447322287325198) (lf 12282175639) (lf 12282175639)) (lf 9224227824150620029098) (lf 7315726437) (lf 3539321)) (node (node (lf 127004935774343) (lf 107763951239216) (lf 127004935774343) (lf 127004935774343)) (lf 125357748953220) (lf 1957999) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 109963645616186) (lf 10134560903) (lf 10134560903)) (node (lf 15906250925) (lf 8560081975002093977638) (lf 15906250925) (lf 15906250925)) (lf 123709085573321) (lf 3350935)) (node (node (lf 927828394321764490) (lf 93467615510536) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505339063) (lf 8707746012778725933118) (lf 135802505339063) (lf 135802505339063)) (lf 680011) (lf 3457353)) (node (node (lf 828746454143238280) (lf 97866467393556) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362592311) (lf 16443547845) (lf 7600833256674315042832)) (node (node (lf 57727112241161) (lf 104466221613116) (lf 57727112241161) (lf 57727112241161)) (lf 44535120437257) (lf 62129722695729) (lf 131951999451166))) (node (node (node (lf 79791760605869320014209030) (lf 1004392885984198664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 9002803834970951778346) (lf 1450033) (lf 1450033)) (lf 1745107) (lf 3326229)) (node (node (lf 14026940553) (lf 6494001586253917896712) (lf 14026940553) (lf 14026940553)) (lf 4362543145) (lf 1663131) (lf 3391835)) (node (node (lf 1269909) (lf 104464611000356) (lf 1269909) (lf 1269909)) (lf 105565935583414) (lf 7584161865) (lf 109960827043856)) (node (node (lf 97318121824393) (lf 134154378182736) (lf 97318121824393) (lf 97318121824393)) (lf 128107132035209) (lf 141303419314385) (lf 131952670539816))) (node (node (node (lf 7379454313395251101828) (lf 14161412144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607917) (lf 7674674293757002055728) (lf 132504104607917) (lf 132504104607917)) (lf 1777875) (lf 3326245)) (node (node (lf 1243039678253408260) (lf 8781695088973470040072) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 34638710399019) (lf 193520556802128) (lf 3342697)) (node (node (lf 999903581552427150) (lf 134151559610406) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115557171377) (lf 16846282987) (lf 116558433779736)) (node (node (lf 8560118005452542083208) (lf 6789167521225479897124) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1495245659191197764) (lf 1675403390463279188) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p17692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8a5edc151023605ea5adc4b717b52cae22f8b5a8aeb13d42ba43d989ea0f6257cc4f315f103c623180f08a0f13c4283450589e21412281c4f10a0511d622f847488e3117c238441589e61052284c4f10a11105e2798416882713cc209441989e6106220dc4f3083505fe27a817e82f313d40bc417b89ea05ea0bec4f502f906061ae8180845f08bc5954be98136025c5f3c01316d604640a04bd1885e2f425d3c4ed174d2bb627a8aec875b0eb424a44c5898a10225f2c3ab08860f9a047c4a5026a2e7c0474645894a2bbc32286f097c713bc0b4810b02062e1e04b80128d8b13d45c340b18dde1b12056c0ad0162004a5f0c13516b218520b6c11302d92f7e393836e97bb03cc23946bd8e321af25edc11b00ea05025b8c61b16e12f6630a8b890e252f5e5b1861497ab186c1a48624974f13c45d34b8d8946186c1a68b8c97a70b6c30a4bd18ac6015c1c883c888d711642354bcf85be0dba5e6c39107892f2e08981309473014c09a48e386a62baa46dc1d311b91b3e0a0811f05e1195630a85a114721c6a328c6ad0ca904be09786630ca11b1e47f88db036a238a09bc7290d8d04be09b8479025d19a6334840b0d5a1b3a5e4c351178d1c0e2d185c50c522dfc3814a418d221a8a1b8c6ab06e128e62e287058e0e1c1248eca39123a095c5204bc7832e0ac25e2c34d17792efe2558bbe978712ec312418189ea04940ae81809783131c3124bbf82620b2e5ac861285930b2424982ca977b0c7c0b64bbb820e047c258814296eb13d45ba4b7186762dc25b0c16d16c20dba5dcc72706d92ede03a8afe976b13c43168ba69653117c594469b8e4a1a6a348c7290d212e46276815109ea046c25a8aed07b214141bb837b172205a25bcc4ef16f12ece04480128b97172c3484bb196fe1c4a36bc7290dae11f25c1cb8306dd2c9e22f8b26975f131c5bb46ab8d5a1aaa5bdc6a30cc20dac098832716f52eb639786cd8e0e1b325d5c61b06922e325d4cb8109f92e9e2288506974b129c5d1c55f0c292e561ab8331070d2e3e0a88b8e95e7022c00946ed89ea0d64579466b8d461aa439486ef0cd61bb45ca816c8ce72dcc08986f102da1ab433946938e321a4a5d0c131173f1ba4331c7190cc52df6276847296df12f427e4b5f867e2dbc5be472796be1c9a5cec08502d92e6e21584fa88e7117c2394b9981e604c2237c45f08dd2bde37786ec854303b4150408595ee04c2041c083000e02125cbc59f0b892e5623c84fc9727168c3134b91828e022401e8b6a971f13d41ad812502f52e3627e8b8b8dca2e2639487270c4915d60918574970f056c0568178970b13b40b44b838dda1bbc3544b818dca2dfe394872696fb0cfc3124b7b81e605a25bcc10702d12dde1a9862496eb0d740928af296e7129427e4b718c4a2dbe39387290d460daa5b6c6e709f92dae082810100252da627884ed0a091b4e1e486d30e4a1aea5b3c11b02852d9605380ce8ce31bbc3384b638dda1bbc38e4b618cd62d7e39486a28b3b13c42ce4b5d803e06125adc4af09de11c22abc08d163d15562ab855509291c3e2ab870e96b31c74333c6ef0ccd2d5e298856e96ab14d41e685708e2314c42cb42138afa023411a82128d3b154438846798d3a19e25a9c5e105192d462eb85310aa207842b74b398aa2078459c4b4f808a12525a6c5f105452d2e2fb82a28d671b8c3594b4984622d1e046820c968b11a41c94b43801e0a8a5a0c4af09291c3e02681a88c7f18fc3874711808e06aa31cc5370329172e3948712800b18e4002454b8a96172c2d3463b8c76001234ec7110d392cfe2c184e28d171c843454645826a19143344b3d8bfe03f4386c63d0e192cee0268494848300ac120818c9673011c0d346818e421a0259bc0330a86064a37bc50d0c7e1bda2c9c593166b15e42bd84e28343146c00981a10a36004c3058127059d2cce2f886009657075459981910a1e14445954b33800e00240d38b318a2a0842597c57d04210a6607382988cbb00cc2a1839e8c7b18f432e4b2d8a6e063a343c7210d0d2cae0d3800d04212ca62578b2789de11ca592c1e703192c8e019854303212c86294801b03112c7e2c082108b3b13ac25685028b331664288859c8b2b08f42ca4b1d8e5219aa060c54b0ad902fe05f800d01812c6e0a9815705492c66216855f15992c5e10081f90a6e15b258ac48108fe055435fc09509c5190e1b787170e321a9a320c71b0e3a190432186bf0cce0f1c23d813296271c1c35f4b1189e212cc22685028aeb02c41ec45738aea143c2b94b0f89e2117c2568494835f06e40d788d887b305440bc43cd87b20f3424a4b0d8b060842585cb0b0b8617045594b0b950216f45414b09864a2c1e30f861d0a350fa60ad801287c70fa424183e2960b150c0ca4b03814a2c0a2bfc3f309c615fc20d4b0381521dba580c15302aa004a57fc4b7028d2bf639286d295f70fb41ff4af987ea106a2d5c96103ce267a2d4c5ab0a2a16a257bc66b0e52198218fc6250ce21bbc3984149841a08440ab85830b0a138a09fc149090e04fa18ec31f09c20c7257ac5330ad92bce0ae817a95e312ac16e861295df126427284fc95db05440bd4aeb822e05b2574c4e708660ffa573c43d15cb129428044f989ce10cc047c4a509f1022e045808f09c52b8e2888ae1805e065256fc0ed0545) (ReplayFast.packedGroup 6 0x20a417387fd022a139422c83b9094a06b46258aef0c8a17ec2fe86e50dce1ba436b86c10dba198c01d8bf5174604c42ad80f708d20fbc02d863b0c8e14341d483f1084e0ffa1f7cc8b10520b9c3fe8c4b022a0b4c2528aef0dd2198c098846907721b745d18bf50ab61b9437386c10c8a17f42fd8ae9097e0fb41f786d70db600ec32b43b990522bbc37486dd0dce1b043728b7f163a116464584a505ce0b4c3fe811515e22fd436b8c190772121c64688e30f590ee61d2855909ca323c40f83b91921306641684e5083a324c40f844f08821d4c4128c1908d22bea649c41d19230eec0474c8f87ce01443224c8d8dda2f544054c8b85da1e0a644c61b0d3d321e243849107c902ce1d980b30829312e6258af0990b107c3d3434980ee0d225c3c09b170d3066272849918311c060ac8700990704843764c8182422bb263fc15102d131f62088454983310cc60c4c7b87da102a60fc2a306411c9609187248c9310b41f683a70c910cae223850682970cac2768c1f15d631ec0a5882909da317c61684ed18be207c38bc39113ad052e1c0816902961c5c3d64c7b89da11ac4054c7982a631761fb84e2983f13b40a8816907023172575c2e70ff911ae0ab833102d1021608b808515d50d262b5844f07c50cae1a482e706560bb407982d31052202c24e84590ffa1e0c5ea81150e561cb457e86dd0cc61adc30a8133074a156402883bb103e12cc1f284e9183d0d26195880b05ce0bb407982d30dee20a4415845909ca1ff43c181150c360d245ea869f0e561cb420e8afd0dba198c35b846b0c2a04cc1dd838f0ab201441f1881e98eb0d241a987a094d70864113822514d52a3610f8221151904a6075812898d700bc631c54103291ebe1aa834b0f5d2e762af87028e2f045c38b410d8012004408646f789461bda5c5c11317391e3625d84fc8def1274255878c8cf30f741e784948a9f153c2a68494865b19e4196469f971613ea30cc53d04860652195c2ed06620bec17382d306ce180c631833906b20dec63a89f101e61e0c3fe88290f5a0cac25581150bf617f43498c6b0d3e0ac430c81990ded2e865d084f898ef04540984c6385da0cc40ab80f30052043407580ed0dda0c8430b82ed05ce0b4c3c187fd0f5a12ac08a8c6316ed31d64df837b139131ce1c8846a96c72d8c27d4c7186422c3418e4c6f888a141a636c235165d31ae08a81310cc22c743488b7f02e20ac412d862a98d312f425d8bbc98cf0e042824c6580520432631c72d0cc604c2630c115177d317e259850498bb14141b9848702f5316e1d5844107cd316603c82eb023e2bfa595c39702162caa62bc55103553156004807c98a7168c3144c5184da168c2e24c4f8c360d2c3124a3985c628e2626c08d04212ebe5d786e498972d8c5774c4989ca13ea5acc0550abe2d625c9c34b1725311e0528170988b0d1c0a686e5163a2baa621c585012a0842349c6950d2619c439688e2988314f461fc02b0329305e2b385690a351b2e0a68c1689831ad433f415b82b602dc0bc43c78abe129c1f683a70b42101c36586cd078e1cbc2608622876b0ed424a4c05822e30125d5c0a7175530d60588730878f1b7435e86b70c2a0f1c08782d3186930f62998af51877145c3004c3995ee13f261bc5ef0c0130d602881469867047c0a34c3180ce04740a04c2f80ea04fa616c02d07392c16272849908560e445824c2b8c1e26ea614c073027d309e08d86c50aea2daa5cbc0a3018a2e5c20d4c258a860e8a611c6cd0dd5308608e8be6983f0e3c2354c1d808207ea60dc02d17fd19a608980a70cd204c2369c39109d21b4c2354c19974213ea60bc34d02d93056016839e982717dc56f4c118d8210125fecbfd0e5d303e2038bad0c45303605c83d8981702240504c098dd21af41e44bf388822fca603c44b09da12cc2814c05829a1c5a601c6cd0cdd300620384c30c452ffe04580a0975f2c745bf88e3975e238a5fec6cd08150c7e0528355063e05c25accbd116b22fd25fdc02300f92fe601080a1001a01f25fbc61b0c492f762fc8bdc97eb0b7430a4bf3875610525f8c1ab03f52f4608a82dd02692eae1d3840896db11ac57e8b6c96bb1b0c36a47298aea035c04b809b0e512c162358afd0dce13ea264c4c90e611ca61ec87258242004a0aec17902ba0d7a391c48707b11c8629f839e8c0f190430a46038c0e144c301471989da140a38bc61b068e2ef2383c3ed08111c0609080f08db3154c0d54305860a1b6237fc535073d1bd637485008de700c41cf46ef86a218a2324c5a1080d18ee00a80f500b618ec32446e38046009c23846e1824e010c24a46418952190236fc49b17a11ab62518baa8aff13cc2bf459580562c122bcc52f16b906de2bc8594835f06dc0d740e98d5a03a2264c6ef099118ee391863a8d5f1c8c35746778e4619da361c7070d85194e38386528d6f1c6435b46dd8e321c5a35cc7250d711b0639286c08d131c9434446d98e521b62350c6a10dfd1ad635086b48caf1b8c32b464b8dc6192a34cc7010d31196e380865a8a1b1c8428643a98e420ea2002c72100091436379850c8db71bd428644c98dc2132236cc6dd09911ae636f84c888fb1b6c23e46b78db211f21d4c6b70751195e35c83a881d3195c0744bc58c3605345e24bef8a92066a5f6c5330c012fae2f880ef056e)) (q (ReplayFast.packedGroup 6 0x1b1c0df81cb13f127de5668a930b6a2b3a470c8ff14a206cc51941af84ca1c0a0bbc177147e06bc4fb81c311c11eae3d58a1a986b321c57f4bfb84fa0e32047c053011d0c6618c84e28f8712c43e14a3f82ee23ac50881b3147d2f960f58b2c97c3065413c8192815f02bc1fa841497bb05dc3d58bdd1436073446c4bdd8f562842238c4eb08e12f562768a228e7f02ac052873e8ce712ec26386729747001c00680a0973700b45ccc53b07452e4e106820f00120642431c08d18d9217e42f886289ab135426984f515f60c82393c36f0e4e18a20c8c51103212d8e43a8881043221f257dc2bb06c52bae2a881a4956317ac14e48ad8aa20aec0d248a58a6e07c401281909147192c33e45978a2a165a432c5d70529217e42f88650386229242fc1c510bd174e2e98b5690c7228c43181cb11592abe0898be090bf074442f4a8b8aa6069253fc0470345008e011807e94d301040d14305806a016a181c3030609066e01c819a948b030c05f45df84fe18ba2e6c5df071916a62e685a8946f12646244a23896a1412474c1c5039623a250ac1390251282e00b8184940b0f5c32e46278b4a189a4f9c3a7084a1022471c4b502851cd601f81390e69167e2cf841a87430f6c29a80270741237e250850091a7186c5c944078e5e1cc43668af7080e11dc27d4473820e13bc258847108e614fc04d8097073e01d46108140915f2ac453f85bf155d1f2613f85a68f87041c23847ab8f5606c40e388e08f5723c40d98a448f4f1c1437541b98f9a157c3e4417782ee07140dc81d111a505de0bb81cb036a237a0bbc17711a91d0e3a18a691446086454547438e86086c1128a048e87284410f8a5a8e6b008c04046f5843e2722373c6510de1191e3e185610ff5055616d81548bfb00ac0c644bf81ee0bd2236c04505e90eee5058a37043a28521bccb630c290d26110894682ef06fc4f94155894615845eb84fc821f07a40c640ad89d612b428240778a9a1832022c2ed008a1e0a032c4a309f90116323882b094a2bac07b82e705a613bc022879f015a05443a184330a021b943748b7f0cc60d240878154808b2bac03286471056129402282d305ce03dc0bb873506f21ba436e8bf50ab21b9c360838f09ce0eec3d28c3500ee2f943d38c8515f50eee323882b00ca2bac27384a5008a045416982e701ee05dc39a83790dd21b745fa86630dce1b043728b7f071e10ac23680f302660eec36b84bf07fd11b657580f70ab62f543d0437995d6191c41580f706f2139c5cd8c3486f3139c27d842b086232143d288e30f5505560aa8130815b026c2ba80ac82ab03cc0b4837302a902b62fe80ac80cb03dc0228065022a13bc323882b094a0b4c32286e9174501960a884ef090e11b4576837302d10116323882b15d603dc17382d3008a01940bbcbdd0f3d019607b84ef008a0b4c1bc806502ee121c2578aed07b20dec01e88d100aa207a1bcc0f709de191c4158045094a0b9c16984330a021b943748b7f0cc60d24243810f173211c21a4caed0dda0ce45fb87f482ef054407b84ef0c8e20ac02280c3094a0bb4169811500ca121c2578aed06e60dec1bc8169135603cc5fd813111a2198c06486f480cb11c423780f30bf23182022caeb01ee117c17384ef115e11c4237810b020617e402287430e6a2bc40a8871316fe05dc0918065002505de3768bd50e89019627a8089011605f430b83390c49011607b84ef115e11bc2fc8471021603cc323882b094a2bac17682e705a60a0c1a481770f3e04a45788065008a1c740728af7083a199e27384fa82ef043c2fc84a50c261c4c38e8b7f15ee199c0998051015a0ce40bb80e5083a2f8e5e184fa86932bac1a4837315da1eb21a4c2e701ee2bac62584ef115e11bc2fc864710561294578871d15ee2f8c63487a506921eac273843109f52f8e2778471021615d41f448af85ce03dc5758487189612bc2778647105612941698be30e6a1d2457681510dda0dcc1bd81690e8a03cc5ea88af0e592f8e07b848715d62f8c3d64c6989ce2e6a457c1150dba198c5fa813307820eec45786b698b7026c1f44c4b8f3e2f8c3a14c35895e121c3d28be395da05442ba837317c5306605c80b70025304e062890e97bb30043d284ef17b93006252843900aa14045cf8bd097bb0454257864509f31ba427c46578cae1bf42b24bb3805e00cc2384aeb8c8e20ac5958aea975f13bc2374ba389ce13f2595c11709460d4c6348ae9975e13f2471c56b00ee316a322c6dd0cc61912377c58b0fd1191e07b84ad09d61414316864710591b6e6408aed02a2042c0918bb302f9191e16982e705da03dc25684eb0a0a1ff41bd859d0c8e111c21f8783103e1d4c2558b588c8f167420e8647103e113436d46458956191457846db904a1d4c59585a107da1bbc39786cd0816028c05383b90f59191e5d28713026e2dfc41285a1074e3002322cbdd0261100e1f685a1080630d431144cf899e1344191463b8aaa06aa30cc491024610541fa80128bfb0dcc1f445fb8af60fda2adc4ef08d5109e014802d08e102b664080ac87e31b3423e43ef8646304c18e43e996022f8a056c0ad077332040bf817d02460fa20aac4ef15da32040a88487024605f42388089005a004a036c15502a601b40328012829700ac30c40f7829603dc41543a9811202f207bc2d31916) (ReplayFast.packedGroup 6 0xb2c09941a18096067c587860d0c3a17d4190407785a603cc0508ca9001a0c741f782b9056e0ad41738495031a01ec5a68177079e15ca035c3bb09de3364235810b01e60cc40ab80ad0c5a1674035837d196a0c8c18e83ef09ba187430f8077013209e411c81a118f2143c48d87c9166e2d342b087ab17a20f444dc47ab966e246c229812901060ecc3d5804708351eae5a685610f5501de0568cd9077601ac1be833102ae13bc235810b196a0c8c30b862d19660284044807718d616544704b378f062bd617187ce92371e4c6458bbe8eef31ac32e88e080ef246c18f877700ee1cca18fc113063e1d4a48dc7930ed6044c18f40778b16246a035c4ef08d6040c085833102ae02b431684ad0b3a13c422f816b172a01dc04c8af517a201ac3e78bf1007e0f445ee8b37179223821e8c4f108be1bfc4708cc50a660fdc61b84e2807f12b4278845f007e0f5c1e8849511c22c262f686010317143c306406b8216055c25684f109de117c60e8c170466062c63c806b075e0804025819f092a2c242fa860c983b13c422f86ff0ad2238461b8cc518b9305e10181fb007e01ac31d4af5895a13c422f812915ea307404187cf17ba2fc60d181a5009615525a6cbbf0ee92bd632e88e1169a332a094c6ff187a238203bc10b09de1674278845f02d62ffc050861d0c3e00340948af517e2063403d81a30f9e2f7403b867897e3042c22f8bf1182e23842ca83d704052bd608580a1001a2fe457a8573031a068c66f4af58216117c5f888e10dfe197460e43bb89de336423580f30662055c056862d09e2117c04e809707760b4c1bd8af519ca05241f74ce5815a0dec27783310b3a037c04b80e1013a2b34235810b0c5a13c422f82e70ae606340a4831d056a338e0bb87c10fb2157c3a14af5977e1e4a1ddc4ef19b2167406f8097015a18b4235810b1826038404e8acd09e2117c5ca814915ea238432e83bb0fd12bd66628c6b198e2bd461b857319c3143c0d28cdf97ba1f3a3c0c7930f022efa66ec4ad16fa1c842384cdb814e31a266cc78319af044c5e2880a99ab202c4128a5d103d334e3f687ef14ba1fc2668c3550e0504ce2558113026528fe04a8214853f0ebc51f41a1853e0682202c3350b31100620084b90809333e2c589ba95eb080c0fc855115e91f961368702810b0b7404241af90321f942af842d035d20be1a68353105d33062d78cc08dff0f5437f4ccd84e62492665c541046630dc1924bf1998a31ac0508cc7001a30dc287853317e1304e04e8598906716bc317475d91a21cee60989aa8c0f181c468808500aa20ca303c75d0e76158c02c8606999318b413f838c9237029448d4cc789da13c40af808b09c6028422383f6998b144428c86009987029c2044bbf82262efa660c561037132fe65d89ba997b15844f148fd9462071c47e4a1d85c626f2479cab3143a072c4794cbb928e04b44654cb983822a6a65bc4cf08d509be1378a9a996b08c46544cb3847e1662658c5390a7611d2657c3ed083e16942038628995b158c3204667883e199a655c53d032932a604680a0979315040c946938d262f22653c4ef190b2ca4642466d8cda198c51c4ca589de138a651c289070d32861b28386993f313c3d84c1d983a080a64ec85100aa1d9a64dc42b08661d2264cc34b0d3d325e2c7851a983b307403e4bf7869a2fda623c113188d325630d84330d3d2e8608a8ba081d70544576817d011203aa244cc590911324e08387c309622de40168a7918222c02648c021070e0b3c06e81df008201fa647c5410c01323620b841b0756115a645c2e30f99321632e847497f712c45fd4c73875e31ca3fdc0f308d51e063c082dd0ff532065cf8b7298cb139c5c64b77820e29e4371c6e302811c5621687149483044c5e2472784d6168c1a18726898f0dbc52082ae82632c745bf8c64810b045409880850cc2131c5bf8b7698f3040c085801296c30d141b78b610d462e262638b8898cb0d145fac625098e05b25efc33b17be29425e0c0cd0c9e2abe58e8b7f178205ba384c4ab05c218522e3c4ab155d02c621a858b080a171c058870894bb0fb41d38bf4925731940b4492594262a3452e491b9256246c10f8924984300442318c7895472d5c298859694f31f0c258872117f5297e2438c2087770eec52f8227043229e252fcaa30442297a28ac5110a2a15c2617c11901e11b3e23f848b0285122625b80750d9e30ba166c48908c20a941664c7b875e013a63ac34506761e82639c3e707c214d41d14c0f89de12c46074761807a1ae6010807e886312dc0a0814300f20bc2030c435086210843b0405f88b213a435c400180be00040304c6d885a157c3694c698b4231863148bad18f5312e08f807318930bac0a34c11823a01a40a04c0f8f862fec29f8427073d2fee0838b2697eb186c2d08c0e97a312cc21f85028e2b13a45d2839118221c525a0c4470a06120c243841509bf137c0bc412389d231ca075c12301d6004a457cb0b115d28e62558a388da7126c36948e9839223a2546c21915191ebe63a87ae942b12ac5fa445d89562f42074c45d01d10cae276832a807f00fc50a410f804a043a567c09104191bb608d86ec959b13b45884471895a11c2528c61b06761892471c2e9023e238a51fc45f168127e619a8bfa8f8713bc3e148e1895a13ac23746c791c2))) (q (q (ReplayFast.packedGroup 6 0xb3c045854f00ee15b2167c2cd03f6022c03b819485930df40ef80b0853f0a7c5ea427d81322daa132c55f103d068602b842f0ac61b4a0b9c38702d60d92099c4c307fd03de1a38ac481630b3c1648609054902161c08c92804f041c3e182ed027e01e40138a78806300c441580850f05017e1c8842d0abe12740a6861b0c4a1cac396872f0e62017c35e87050ce20fac1e283c9074a11ec5cb8172810b04cc1c584ed010a03dc62f85af0162020c2b983e90ac2279a058c25f04f220a4274881f0ea602c43f440f7810a097c099838b09da0e1413280f709662f44281841d04fa068417187db014e0d5463441a182262f1425581a084fb12ac39e87650ac20b8c32a40f78b5e30b42b980f707e21f642b082e3137103de3ee82e301ed09961be84ed02d609e413284b317a2140c05f841d04fa02941aa890a84fb0d5413e42658b5e166412f83cf185a0e6c13283af0fde162c1aa89ca875f0fc41c8805503ee2312132c2650ebd0e6e42882658abe334207bcc9d10a2157c2e3408582660e2c2d784ed010a317c07b80830ae60eba07bc0f707360e32042c133022612ac1c584ed010a099416983d109662f44281841d0ea62f140d0c1a10fb61f441f685a108d603cc33443d185a616bc0418573185a0f441f8875f0fb209d402988c087a31f7464e85610b8d0f3e21684350ebd09960428133071613b413284b317a2140c20e839b070e0ce42fc82e30e7a336c3ed4265810a04cc1c58c2d04ca1d7c3ec827505c6266a042c133071613b407b808509662f44281841d07360e1c19c83cf08b213a42fc82dd07a22e543aa8cdb106d17e619c827d04da266a13ec27d0ec90f4608983d1178a336c42043d18eae0f443b245f587ae0f5410184c9806630921e7c76719b621521cdc33119ad021607b811309560e6c1e78387067209945e2883f172a11ac41a80f3010909960898265072226dc16e899f178a13245ca826d0ea91326136875684cb12ac3b38b590bea2e5441c413387160994099427d815631a2132c4ed04ca03842834265959a0a0c13e8c2d0b5e16642b984ed070a09941f887d90fde1584171858b156509963ee82e3099104ce1c58acd185a16bc099857309da099416984c907e2207a264c4ab0fba21442b08059085a0b2c30a8cad0ff6210a132cacd185a16bc099857304ca0fc43ec856105c6099c54043f18abe0e444e8426587e22b34132885087e32b34276833107e2141c195841d19a90fc60998af50b5e101419a8331159a15cc1c08b0b115e111c6678cd282672b342d780f7073604cc1c689f9080a20a440f83910dde2b2a099cacd01ee0e6c2d783cf070e0ce41f88851099220fc5ca809d106a16643f782dd0265132622c81130956053430d86250e561cb4398805f0d6e19c41f583ed074a05cc42780a3088e10521f8cacd01ee0e6c1e785af04ca0e441f88b95013a16644db82dd09921faa1f8c39108b210b408984ab139e2f1422388410c920e9c1f844c98b16274a132c42d0abe0e1c19c870304ca02743f943cf8b5e0cc419a840506ee207c414839110161bbc1a68abe87370e741cd865d004e14d4101438b87160f3c26484ed0f261ccc3168c07050a141c3c487750106178c2b18057120113261448792879f044c1c5825f09da13241dd83cf0ed6216c3ef80531472199458986530dbe214c2598bd10a06216420e8b64879f13b43168c070a0e020c2f183af87d20f3c1d7875e89930e2c142882c87170e2c3c143d1829a186c1f684c90c490ebe02988d087170eec1d780f705a620b408984ab09da18b46038507010610741f48cd7066211ac1c580f306720d5c616860707a21a4c41a45f582262f1442143e98e7a1f6402a88d087a30e4402c88f8879f158c02c8900877713b45da882c875f12ac2768cd706622e542358387071a03cc19c862d010a20f218fc2dd0ff90b2e30d834d17b102c62af8391016106862b080530b8d04ce2c58265150500fe04480ba806300fc2fc882b095a16744708b27083a04cc66c831f059600c43a980a504da0d545e04031815a0dec1c281570b3a00c437f8acd013a037c672877705ea07f41f4804d03410c7e3c18cd9026602b41dd837d0bf223842568b27075e055c0188cb50646185c18f43bb826633641c38b9506721e0c2fc84ad164e03cc25580850ff90ebe2ce80310dfe2b34070809d01be1ddc1cf8b9504063382165c0ad053f18b441641338b3a17e447084ad164e00c437f80ad0c5a13bc198833518ce10141bb882d10161bbc1a68aab0c1e2b0a094c55f158501de28885130c4101ae23a8b291962305201fc4ef08be20ac27884ad015a16743168cd90662055c235810b077601ac1bd838500ee026401f823318f20c741f7812705720a7c24a83b308a500fe19884ef08be13c4256859d015a18b40ab846b02160dec1c28077013203cc01f82f5123604a42b98bd107a104a616980f3169a1584308871b0ca6167420e84ad09e213bc0948bd1059605dc02881330e661e2c13a8b6485970b04161829f18f104a622f8453010605dc16082c318f20ecc24a403f866213bc22f84f1095a1674056862d02ae11ac085837b070a01dc04c82d301e605ac1738c7902522f4401f83af07a206840fe41298f0210742298129076606840fe805102661e14399878906a6157c3f241338956) (ReplayFast.packedGroup 6 0x140c222844b103e07c441241338da21b545bf86c302661892150c60b07590a7e2308609092909f61198ca8828b047c1758144810b008c042882a83e313a421183ed072207c436486c107fd099e2168bcc827b197409e839e810b02143c142658c86184a125c58507ed092613480cc83f7108c20441f1885e0fb45d541e5866605a20d8c2f3137906be37789ba83430adc24a41738b161d020b5c4ad16f9021666b881505c2055c08984ab09da021209ec53b048904ee16e87f682730a444d2410583ea0be207bc6a706dd038e228863081631afc0a44085868a2dec037cb1d16fe2fd202fc6b3072500c636686d4804f143c61d4023806220ac5ea862d09da12d428184f102d602c401182d305da0e141c0837b010a009c0ab846b07de0404082813b027a02345f3805f16222f4405f8c7b17e2118426c8c1e80bf15cc41687cf1052017c2298ca9076608cc0bb804715162fc426b841a80bf02743778715103d009e5ea8023010a0bb416980b109da12d4281841d0c5a009c5888bd1105a1f3c1c5856100bd009e4168cc1004e017e24e82cb1015009e40c8805094e0b2a011c0b109da12d42818bd5004e0cc40ab846b020a008c1be80e100dd008e02f84ed004e11ac082833119262f5431684b50a060e1c07b80e30046026409c8339083a099c3e7413981e61d440d0806916d5008e050800d004620b45e883df0f9e158416440e3804e0cc4649805f01ee13b42358105016212d4281841d17aa18b42788147091604745f8827d09e216640c68ca9105a04e45e887cf0dde0b3c07187f8827315cc67140f789da12d428180df0789017e0138331192613b4235810501e6055c05884b50a062f5431680f7070e017c19c805100f201cc033845316d60e9404c8089011a166409c81b103e220b40b981af18da1f8c66687488363166407981fb032a2b8c28785a7105a05cc1328a9b15ae092c53a41738b160d1a09cc1ab0762154c20d40f786fa0a0c037ccb507dd017e25a8147023a0cc464984ed08d604142818bd50c5a13c40b5805f0bea321c2b48567035607e40ca809914bd017e0a3811d0922122c2358157078a114c1d284e30c3e017c01f841a80bf169c2a585530401009e05884ed096a140c5ea862d09e2009c0378101020a017c07b813900d20f7c0f28173196620b40d88099002506c60c687cf0dde15840d888b10aaa06a20f2c335080a0b3207bc06f020a12d40a3811d17ce02645ea862d09e213b425a806f00be2c440a38107016220b42458bd1020a140c20e83c881c70b6c4dd40c182ee1f3a02fc06f020e02c41508105004e2f5431684ed096a140c06080f70132079412480e308a6202c1a6805e849301bc058816302e5017e3a988291016017c40f41b194622acc0d88a4e83cb041c0798b6b00c6092207bc5730b3206344168cc101ee0df437789bb15862aa415487fc81ef33043e786ef146232e455940c197aa18b4013806f020a12d40a3811d04fa15cc2cc818d105a33043e786ef11fa23ca037c027016213b425a8503083a2f540a1813f023a01bc5888bd107ae0f7c03887c3053e18b419a8377080a030441687cf0dde15844a840c18c0620b4377838b03ca26ec2b086470c1e03dc3e2406f896a050c08e813f004e13b428180df0d71009e0588bd50c5a01bc1cd802700ce09f403c8599105a05cc1be81f70dde0994561834f0ff9009e1cd80b100de041401384ed096a140c20e8bd50c5a13c40b58147091603045888bd1075e20b41e4c38b059f13a43778bff0c2e100c41240c1896a051c08e810517aa18b4276850309e20b3c1e28b6b08a60264248848b17fe028403b808901822be21e2c147023a2fa2167c2cf075f09e465042cf896a051c245810509da140c1678203032a2b8c03b8cc6859f12d40a3811d092204145ea862d09da140c278828308a62c041d282cf01422f8404481ff0db2106a1d2c3f516d50e6e0b1806e871720843a6882f19b50b3e08e848b00ee2dac1fa84e2825307e434e820280df009c0588bd50c5a13b425a8503028604fc3678c2918621244037807908a604a414fcb01170904a631684ed09e20cd41bb8405105a0e740b08bff014201dc044857f0c42145c2b681290dde09944a841298c061bbc094826503cb27942348ac8825320bc094881881632f5431684ed096a140c174811f1776238c0a38603020a02c4198815706ae2e540718cb3196a0c8c26e861f03ca0a7c0348bd50c5a09f4147429f81c61d84011845319220034021860b01421f2420d41e586ae0cc41748b95196a055c1918bbb023e31640f481f7185a32442a2860b160d02c6471810502020ba408f84b5028e13b42818bd50c5a079414f837d01c602c4020807f07be09f42cc82cd905a1f3c3778cbc853f07945ea862d11c6058c174829e84cf15841338702853f04140808bbb023e12d40a384ed0a0613c40af80df053e2f4403483df105a1f3c2b0827d059305ac05f85991952063437787430e7e24c214fc0df01e615cc011876108a600340218041059a1b842bf860b042a169c1248cc10f9e099c48e892704a2296a124c7510343209c3e681a11039079625a8bd509da18b447181050202047c174814709e23164625806705920a7c13e8599014232a404482cf03ca1bbc1328a751536092449843478fde31b43f942cf859a)) (q (ReplayFast.packedGroup 6 0x3bc2474489842e08ac4bb837f05e20be424482948a9f15cc2998beb0be215bc2a784af0c0915c6294801b00be2c822a6c54d12fa175c11f8aa2860f154418388828a9b15445a889b5060f0ad40d2423d927e24e415a8aea8083078c1f08485008224e411e8b51128d08f6436886f0aa20a6c1688b5512860fec4a040598a22169a020c1e307c212140c9823d0aa20164020830703491456482895f04aa2552183c5510a6615bc2f085e30aa20b044f083fb0a99010602c85510082225c44c829b16aa275416883fb13bd0b462f186790ae5010602c8b390aa2039c29281a5034e22b415382c1001a010435b868d0d161acc31e867505a20c1c00d8b21042e084428885150ade0edc2f08b450a9b227c44e8b5513ad0c1e43a887311762d5400a861101f90b4616886bd120a09544af42d192aa15345908989042e0dfc150cb53132d0a6e24382c103510a5e447888d0929016602c855116a20a5a07dc301137e0bf4183898880b3154428e85350a6614c44e989eb12ce11a400e80e7034a069c15380410d6e232c346868b0d6618f433a839301f6016435442978ade17844f6423d83c612141508977052e25f411e85310bae165c3614297890a078c1f082a112ee0dfc0c98953052e15c44bf853305e20be4153812b023e0b4414d86bd12de0c345a4429b8036039c33a867b0d16196c14d80fb0bd21194302457183c612140c9895300360a844bb837f01ce15c433a867b0d16196c35b82a705ee04ac32a45718326254c150897706fe2c8410b8b5313010a860c9895300361afc2b983b70542147429a85330a6225e44bf897d08d2153426083928a9b08ac59042a190ee21e42a68981070a178417c85730ade047c25b82a08a9b1b24178430185fa0c044c542098aee0822247c517054512160f18485032714dc015819283531c3c0d4804b0929121649e895712e21544440887f07c2078c24282a705820ad45aa8999133e123c4d485330ae219e44d0854d07f626922a6c5d31355123e29780e708d217ac35b868f0c7e17fa242c93d00361544440887f03520bd4007804b025617e45aa8571133e144c28e8533054626a4330899887c3078c2a683e10586069202fc67d08d2017a1f0c1e3127225c433b86bf117a00542a686c312fa123c24285730ade0edc28e85370a6a14cc4a9897907c225fc23483930d6619f45908217045625dc070837f052919de0f1897101ba19da35fc5e1130119de2a6867712f21afc364c38513011b0e2eb8b568d7f0a4c2eb85e312fa0fec4bd41e383ea078c4b8467787b619da0aec15d06c51af61108b208d7308f4432407f801a002403f407b801a002403d40fb81ce03ea35bc5eb05351aa6296801b030d1a7629181868a170aac285469b939227341ba89aa8d270b5463b46778a6a15c2339c62d18dd19a601e83a882b305640bc466588ca0e4461688c4882b111c20a455b820e156a330c0e708d217ac07d870d0bfd195607380f8807700ec02e46498b7216fc56e437989460de2323c4330c12191637380cc8a171a04345819b0a160a6a321c00d18b506e666081b90ac62072084c4b102121b8a28fc51f0a920f0c2de85648c4314bc33b81868c3f257410c89888c3b024410a461985d22eea309cbdb18fe0dcc5b3441382a2302c0bc43b38826105c1d980ba82fb05440be461192d624dc2348960876b15541da420f8b06083a304c4e70b4310cc27f417f823605740bf411785b6045a268c46d05e511ae0a8835919060cc423586db1255105605a8b41099a134420a849102f111661748bb6881b18a45d6840c82ff046c0bf442989da2ed2166c5a1134d05be0b8816f08f21162053c429059a1b9405344bf897e0bca091c49b0245181e06987608bf312dc60845858b0a28fa2fac2dd0c890f1e21083c68b8f048430c41f186aa07c22bfcb7f17ed1406169836e814f029c214857f0a0212f425c847702de300c66145c58872237a2bfc42909fe0b34372456d96fe18a22a9c53715c115163308663163a1ba42a2440998461022262c0530989152e57b86710a8b2dcc25e816c89af1294089835315d219cc25e8bbc898b0b6409a42cd826e2c74053817102de11ec262413b82761df2037c6730226128c03782cc84930294124427d805609f2253c43d0a01118632d86b088b312f427d443791f628b40d98a4c86130c2439544038916047457943ff89ce32ba1fac56117a50c2634d830887e308844c443ef913e138a027c19d009d0fae119836a87d310dc37288de87a32e2c5e584bd19010f3e61c86a887930b7c17087728467128c35186a916fe2bdc11943c58f4e17121d8c02f17910d3e1268814822f045c1a78bc6875f14ec29c846e875b18cc4de439b80922d3a1c5cca30c5e0e221bdc5db0b310dc600b818684671e3431241918056023411981910421033e13480ce817f02fc487434781160fda167c047017504c62518345022604c433982cd8dca2dbc5de42cb889a1672164c3710e3d09361b3802309ee128c27384fd0dca1bc45bf86ab0c660d1455786290b460934052882d0ea62f3c4d582870f9d038e16b82e10ef1021620f87068047008c042882b17aa18c4042882b096a13b4281844b01c6303c41441f1814a2aba071c085105612d4276850317aa008c071808510562f5401186310ea6021441584b509da) (ReplayFast.packedGroup 6 0xdc4110893b131a11a42c583fb104e178c4c743ef8a6a081a1b8c9470a5a097c23a89d300f611a4465837103ea01040d987ca86e332fc09f877e840f00b41cf8b29074506de0db822b07e106de4c9821f138d032610b835b00be06dc103821f01922642103c0c9138906de0b3816302c20dec0358b9b13ce175c298820706e22a8c0db857b03ee0fbc43688910d9e221c42e8469025a1dfa1adc05f042e2654110835a86e3175c388435b93d60dec4f842a58c421bea14ec1631275081e1bf81f50d7107161bf828a8193175c2cc40c793d630ac4f1407f93ce183c4de405f81fa085c1038b63038a01fc063816702c2017c59a859a818f153410d861e80bf059c02f407f90fe0864439405f82c601fc29d805f12c208644cf407f927a086449b405f8a7214c428e8217003a031c4d48957134601ec46081cb06e20f0402f407b88d2007401080a1001a032435481ad00fe01ec1db812b168a118407f40c988d2007433d867d0cb61acc07f8b4502560edc03e40c7842e16640b18cb10a7614e410c86110e9a032445d8021018d0326064829c818f085c0b18cb10a7614e410c86110e9a16640508089120a031c14ec9630bb225b20e2c20716c6085c07e887b13062554112898902c6059c0b0893b00362cd42cd851d0a6214e429d8991132a26340e28469030e19ec33e865b0d6603fc5a2812b076e0f045fc88be840f052c07ec21706b6101c44a88931326086c10c89c712ce058c0b3802b128e2ffc0508c63002202244f58ca7054a243461289b513a6039c2f5852b08d200743a680fd018a196432f88cb0d161ad4452829d168a278c103855d0a19101e10b8229044e08744aa887d131221ec015816302ce02845ff801118c6265429282a5080e2612152c3110bee0a92203c93b194e26542038c2513190d6e10b8983134a220443f82210446255c4ce802b02c6059c050893d17fe00442c6835a880f11a400e82ea86b700ac61f8c630a26150c4d4899f08d20074175899906220a92175c0e70bd62cf216bc575170d08ce08a85f483cb29e41ce41098a5e0e4c2608578819f008403e40718e4a1252018c2eb00622f6c19c83fe80630424018810700e2046c1ec80a317b60ce440b8821184e1d2c11981e5101e09a406741e5846601c401881071042139424c8bdb06720792119c0710062309c219874a819f28dc37886ab0ca2033c028850115fd042603881090062041c41080f3160907963768c891005042608d83d901460b5c5ed4031806220ac08d810904662f6c376807107b2028c19c82b303ca128416b88030c3610ac34f42d786720d6a0f2c10904660acc03881e50dda200440b8bdb0672169420f854f05ae101a159c4e510510426038803102360f640518bdb06720acc407881306b60424406435b8946109416b89f3026e1b34372872f17c50b5e25184c309721a7a159c0710062046c1ec80a317b60ce415982d71046206c2d283a707da103216bc0710ae22092159c07103cb046c1ec810996b617e41d44071806220ac08d83d9016e14245b5807117b6046c1ec810903ca0acc05a833908620b5c3a94109823613bc0838bfb0f86042411984310e410ace40a81e583ca2f6c19c86250e622bdc1598aef02360f6405a84330e990ace5ed833903ca18943988af7047b28dc41441e58dda0792119c4ef020e12c430941fb84660dba038c07117b6046c1ec80b70a1205445b58b6702820acc6178021002501c625b84b100e22dd401881fb1032206c40084e5047907ee0388b7502360f6405a803101460d6c25d861b0e8a201c21c81fa86b712dc258811b07b202d40188bdb067218943988af706b61d3c3a68c9b146d0d6e3988af70b8a0bae018882a80e32dd45ed835b02360f6405a80310672204c3a387ff0c3618943988af700e212c425b8811101a10e451b407197b60d6c018881302360f6405b850916d6128c5ba87ff0c360ce40a88b6702820b4c17582b317b21f1c6178563002601c440642d7903e0b5c2e28269170507ee13484fe806307ec01884ed096a046c5bb8828806300c40fdcc070aa100c615b8031088a1542018c2b702360f640518551103e209422883a700621d4a0f2c61b101500c61f681e5006207ea2a8cb910aa1079615b84ed096a046c1ec8bdb024603cc3098b6702820364010860701120bac05081e506bd13fe32284fe8ae30d0c1ff456f82260b845b040f78cc603da2a8c63117a9069e273841f034d0dce0a8833106b20dca2a7c34b0b4a186c31544378a9e27d40df84368a9f060c0e584368a9b260c4ce821f12ad142608e8c0c85af0b5c3fe448f8f4a0e443d4448982360f62242c11b02f107960ab81e4868f0d1c27143718a5a0dc2201c11908050f862f28290846f08dc5358a8d14ad08de5078a25043a2802087c237021d0f362d280a917fa188a1b9c4ed02d203ae01480ea860f0d5403742d185a20c1c1ba8373150d0c1e1688aad06fe2a42168c38106ee0e0c53e41a78b4a0fb42038626809b01340d342b7896a1c6211ec4a3175229420f1c6a3171219aa034c11d00d22bfa077c2d516bd01060f183e1090a01042a680ef0aa206941838551056a0b0444282d116aa26cc1fd89b081df153411e89730d7e03ba0c9c4b50a1103be0c9895310ee21e42b983b70a9e25fc244857112f214d41e6856f056e)))) (q (q (q (ReplayFast.packedGroup 6 0x6c45d801b0002259410b800301fe08744ab81f701ba00dc02dc025052900de000801b12ca000c10e8957003b17844b6400181fe000c10e801b042e00041e083bd006e007412081e703da230200ec95711760dfc00e807a806f006c0018037000203fc1de83c112c6085c10e8957003a07944b6403780020ef41e080ff000608742c38371006e23044d080df01f900de01b810f0c1e230a01dc16708e900de4d4810f119d007606e80e1118d000607f8003043a006c000801d0482255a00ec00101fe090400080ff0036085c00e8953004214541ba828b01c20712012c38312d9008604480d5059e0a2c5c78a7e803b000c2bb821d0036152400e8021117606fc128825300b5008600d800301ba008410b82511816241200ec01b01fe00740f9400181fe000c00d8001003200740f98025043a07a409b4025843a009446040018006087400d82170002152401b80010a92085c0c3801b0006087407f80010076028c2a3821712d20fec4b185d101c20a441ba85148077151c2a4803b033624144a9896901aa011c1d48411038b0fec4b1419b8a92085c0c3c1e703aa25d40158c630c1e25fa01dc549042e00da000c003043a006c10b819b000200de4ab89710056075c0e24001830e066c10b800103aa241c01581828003006c0c3819b03be06b407f8003043a254c0ee837b10e2149c1fd858b02c6159449b86fb0dfa04b4357864b000200ec1c9805d019a119c01b86d70c9d061e0d680ff0a4e000c00d808704a2061c37c86fb0dfa1abc325839303b2077c01a805d000a03d40f781d503e7058c49b41ef82c624e20ecc1ad0006087400d895712e2017c0ec80c3060a23020c3c1ad030d07961c183e083bf077c45e81d51175077e0ef81e912a5009610b8957004a07b40e2cc631336183c4d4419b835a000c2bb821d0036085c128825300b604dc1fd819b00be037c4d0419b83d2241401080dd181504de10b88bb1182079c01588c318c6183c467405b8a4e00e40c386f90df61bf4340850d0d5e192c0cd845b07f60e4c02e805b022a162c1fc849f019a193c32981370816195c23e41878a4e0d6a07fc003043a088c00d8587042e03244ce802b01fe07544bb82511212060e04480d501410416350856481ff161c00d807d019103e610b818c8007006c10b895501fe261c0018989005608a45928982800703fc4c380f9131a006c4aa824103da079c45f8003053903fe00d8955042e00ac6318995187e14dc307899081f3006c4aa807f842e165203ec2170bf9000e00a81ad042e006c4aa802b1306318c4ca852500fa1ac435986b50cb61bf4326807f130e04b400183c11322022e29b8c3e80ff06b40eb81ef12de26442a483c10b7e159203ec015042e006c4aa802b18c626542928b45078218e44c84041804a063200dc587042e06dc11382211306010445f80dd00360dfc03dc1f30515006e0c1837b044e08844c18041117e14a42c38431036e085c07f834900f60374010801a80f708842c382271306010445f818306f6037403f807b00fa101a03dc2210b0e14a41138983008222fc07f807b131e060c1fd83f080fb0e840fb83db17f6020a03dc34901ba022c03f8021042e028403d800d081a0f5c0f2807c81170d2406e8021086206dc10b801b8142059c43e808b0bde006c5f689908037006c0e481870cea1a2c07c8311066e261417d830f05320aa44c540ff8b0e058c0db40f98706265a020c2210b0e06dc02080f9053901ae15582e506ce0a42020c2270442260c2c381b706fe085c02081f5054101062c3818300820fc41108227130603fc082806a81ff161c1138221130606dc1bf804101fe16bc4cb86030c6e058c23840ff8b0e0fbc0c1804107e2088411389830a5203fc082c0e107f6263a07fc18307e20f040e58017036e085c0e281dd12de152415285648083088411389830a52161c21881b7042e010407f812b02ce058c1a4812d130e0dfc21c89950a7e04141f7846105e60be415381dd12de152401c8bef0d0a1a842b283b71829118629f802d10fa16f44c780e1186e2ffa21cc2270442161c0db80410f9e161c0db8227044201040b183490d5219d434080ff025a261c4c181f503ba0fbc4b7803917de0a9c10b8587036e089c110804102c60d24354867f0d42260c07f812d130e0dfc09582f703ea07741f7896f0a3e265c4c780e107c110960738ab08083058c02040ff8442161c0db829d0a5203fa188c311066d03fe016801701fe061a020c1cb038e06cc4c88041130d03fe33d867d0cb6192c00183b701fe11941ce40f9830603e2203c60f07dd03e61bd812d01e6014409f87828007017400180f887e310344b0437b92b608844c34371842e150461f435b8b161592064c95512ce088c4ae407f932a08844f5406b80be085c1ad852d019215641bd899700fe0dc4110837f02ce058c4f6806b12922e6c4eb83f100f611a42ee88d107c60f0440c437b86b6017c1bd81b702ce058c1c18349080e10342128630886321ec1108892884b0e0c2f28425185a16743194425980e18ca206c9d304422632203c38f08ea11a441443f1803e14b414a83f1035a1acc33e869c86930d2449d43f188d22d142af882686f7085c1bd805e86e31bd44cb40c9819206dc1f7816706e10fbe4c8822113c50dc610b81b702c60d6c02f83ef08ea) (ReplayFast.packedGroup 6 0x93e1ab8255123e093c490425584b2095451d4357925229241288a6686ab068c0d2800d1661082e105872480e313d4038434b8e4a0f621a4c3b708a50cfe1db839e8177030c05d432d8b020c8e1188c4c86370b0c24a4305842e32aa16ac2ad17dd028610b80a08597160c30e40a981520294055875881531cdc05487b28563113c18242a98b0a2cfa152c00113d10a46132884a831b00044e34041842e0a42017c041031a00bc09f42998bbe0e22132c5a5084602a463041ef98a62ec41fa41e5842e0864620895c83571bb423540db81b607920c2c017030906a61db866483331234201415980a210da082cb710f0d02ce1a18269020902be05780b2828f117c1d78592825f05640594105977206aa03fc11d00c6051a013c2d5004d013624a85550099006e13484ab05c20cf408a807f06de0aa413286a30d4e1a4436e866305621c24349801b0332148421281050d1d032e09780ca82e7139c2518c9482d708fc4f64109823a051a077c9c906fa267206fcc45094d020e2bf86e5094e11e45e24081810623d2013c33f094a0dac01380ee80870d542d1856c804f12ec1e74021859612b4275817303de167407084eb095a109c1658cdd02d605cc0848021004e1cd4040804316122c3a013c021059605ac2758bb502e6009a060c09503cd009e2b984ad08be13c40138b0903520302010c2cb19ba05ac2ce844709e200846628c37053100862ce80df02d6143c1658cdd09d62ed40b985730b3a111c256845f09e20c6c1ab833100421f3a0b5c59d088e13ac16582a5095a0ebc0b5845f09e202743f4831b0662190c18c431b8a2201dc14cc09707ee057c00841738b3a037c16584eb008a0a0c5da82990406197404e8172821313ac5da882d059616742238825095a0f1c40f4021870e05dc084802105860c3a18cc149046d0a6627584ad187a0a6415241ef976607bc5e48c8484df162c13743118856237a059c449013602d400985c709be02ca187c5ed0c190c261768c28860b026c03a84b717d211cc639430186020c1410f822513050c164ab821b12a90c064ae89890432267211bc23706020c1410d8229140d0c16509822313f90c0611b8a6b0456249217fc2ff142e298c10c8a7a85ff0bfc52a822513fd0bfe10f821b14190bee00089ba859f10b41c88400841b00044c94093841a2b3c0498178840b186c102834b0612313a166c34b06a21fd20edc1db165909ce3f482730ea50a860ab832284f302dc57c41cd84f21f3a0b3c31d16960c8a07dc16701f60a8417f89848387070c0e381cd1421070e54081c314350af608d814085571b9430442a984d20cf426342a78b6616ec4d242a591c21bcc0b541858a46072c0c242a3857a1252150c0fb13590a765e9829b8b96045a14cc5350a6611ba14ac11f08b10a3617087828497011c31d41f78d321a0a0f9c48b08fe051a0b0c4cb08fe038428140f182c6004c0b080f083df19741d8846e80b3143c02c401188be3292007c00f002202ea0f6c0230ed90176451805c83cf0c6c18c4189865a06220f2c5d118f9078e1a281e28213124c14d401f803e04220efc23917c9025604a824a83b312945d041d7884229720e7c4a507a1071620f87628013002404883b8837727bc4f085b313d906de2598b68835716941a18628833700044d24193839e072446a41878c5a11440c941838946186c64c417388e231ac4704167937e0c044d740c9836e032209cc4d909a6125209bc591192d04d62768672821f121c5b440ff866a332207ec61b0c4a2e0403240f798e2084428c82a281cf028c1ec40dd83f2315c101408b83562c5a03fc11500aa12a416a80f7026901ae170872680b712d43168b68807701a41d440378fde00ec01b8acd0b5e166402d87e104d605cc2d7813880b712cc2768bd118be2b343f0827709da140c3f885af0b520a44166403b980e1f9a01bc7e3006e12cc2768acd17a2140c20e87410fe20dcc1f687ed0c360f3201bc79d004b13dc011402196760ed200ec3570711006e08a84c480070544209802902d1000610b85870036000c10e8001003a008443988750192255c1bd896102ce058c49b8025066e00dc1878c1b01ba22ec09f812d0f0500de00d8021042e000c10e89570002258401681830a29009600d80210b0e0324001821d004a255a010c01d0002000c10e807f133e26dc10b802b18c627545f2860f13a100760008003043a088c00d8587042e007406489c1133a079c591401d803a30fc12085430b5500764ab803b06fe0074482802112a6094c4b48037052100860ee8020803b028c00e403b81aa241400ec01d120a09444a981dd06fe0a3401bc5cf12d9007612b89688003000c10e801b042e03fc0008037003a00ec04589a28077079c120401d92ae25941bf81f5003a0a3201bc03700a2000407f8003043a006c10b80fd12ae0dec4b2810f027e00ec4a981e107f6258c2f180e100b500ee10e895700320e3c0e28937025a178c070806b12b2039c308803a81cf14cc599406b837604b407381370d2e085c0354137800a241459c89530376142a087c16301fd00160438035000903f601b800101fe01ec0b182170056318c4f289b900a20e3c4a2813f025a11a401dc03b0efd01ee10b808a806f000407f8003043a085c01b807b11822f94464407b842e229408789a2806f)) (q (ReplayFast.packedGroup 6 0x29043ab87d102aa211a0acc0df05d2069439987910f0e1dc4041879282ab28e45cf8ae681bf011417a833501be2fec3e18b79020e14fc04f8c150bf22c0206fc15905da069404e87fd0566055425187ad105a037c3a941558f8a1fd40aa880884bb128c2b08bd7094d096e36581130cd906960d283730162069211dc4f703d9069611d882a834706940d185171685095e01187bc8483008c3cc423b84762e3c376846c84771eb4183823b05d21e0a047c4e7011d08ee3fe8b2b0f59023e219808e845b0a6c1fa422189de06aa107c3c509f9082e27e81ef83e21b920f1c8d30f7d03f616680fc82771ab43fe412f8b622a5a057c449025e124409080ae825f02d4362812e81ef03dc0b340d989020362093c49b04cd038e071813a809f049c02740d381a6026c04b834a83af0d440f741b584da1cca0d8c001139505f61a2817c82ff10cc0c1417d8d46078c5bf8bc2829300044f640d988fe05241078b1480af06d4472401b80ae006c19881b701b21d4c5d3832b105a207c41281d71015036606c801b17a9036627b802300ae006c5b48335090e1fa43d68b8f15da08bc19c826305a1015e00d8bd500ae2052054c3270151015e02b881509ee008c146801b03622dd43d640cf888e2b1a059c24d0f59006e059834f00361eb202bc32700ad006e01880b30c62301c00d803d08a21054105804c807b033c1ab8007007a0d2a059c62d105a0ddc00d84f702fe05640be80d9016505fe19a83310c5a0e041c1817f080a08845c7822c845f0c7c3c1422d8dde1e0c139831f1505088666c87ac82ff0ddc5ed80b189ee056200dc0b1066a0ddc0bf801b080a20b411086ef02c632ea110c4f70f062f6c0ac41dd896a30ca0d7c72515d901de2888077184105fe058801b070205fa06bc0b301ae05f20bfc82d066a10140d741058876157c02a8641174903c615f82a28163006c3184037888a0ce4148401b8c5a20540828031020a006c316803708a215d438c80e50166121c044809d01360cdc18580f0806f18b4146832701620ccc01b40b1851a0cdc3f48b7505e602c20b0c11f1891056601187ac820b18b41a787ac8163266c138875281530a340824057851a00de5b8880a8037006c31688148037179401b85e10bb618b402b80d504be0adc0598339180e1d4c2d780a904f61fa4276850308fe02cc19c8151056e13c4193836d0d462dfc52886250c2e02c400089e313b6232c1e18789107e006c1ae87fc8153097c193828b06660f241b486a316fe294440540578bca097c02b828701520c9c0ee87ac80af1794316825f064e05645668719092e05fc16f8057059218520acc2b704be0c9c1458333079202a40ee8b710f6102a615b80a8816713b457684870a0500de2f2862d006e013427b80230f69013627687230a0500de01b82870bca173c19382b709da0584603804d0a06121c1ec8159049a02cc02a87b683bb0d141b681f10d4502a6054873882c313b42f282b7006e0a1c2e7804d0a06121c1ec8159119a22dc12d88bd03ba230c1708b02816702cc3b740a98ade1cca01bc5e50c5a00dc05482b705f20f244614159849a1ce2026c04d083102a631687c70bca18b42e785db0bc200dc0ac8c0709da140c241848708320f6405483151171056614084f109da1c6423f8097029205840ac87c1031f0004465417f869e1e6a0b0c8ff1172095c47341598e322b3424383d900af0d3c2b187b6809b105c24184cd0a0500de120823b0c5a0a2c026823b0bca17842ed84f1006e1f042ce816109da2b3404d80970fb20e740a48057077e276202bcac9145608845384037809a17942f085cf0c5a00dc51981c7156a0adc17c4037959a013411d85e50bc2176c27884ed0e32167423f809b012e0e740a4803700ae24ba01bc4f109da025c0a48159062624b41df803682b3095c1b7405784ae29ca026c23b0bca176c316804d05161f04278816109da025c0a48b110b3a026c3ec83c30782258c1ce8a6f04422b1a026c1cb03a6015c2f085cf0c5a01343638a1f02b20d0c514415985762bec0bf82f6809b072c0e9823b0bca17840268159122e286412b825d1406289c15d8354809b072c0e981bf00ae08ec1e1818f0c5a13c40268911122612d417b82bb068624520c7c25f064e095c01b822d0d121a941a1836880af08ec2f285e10bb618b40c782a516460f8c11780570fad08be59183e305ca0c54186892f04ae096c539822f14990c36591830d12620fec496430d9646095c12d825d06de08bc5c9830d14950dbe53a83fb14e10c562b18848854b063c11d862d0fc217942f085db06de05842ce82e5054a0c4c12b825d062a29cc560830d168d0c4e48c893104420c4c491431584ae0c5453a83fb159a30b4538431582c20c4a172c34f0b4a1e5420a87d2854b072c1b889170626095c501404d90d624444898bf105860b04026418f847618b43f085db0b9e0b940c7851106460a92172c36f047617942f085db0b9e18b40b087d706ea0b94189c4f1168e310c18a831309da138a1bac7e106ea2b5c1108a3286eb072c517837187862b34424436f847618b414542e594ee072c50441f783ee0b9218dc2c106350d7e0e287688417034c334415d87720574105835e86b723dc55e83c315750d5e0068c5484b317b46474211842e084212ac3b708ad015e3ad80571091) (ReplayFast.packedGroup 6 0x14dc2f34053842e014a00ac0150fd103de10b80f681b3085c06c4199842e2e8a0aec15d0fd105ae0b587e8832f085c5974093842e024a0cac217168d04de09b87e88007085c0014187842e30fa0c1c217188504f609e87e882ff085c3bb417d842e32a20b9c217163d05b610b86ee82c7085c6354155842e2b820a1c2170aad04fe12187e88277085c0ca412f84721fa2095c23f0fd104a611a87e8813f027c3f4412784621fa208bc217051d04062c787e881af09ec3f440d3842e1662067c2170b35022e0cc814280cf00944ce89570426087c4c1404584462962012c067138e2574113899c804300941dd804500422b34616842909ee00543f4858b085a022c1c880d30d76157c09383a70046166406787b881a71b04167408b808a008427b80230f7500960228acd004a1e92022c0d706b201cc01d8575171e2b3421480210036003400a8599008a034c2fe8ae1097e143c04540e582da03940e481cb11e9039646d8a2081c300542fe4045802a01143f440dd802a03243f4409d90162e343d64099803620aa034c0150fd201a403fc96d043e265a030c06100fe108c030835e80ff215c21981c480eb0ce41f5407381aa03840264063848a08dc3f4405b81321fa201dc4ed003631fa006c00d102a00c4059402f88a20ada00ec09d0fd1003600682d305da0ba43e787fd005e20ac01d80310f5a0ac440f83530ac6007201dc00d005e20ac251882d05d21ff417687cf0ac22f4c38986910062045c3d6402f801a0bb43e780150fd2061c5668599105a06e42b9881f0b1609bc0708b18801b00343e780310f5a00ec3fe802f105a11cc414849d045900be02d882b051200343e7803b0ffa065c01887ad002a1fa4130802f08e620a424c829d05b6283451e8a6911d100ee5dd8829052a207c24d800d0f9e00ec471813f00ea20aa01dc03b1776018c09f81dd01e620ac4148295160a207a006c01505060c24039812b0202003403f819d170d003603980150b2a0a0c184812b03b630d440f800d0077025c5b5400d8612041c41480f3001a00ec582882a80ff01cc1848283040601fc09480e502c6173203fc07306120a0c00a87e901ba003403f816302ca304c0f98481063104ae100855303f101d60288075103e158c18883910856302208fc359099d01be037818c822b028c2cf41138002271c4c481e5133904160be836a8103097c040808281ff041c63f40df920206cc52940b9915222d40e58868814f029c5498a9b0b662a72053c0a70b7a16dc55040a7825e2a52041c9f70b76170456b40818b72170c569406f8336086c106406992da1a6c10c899680cf019c112822b1349019e4ab822912cd014e0488c43161a138a022cb47046d0076215801c8087010c1f44015813a005200ec4a306f212ec5ec4015802a2e3c3d68025003900ee25a806716d5007600a8b8f066a011400e8257094620b413f8387172a0ce401d861900d20acc029820b02fe1ec2029c75f00a61d5a01dc03b01be0aac5bf806f193d01a619a8045003a20b413f8387067200545ca8b8f04ae128c08f8619096e01a41598143007e1d4c0408c950f61020603480a7104a0e945f940538856060a01dc739060e1cca00ec015171e0cd402285af0c5e02e400e8a1d010616bc3178015003a2e3c12b84a30c320acc3a9843d09f61b945bf817303c61ec200ac7fd008a005407f808109da0cd404f803b025605440b480f301320b74255875300a6044c01e8115185a207c02a810511de0e4442d411389da011407f84b317a2140c2d4811310b2168c022826d03ae0734542403b827600ec5c887930f1206d421a8351173900ee2768bd10076044c3c5413b97221cca08ac59d02060534229403b80761222089c35104c902063d680250029014e0958335008a06dc05c81ad05b2014c04040b9808a07341c64015827613bc0e38335002a054404c81690442027c0aa833902261d3c1328c79069602e4411411381be1ff407982dd0226139c07e401584ae00543cf8015022a0cd40aa833900dd05560228154822b071c3c24015827613bc23281a5002a1ce460087b7095e08cc27c4015822a0b7419a8045137a18bc13f8387067215142a581cf08ba1c7434a8015142a2bc4157852105d506960e38b2b0ee104ee0e38045027609fc0e6862f03b226f209dc335008a0e1c0d2835910560acc09d880a834b071c37b825705660694399875509ae1ce20ecc2e305b61de20e3c1c7066a01140f8827f0c5e07641c441f1866a01141c381c703b300c41b241c78dda156c3a9825709460acc0d2c20b0f590426154821480cf019c084417383e21d4a0b6ca35156e071c480401d808a0cbc00e415980b2106a0aac299070d053660c834a811f2cac3fa4045808a023a089c7571062076442240df8e661e1c0b98790811f055402287cf013a1eb40a6808f01be0ba4632811281bf053404781ad01be0bd2089c25b03d9037e63280de811f0694169815905d21e1c089808f004505660d288311656008a0a6c1a50eae0d3430d814d0c4a1cc43388c050eaa0ba40b6873281bf037c02d825681071e443c3877101061cca06fc0df00622e3c2684155971e00c417a40df813a037c17387cf01be05540ac81a50ea6202c12d87ac82b30ba411d415582b2037c17381a505a6095c0aa87390f7e09743cd41558226))) (q (q (ReplayFast.packedGroup 6 0x1a60138068800f009c0034039804e00e2052c02719250126013804880a7009c0294023804e008a050c02701f5027601384d4812b009c5bc4063804e018a048c0271111023e013888a810b009c190401b804e0c9200ac02706390006000805f002a006c0b689ec80ff20ec16e879080fb00043184077812205d40f3810880e7009c4e3406f804e01ba02ac02700a901960478064804b009456d8ad90b6a2a7a012c649154a16c42df8aa68043253c4a6822b1295003602d8c790091002e56a8ad10b7e2a62000c00d011a000400a80270016009401580210a2204ea034cb1b02d203b4495406591e223a446b406184d6017e001882c80bb005c02e8a0a800f13bc003810b009305a42138b00808b10cc06886530dd6182201fca3513f606fc46e403989b6136419183248027016c009402f804e0c0200dc0150023000c069400f83a6064a004c027001100360008027002a00260088112800300041be83850706006a000c00d001200041c18015005e045a006c285001a18ba004c383002a06540048015011a003c0c1832d001a03f42f28c8d033200fa017c5db0191003e001802f001a00041c1801508aa0184007402f801a176c317400d8c5a00041c184ed002a32cc00680dc8003005402280e103d201240c78383070a0df402280e10092017c0ea81e903d606b400a806500d2088c17d897d002a06c401c801506ce00040174069809200541c18045031901960228049041a005202fc1eb002a083400a818d002a088c4f1402f855a07dc017404980560c1400a40018092058c00a8001018d01260008cbe808b09f41418190801f258c4ed822b138500360ca81570091002e2be80208007003c006800b00060054013801180de0044112821b02962552008c983043e052c4ab400f808a002c013800f063a00442fb82a08023009c022800b001e0c740088adf196e000a007c003050a005403e800306fa0ce40058068801b0114005805f0022000c00680c3004e019412f828501de0c740d1824f001e055c0b34065804e002c0018113002901160018015001600341318045004e0192022c14b000600540058073004e004402f87af008a0a1403e800d04c60192039c05f00220d92033c0270049002e0018015001a030c008802710c602340ca82110a22061c01281570142002c07b837d00a9017e01380030012005400682630186065403280e1050a017a032c0c900ce176c03f89c88023000c5c780110f5a000c00680a50c5a030c09a80be8023095c3d6800300221864159806503de0036006800380062052006c753085200340138073015e2e3c2688ca3067220ac1ff882480e701cc214825709ce0272039c0270852002412b800d00231eb418387828013320c5c78151002a06ac1ac811f001203da001c00300221d4a036c1cb114d00460598031051a0044134834303f501564e489ed045625b2029c0950bf6018a001c0b3002202bc001882510160cec30d81a680230044415400386ce000c0188b7509a20d9c07183ac809b048c5ae82ce809305a4014817c807b009c4e4403787da107c1a080ab010a05c40b7847b081100be0de82d4804713bc07f40218422005200dc021071500461b380230162000e0ab84ed003613c401d8003082a2dd400e8451005e01cc38c804d08fe014c07182f300220bfc28785110b5a02a2011c4ed09e2008c01d81510006105400e845100e61c6406c847f05ae01dc0084023809200dc01e84f7004611442ce801b159a30b42768a510e561cb457e86dd03da1edc3dd848f0e12048c2ac856301e61e6c0b4801d00da0ca41ad4049806e13dc011876d09ee008c170803d17be09a439c403d89ee008c3d04037805e000c0584011803613c40aa8237166a033a001c003180e207a001c753006200440018037007600a40798c07007a012405180c10f0601540d440c18f1e10bc065404982a21214086834a80230414001803b005213b4603801b09e212b42ce84450bb21794075810f01420124008813d00c60964470401188be0304008410f8036016c046817f00c504160018037007603cc27680ad0a0a141c5118487083a0f6405181050e9a043c3c780cb80aa0b84065410f815a04146038818820b301c082875f02a213b4282848702f60ce46378c0704ca213a082c03b0052301c056839d0e2d000e276801b002a18b40878002806f1d1c01d8105109a03ac01b859c820b301c4248747007603cc603810509d2048c1c880eb067204ca082c42f109103f60c18173076502a629e819a814f02240238012810b2c74372866f0d9a199c23b808481330704475408f8386023c0e58a0c811f07440e14075886a20b2013c099004e2054198880b011e01d407e87ad17ee029c398861915ee0acc032408f81fa1eb4054808e81fb202c03a8b8f015303f403a8015064e12f41024075804e2052024c10b08be31e41a5804900e1009e0ae83670036009c12687ad00622dd426883ac804f05741938027015200c43d68c750209009e0ae8327004e04c45b887ad0fea049403a8aec82bb0b8405980310f0500460a884f50b0a00441658179024a0572053c1a5014e06720d2c7ad066233620cec7a3060e1df2053c7ad02621e0a022c0a7008a2a3c10d8a6c808b08a402240a79572299c10e8a8881071c940bc4081814e02042df80828337) (ReplayFast.packedGroup 6 0x1e4023c13500020202007c015001e023a021c0b50115002e032800a807b2ebc470800f00ad00e60fa807680672c7405f4031819a028c041400b8016023a007c00f00bd0036006805e8017002c02f402d80ea017a012c04300bd008e026805e803b083c02f4007800e017a00dcc5100bd005e2c4805e802b10b402f40138236056c0ae400f8b5e0552006c5af0185002e2d7814a800f16bc0a34003830200c2000c0330002035406f84ed00fa1412000c00f014a000400e800300be03b402980d901962cdc5434001801a002c01980df022e043c08f801d001e001c22f84d10002000c0fe814b024e13cc06980f100290036019800f003a045c005811f0406035c0a584f303fe04cc084845f021e037c006815302be2c0405382070096013c0cf830f09290036019800f003a045c005811f0406035c0a584f303fe016c277813308be043c06f800d081e011c05384e318f202ec090870102720b14125400d8066003c08b800b023e080c06b80df021e001c006804f045e032c4de4007820e0514003400f802e008c00b80130092003c00e8033022e037c20e838f048208f43788651028203cc04b80e104921e5a00bc05f106604f428e8513003a00cc08b841d0016006c034816500be00f4136896d11a2252400b806306860622011c13d0a26016c0168033022e037c52f814102c22b7c00dc003003a008c07680490066047c087811701be002c00d8a4509e604f402d81270a2202ec02381ff002a032401c80908037000c00e814b0046012400d81270192005200dc0030046055c019810f027a049c00d84dd02b1008e0018023003a00cc08f81170296016402f84110196009202cc0cb0eb90126001801d029604f40a88033020a01242458463183205e2024c059001600cc06f8117021e047c00e802301960414024815104f2020a031c82b019e1e0c022812d01ed01262088c19016e024c03880ed009201b40ff82c7058a018a036c2b9057e018e0758700809301c4289818a807f033c19e87fc8047008c01f80330262032a01fcb9b025600cc099845f004604c402f84f30a76007408f8117001604a4277875d007e012405381530b2501260fe805314c2290c1298aa6804700b45cc845f003a002c01980df022e047c0a585dd0bb200b45cc875d148a13d40808129011213bc0a88023017a0d1c023839b03fa17cc09b860b01562cdc5238a65048e2a1a01fc0af01b61724031400f803a00cc08f8117001606b401f801d0066047c087811701be002c036800b0066045c08f885f001e06b400e810f01be017c13a80a1115622840e58860807f05dc024803e80db06b407685e501ca02e405088b300da219a050c31b17e100ce019801c812303c4063403380060554019802d027500ce00180908017000c05080cb014200cc02f812f003a04fc012800b015e02b2005c435001502be208814a815b00cc02f801d027e02bc06280ad086a281456a40c58b7e17045688933140a031448040af80be04bc00e84351532281439d88ec815b24d4062890281431324048c07d015900ce2a18033067e047c04a801c80eb140c047843b0139004e08e81190025019e0a1806e80cb000c03a4009811e02444d5806700120194217810d00e90026048800900390246048809b800632ca048c09500be024400e409580be10d4047409183760cb40a4408f93c20216001807c80ef000c076406580ca017a004c07710c6002203bc06f011a017c0b9808480cf017c03b8053003a0044033408b89da02742814077805603e403b801c810b026c15389a70b8227a200ac0a1002a00c2000c2c3056a0aec1608139052e000418d84db0122220c042808a80030004047888501170bf4018406b89da022a018c0dd00be01ac018408b813a038a018c77b01ba00c412687a0809317940764007820e12c42778049012a001c05784e10115038e071850282bb14245b540c381860d220aac0c304a9052e0618454817b030c05e40ed818603b2089c1130ea5007600e8752805f00bc3a940978932025a09ec02d074501ee03d812a82770edc1ce413587ce207a099c397103d04c6220881e823f0f5440f411787ae207a089c443103d043e1e5881e821b15ac40f410b8ace207a084c395103d04161cc881e81ff15a440f40fd87ba207a07dc3df103d037e1e9881e80af12bc40f403f807e037c0e5805681c7207c226875281ab112c40f40d385720682039c32900e501060618040816b10fc40f4099896e207a032c9ab13c2170c4f3400f80ca003c0e1809911b1026e4ed89dd0b6a268204bc4e516d9024e012805e8083000c020407380220304039408187ca207a03dc5d501a501de02f805384ea09dc071402f812e026c0d7834b05ae035405a87290e4a0074029814b032e00ba029c053030e01ec28785110b5a020402f405388c613d4029806300ee024c18b81650e0103de5c18ae481df0eac40f404989de041c2588c3100910276259881e8003000404e40ed80020a4a071c0010f8d038600087d481bb00043ff40d980020be2067c0011029032e0008634819300041b040c780020d8a006c4ef001903060b6805e80f301e440f40bf8682311a059c001000602ca009c09f002501060008040816718dc01e40af80020bc2055c00105dd02a6014834a804f000c3174021804e0082006c0270019)) (q (ReplayFast.packedGroup 4 0x441587ad000a2092004c4ed013a02142824005806e033a001c061019d00060678009016a00040898269004e26aa000c0090226010400481130022000c05a80ef025e049c067800104d2107403b81ad0092004c059802704ae05ac4eb89e7113625b44cb84e70c12191c00b801907f2007c0c286e50de200d4043867500ba1a1c0028209022203d40a7830301d1004e06782690086011406887910066193a008c0cf001202d408982690022121c41580e70c8d004600480b5004e026c00880c113d9004600180ef008e01440678009016a044c13480451055000e0678009022609a405a80ef083a13cc2ac80fb023e03f402580130006013403d81df00aa01dc08580ff0022049414f8601007a1bdc415851b09ce191c00e83f30229004603b81e1024e00e4067826913ae05ac4cb89bd13020ff403f825109fd000e02580ef0006016c13c801100cd000e0678009022602d407d80fd0096004c2ac8269083a006c05180a9009e027c015801100e60084001803f00c5013e0258009083a044c2ac801b01460d2a009c0130579006e0678269019a1944385801a809b002405a8026809700240898559016a107412b84e70b421bac382801a8087033c13480450f7900260048095009601ac0134023807603cc01180428097005404740498132) (ReplayFast.packedGroup 2 0xa002401d802909da00bc0a884f5000200b40068003095a040c003814d011a016c020806e800720a4002802f00020024276802d001a00ec01480f302a2000c00a80230246030436a805b0ca600c2004c02f001e0002002c0b11056000401287ac80030024000800b005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17692 : (runProg 6 (evenMask 217) (s17692,get4 s17692 0) p17692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4461 u26 26) u62 62) u90 90) u126 126)
  have u81 := (R (R (R (R Z4462 u26 26) u62 62) u90 90) u126 126)
  have u33 := (R (R (R (R Z4463 u26 26) u62 62) u90 90) u126 126)
  have u97 := (R (R (R (R Z4464 u26 26) u62 62) u90 90) u126 126)
  have u23 := (R (R (R (R (R Z5519 u26 26) u62 62) u87 87) u90 90) u126 126)
  have u38 := (R (R (R (R (R Z5630 u26 26) u62 62) u90 90) u102 102) u126 126)
  have u60 := (R (R (R (R (R Z5650 u26 26) u62 62) u90 90) u124 124) u126 126)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s17692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5599 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,Z7414,Z1040,Z1040⟩,(R u38 (R Z1966 u6 6) 38),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z191,(R (R Z6248 u16 16) u80 80),Z191,Z191⟩,⟨Z1243,Z7647,Z1243,Z1243⟩,(R u107 Z2227 107),Z3498⟩,⟨⟨(R u78 Z486 78),(R Z6877 u64 64),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1471,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3823⟩,⟨⟨Z776,(R (R (R Z7319 u16 16) u64 64) u80 80),Z776,Z776⟩,Z1664,(R u113 Z2720 113),(R (R Z4987 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5632 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1102,(R Z7452 u64 64),Z1102,Z1102⟩,(R u38 Z2052 38),(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z6302,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R (R Z1301 u81 81) u90 90),Z7682,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,(R u43 Z2247 43),Z3613⟩,⟨⟨(R u107 Z551 107),Z7098,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1515,(R u49 Z2524 49),Z3866⟩,⟨⟨Z982,(R (R Z7337 u16 16) u80 80),Z982,Z982⟩,(R Z1781 u97 97),(R u63 Z2795 63),(R (R Z5236 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5736 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1138 70),Z7509,(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2081,Z3335⟩,⟨⟨(R Z351 u87 87),(R (R Z6767 u16 16) u80 80),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1394,Z7803,Z1394,Z1394⟩,(R u45 Z2307 45),Z3672⟩,⟨⟨(R Z613 u80 80),(R (R Z7181 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u23 Z1580 23),(R u113 Z2557 113),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z1000,(R (R Z7363 u16 16) u80 80),Z1000,Z1000⟩,Z1853,Z2856,(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z167,Z5982,Z167,Z167⟩,⟨(R u23 Z1202 23),(R Z7577 u64 64),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3432⟩,⟨⟨(R u70 Z395 70),Z6801,(R u70 Z395 70),(R u70 Z395 70)⟩,(R u60 Z1432 60),(R u109 Z2327 109),Z3739⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z7300 u16 16) u80 80),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R (R Z1622 u87 87) u127 127),(R u60 Z2646 60),Z4884⟩,⟨⟨Z1022,(R (R (R Z7387 u16 16) u64 64) u80 80),Z1022,Z1022⟩,Z1885,Z2884,(R (R Z5433 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5604 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1067 u17 17),Z7420,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z2018 u47 47),(R u107 Z3041 107)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z6258 u16 16) u80 80),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1247,Z7652,Z1247,Z1247⟩,(R u107 Z2233 107),Z3528⟩,⟨⟨Z500,(R (R Z7059 u16 16) u80 80),Z500,Z500⟩,Z1490,(R Z2486 u80 80),Z3831⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z7323 u16 16) u80 80),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,(R Z1674 u80 80),(R u38 Z2746 38),(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z5641 u26 26) u62 62) u90 90) u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1110,Z7465,Z1110,Z1110⟩,Z2058,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u23 Z310 23),(R Z6348 u64 64),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1361,Z7723,Z1361,Z1361⟩,(R u43 Z2251 43),Z3618⟩,⟨⟨Z559,Z7137,Z559,Z559⟩,Z1521,(R u49 Z2529 49),Z3881⟩,⟨⟨(R Z986 u81 81),(R (R Z7341 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1807 u33 33),(R (R Z2837 u87 87) u127 127),(R (R Z5241 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5759 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1151 23),Z7531,(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2085,Z3352⟩,⟨⟨Z372,(R (R Z6774 u16 16) u80 80),Z372,Z372⟩,⟨Z1407,Z7823,Z1407,Z1407⟩,(R (R u45 Z2312 45) u47 47),Z3682⟩,⟨⟨(R Z617 u80 80),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u63 Z1585 63),(R u49 Z2579 49),(R (R Z4829 u26 26) u90 90)⟩,⟨⟨Z1004,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1004,Z1004⟩,Z1863,Z2869,(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R Z6028 u64 64),Z176,Z176⟩,⟨(R u23 Z1209 23),Z7600,(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2175,Z3439⟩,⟨⟨Z429,Z6819,Z429,Z429⟩,Z1445,(R u45 (R u38 Z2334 38) 45),Z3760⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z7304 u16 16) u80 80),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R Z1647 u64 64),Z2670,Z4894⟩,⟨⟨Z1027,(R (R Z7392 u16 16) u80 80),Z1027,Z1027⟩,Z1889,Z2893,(R (R (R (R Z5441 u26 26) u62 62) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5611 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z7429,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2032,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z6266 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u87 87),(R Z7666 u64 64),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u107 Z2239 107),Z3572⟩,⟨⟨(R u43 Z516 43),Z7068,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1499,(R u113 Z2507 113),Z3854⟩,⟨⟨(R Z932 u81 81),(R (R Z7327 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u38 Z1742 38),Z2773,(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5661 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1124 70),Z7479,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u38 Z2063 38),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z331,Z6674,Z331,Z331⟩,⟨(R Z1385 u59 59),Z7755,(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u107 Z2272 107),Z3637⟩,⟨⟨(R Z588 u16 16),Z7163,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u78 Z1548 78),(R u113 Z2549 113),Z3885⟩,⟨⟨Z991,(R (R Z7346 u16 16) u80 80),Z991,Z991⟩,(R u107 Z1827 107),Z2841,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5805 u62 62) u126 126),Z141,Z141⟩,⟨(R u23 Z1160 23),Z7558,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2095,Z3394⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1412,(R Z7836 u64 64),Z1412,Z1412⟩,(R u109 Z2317 109),Z3707⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z7283,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R u63 (R u23 Z1590 23) 63),(R u113 Z2605 113),(R (R Z4834 u26 26) u90 90)⟩,⟨⟨Z1008,(R (R Z7378 u16 16) u80 80),Z1008,Z1008⟩,Z1870,Z2876,(R (R Z5371 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z6233 u16 16) u80 80),Z182,Z182⟩,⟨Z1215,Z7613,Z1215,Z1215⟩,Z2203,Z3465⟩,⟨⟨Z455,Z6843,Z455,Z455⟩,(R (R Z1461 u90 90) u124 124),(R u109 (R u107 Z2409 107) 109),Z3764⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z7308 u16 16) u80 80),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R (R Z1651 u16 16) u64 64),(R Z2678 u124 124),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z1031,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1031,Z1031⟩,(R u45 Z1910 45),(R u113 Z2928 113),(R (R Z5492 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5619 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z7447,Z1096,Z1096⟩,Z2047,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z6288 u16 16) u80 80),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R (R Z1275 u17 17) u26 26),(R Z7677 u64 64),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,(R u43 Z2243 43),Z3585⟩,⟨⟨(R u107 Z542 107),Z7077,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1506,(R u113 Z2515 113),Z3861⟩,⟨⟨(R u23 Z954 23),(R (R Z7332 u16 16) u80 80),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1773,(R (R Z2784 u102 102) u126 126),Z5203⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5696 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1133 70),Z7489,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2067,Z3317⟩,⟨⟨Z344,Z6743,Z344,Z344⟩,⟨Z1390,Z7772,Z1390,Z1390⟩,(R u45 Z2299 45),Z3649⟩,⟨⟨Z593,(R (R Z7174 u16 16) u80 80),Z593,Z593⟩,Z1572,(R u113 Z2553 113),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z996,(R (R Z7357 u16 16) u80 80),Z996,Z996⟩,Z1843,Z2847,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5848 u62 62) u126 126),Z161,Z161⟩,⟨(R u23 Z1165 23),Z7570,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3412⟩,⟨⟨Z386,Z6788,Z386,Z386⟩,⟨Z1421,(R Z7845 u64 64),Z1421,Z1421⟩,(R u109 Z2323 109),Z3719⟩,⟨⟨(R u109 Z657 109),(R (R Z7296 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1601,Z2628,Z4861⟩,⟨⟨Z1018,(R (R Z7383 u16 16) u80 80),Z1018,Z1018⟩,Z1877,Z2880,(R (R Z5388 u62 62) u126 126)⟩⟩,⟨⟨⟨Z187,(R (R Z6240 u16 16) u80 80),Z187,Z187⟩,⟨Z1238,Z7628,Z1238,Z1238⟩,(R u43 Z2214 43),Z3491⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z6868 u64 64),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R (R Z1465 u90 90) u124 124),(R (R Z2456 u47 47) u64 64),Z3793⟩,⟨⟨(R Z772 u80 80),(R (R Z7313 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1656,(R u113 Z2712 113),(R (R Z4979 u26 26) u90 90)⟩,⟨⟨Z1036,Z7408,Z1036,Z1036⟩,(R u38 Z1949 38),Z2946,(R (R Z5592 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5601 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1041,Z7417,Z1041,Z1041⟩,(R u38 (R Z1967 u6 6) 38),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z192,(R (R Z6250 u16 16) u80 80),Z192,Z192⟩,⟨Z1244,Z7648,Z1244,Z1244⟩,(R u107 Z2228 107),Z3503⟩,⟨⟨(R u78 Z492 78),(R Z6880 u64 64),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1472,(R Z2483 u80 80),Z3826⟩,⟨⟨Z883,(R (R Z7320 u16 16) u80 80),Z883,Z883⟩,Z1666,(R u113 Z2725 113),(R (R (R (R Z4989 u26 26) u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5633 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,Z7456,Z1104,Z1104⟩,(R u38 Z2053 38),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z300,Z6304,Z300,Z300⟩,⟨(R (R Z1304 u81 81) u90 90),Z7683,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R u60 (R u43 Z2248 43) 60),Z3614⟩,⟨⟨(R u107 Z556 107),Z7102,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1516,(R u49 Z2526 49),Z3868⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z7338 u16 16) u80 80),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R (R Z1782 u97 97) u102 102),(R u63 (R u23 Z2796 23) 63),(R (R Z5237 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5741 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1140 70),(R Z7511 u64 64),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2082,Z3337⟩,⟨⟨Z353,(R (R Z6769 u16 16) u80 80),Z353,Z353⟩,⟨Z1395,Z7808,Z1395,Z1395⟩,(R u45 Z2309 45),Z3675⟩,⟨⟨(R Z614 u80 80),(R (R Z7182 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u63 (R u23 Z1581 23) 63),(R u113 Z2558 113),(R (R Z4826 u26 26) u90 90)⟩,⟨⟨Z1001,(R (R Z7364 u16 16) u80 80),Z1001,Z1001⟩,Z1856,Z2859,(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,Z5984,Z172,Z172⟩,⟨(R u23 Z1204 23),Z7588,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3434⟩,⟨⟨Z398,Z6803,Z398,Z398⟩,(R u60 Z1433 60),(R u109 Z2328 109),Z3756⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z7301 u16 16) u80 80),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,(R (R Z1623 u87 87) u127 127),(R u60 Z2648 60),Z4885⟩,⟨⟨Z1024,(R (R Z7388 u16 16) u80 80),Z1024,Z1024⟩,Z1886,Z2885,(R (R Z5434 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5606 u26 26) u62 62) u90 90) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z7421,Z1076,Z1076⟩,(R Z2020 u47 47),(R u107 Z3045 107)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z6260 u16 16) u80 80),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1248 u87 87),Z7655,(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u107 Z2234 107),Z3553⟩,⟨⟨(R u78 Z503 78),(R (R Z7060 u16 16) u80 80),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1493,(R u49 Z2496 49),Z3832⟩,⟨⟨Z922,(R (R Z7324 u16 16) u80 80),Z922,Z922⟩,(R Z1675 u80 80),(R u38 Z2750 38),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z5645 u26 26) u62 62) u90 90) u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1113,Z7469,Z1113,Z1113⟩,(R u38 Z2060 38),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R u23 Z320 23),Z6474,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1362,Z7744,Z1362,Z1362⟩,(R u60 (R u43 Z2252 43) 60),Z3619⟩,⟨⟨Z565,Z7141,Z565,Z565⟩,(R (R (R Z1542 u14 14) u26 26) u62 62),(R u49 Z2530 49),Z3882⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R u107 Z1815 107),(R (R Z2838 u87 87) u127 127),(R (R Z5243 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5772 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1152 23),Z7541,(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2092,Z3357⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z6775 u16 16) u80 80),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1408,(R Z7829 u64 64),Z1408,Z1408⟩,(R u109 Z2314 109),Z3683⟩,⟨⟨Z618,Z7190,Z618,Z618⟩,(R u63 (R u23 Z1587 23) 63),(R u113 Z2602 113),(R (R Z4831 u26 26) u90 90)⟩,⟨⟨Z1005,(R (R Z7373 u16 16) u80 80),Z1005,Z1005⟩,Z1864,Z2871,(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨Z177,Z6110,Z177,Z177⟩,⟨(R u23 Z1210 23),Z7601,(R u23 Z1210 23),(R u23 Z1210 23)⟩,Z2177,Z3460⟩,⟨⟨(R u65 Z434 65),Z6824,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1447,(R u109 Z2356 109),Z3761⟩,⟨⟨Z724,(R (R Z7305 u16 16) u80 80),Z724,Z724⟩,(R (R Z1648 u16 16) u64 64),Z2673,(R (R Z4899 u62 62) u126 126)⟩,⟨⟨Z1028,(R (R Z7393 u16 16) u80 80),Z1028,Z1028⟩,Z1890,(R u49 Z2902 49),(R (R Z5452 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5612 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1093 u81 81),Z7430,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2043,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z6278 u16 16) u80 80),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1252 u87 87),Z7673,(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u107 Z2240 107),Z3575⟩,⟨⟨(R u43 Z519 43),Z7072,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1500,(R u113 Z2508 113),Z3858⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z7328 u16 16) u80 80),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R Z1755 u33 33),(R (R Z2781 u102 102) u126 126),(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1127 70),Z7480,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u38 Z2064 38),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z333,(R Z6686 u64 64),Z333,Z333⟩,⟨Z1387,Z7759,Z1387,Z1387⟩,(R u107 Z2273 107),Z3639⟩,⟨⟨Z589,(R Z7166 u64 64),Z589,Z589⟩,(R u78 Z1553 78),(R u113 Z2550 113),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨Z992,(R (R Z7347 u16 16) u80 80),Z992,Z992⟩,(R u107 Z1828 107),Z2843,Z5270⟩⟩,⟨⟨⟨Z158,(R (R Z5812 u62 62) u126 126),Z158,Z158⟩,⟨(R u23 Z1161 23),(R Z7560 u64 64),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R Z2098 u102 102),Z3395⟩,⟨⟨(R u70 Z380 70),Z6779,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1413,Z7837,Z1413,Z1413⟩,(R u109 Z2320 109),Z3708⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u63 Z1591 63),(R u113 Z2614 113),(R (R (R (R Z4836 u26 26) u62 62) u90 90) u126 126)⟩,⟨⟨Z1009,(R (R Z7379 u16 16) u80 80),Z1009,Z1009⟩,Z1874,Z2877,Z5375⟩⟩,⟨⟨⟨Z184,(R (R Z6234 u16 16) u80 80),Z184,Z184⟩,⟨Z1217,Z7618,Z1217,Z1217⟩,Z2204,Z3467⟩,⟨⟨Z459,Z6844,Z459,Z459⟩,(R (R Z1462 u90 90) u124 124),(R u109 (R u107 Z2419 107) 109),Z3765⟩,⟨⟨(R Z750 u47 47),(R (R Z7309 u16 16) u80 80),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1652,(R Z2679 u124 124),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z1032,Z7399,Z1032,Z1032⟩,(R u109 Z1930 109),(R u113 Z2930 113),(R (R Z5497 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5620 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1097,Z7448,Z1097,Z1097⟩,Z2048,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R Z1278 u17 17) u26 26),Z7678,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u43 Z2244 43),Z3591⟩,⟨⟨(R u107 Z545 107),Z7078,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1507,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3862⟩,⟨⟨(R Z960 u17 17),(R (R Z7333 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R Z1778 u97 97) u102 102),(R (R Z2785 u102 102) u126 126),(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5700 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1135 70),Z7492,(R u70 Z1135 70),(R u70 Z1135 70)⟩,Z2068,Z3319⟩,⟨⟨(R Z347 u87 87),(R (R Z6764 u16 16) u80 80),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1391,Z7776,Z1391,Z1391⟩,(R u45 Z2300 45),Z3653⟩,⟨⟨Z594,(R (R Z7175 u16 16) u80 80),Z594,Z594⟩,(R u63 Z1576 63),(R u113 Z2554 113),Z4793⟩,⟨⟨Z997,(R (R Z7358 u16 16) u80 80),Z997,Z997⟩,Z1847,Z2850,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5858 u62 62) u126 126),Z164,Z164⟩,⟨(R u23 Z1167 23),Z7573,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 (R u43 Z2114 43) 45),Z3417⟩,⟨⟨Z389,Z6790,Z389,Z389⟩,⟨(R u60 Z1422 60),(R Z7847 u64 64),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2324 109),Z3721⟩,⟨⟨(R u109 Z659 109),(R (R Z7297 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1604,(R u60 Z2633 60),(R (R Z4866 u62 62) u126 126)⟩,⟨⟨Z1019,(R (R Z7384 u16 16) u80 80),Z1019,Z1019⟩,Z1879,Z2881,(R (R Z5401 u62 62) u126 126)⟩⟩,⟨⟨⟨Z188,(R (R Z6242 u16 16) u80 80),Z188,Z188⟩,⟨Z1240,Z7643,Z1240,Z1240⟩,(R u43 Z2223 43),Z3493⟩,⟨⟨(R Z483 u26 26),Z6869,(R Z483 u26 26),(R Z483 u26 26)⟩,Z1466,(R (R Z2457 u16 16) u47 47),Z3794⟩,⟨⟨(R Z773 u80 80),(R (R Z7314 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1658,(R u113 Z2713 113),(R (R Z4980 u26 26) u90 90)⟩,⟨⟨Z1037,(R Z7410 u64 64),Z1037,Z1037⟩,(R u38 Z1955 38),(R u60 Z2949 60),(R (R Z5594 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5602 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u23 Z1044 23),Z7418,(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u38 (R Z1969 u6 6) 38),(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z193,(R (R Z6252 u16 16) u80 80),Z193,Z193⟩,⟨Z1245,Z7649,Z1245,Z1245⟩,(R u107 Z2229 107),Z3506⟩,⟨⟨(R u78 Z496 78),(R (R Z7053 u16 16) u80 80),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1473,(R Z2484 u80 80),Z3829⟩,⟨⟨(R Z906 u17 17),(R (R Z7321 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1669,(R u113 Z2726 113),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5636 u26 26) u62 62) u90 90) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,Z7457,Z1106,Z1106⟩,Z2054,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u23 Z308 23),Z6332,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z7684 u64 64),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R u43 Z2249 43),Z3615⟩,⟨⟨(R u107 Z557 107),Z7103,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1517,(R u49 Z2527 49),Z3875⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z7339 u16 16) u80 80),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z1784,(R u63 (R u23 Z2807 23) 63),(R (R Z5238 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5745 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z7526,Z1143,Z1143⟩,Z2083,Z3339⟩,⟨⟨Z359,(R (R Z6772 u16 16) u80 80),Z359,Z359⟩,⟨Z1401,Z7813,Z1401,Z1401⟩,(R u45 Z2310 45),Z3677⟩,⟨⟨Z615,(R (R Z7183 u16 16) u80 80),Z615,Z615⟩,(R u63 Z1582 63),Z2574,(R (R Z4827 u26 26) u90 90)⟩,⟨⟨Z1002,(R (R Z7365 u16 16) u80 80),Z1002,Z1002⟩,Z1858,(R Z2865 u64 64),(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,Z6012,Z173,Z173⟩,⟨(R u23 Z1205 23),(R Z7596 u64 64),(R u23 Z1205 23),(R u23 Z1205 23)⟩,Z2155,Z3436⟩,⟨⟨(R Z404 u80 80),(R Z6805 u64 64),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1434 u26 26),(R u45 Z2330 45),Z3758⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z7302 u16 16) u80 80),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,(R (R Z1624 u87 87) u127 127),Z2651,(R (R Z4887 u62 62) u126 126)⟩,⟨⟨Z1025,(R (R Z7390 u16 16) u80 80),Z1025,Z1025⟩,Z1887,Z2886,(R (R Z5437 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5608 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z7424,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R Z2022 u47 47),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z6262 u16 16) u80 80),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1249 u87 87),Z7656,(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u107 Z2237 107),Z3560⟩,⟨⟨(R Z509 u90 90),(R (R Z7064 u16 16) u80 80),(R Z509 u90 90),(R Z509 u90 90)⟩,Z1494,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3848⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7325 u16 16) u80 80),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,(R Z1677 u80 80),(R u38 Z2753 38),Z5042⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z5648 u26 26) u62 62) u90 90) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1116 u6 6),Z7474,(R Z1116 u6 6),(R Z1116 u6 6)⟩,(R u38 Z2061 38),Z3310⟩,⟨⟨Z328,Z6476,Z328,Z328⟩,⟨Z1365,(R Z7747 u64 64),Z1365,Z1365⟩,(R u107 Z2269 107),Z3620⟩,⟨⟨Z579,Z7153,Z579,Z579⟩,(R (R (R Z1545 u14 14) u26 26) u62 62),(R u49 Z2531 49),Z3883⟩,⟨⟨Z989,(R (R Z7344 u16 16) u80 80),Z989,Z989⟩,(R u107 Z1818 107),(R (R Z2839 u87 87) u127 127),(R (R (R (R Z5245 u26 26) u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5777 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1158 23),Z7552,(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2093,Z3359⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z6776 u16 16) u80 80),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1410,Z7833,Z1410,Z1410⟩,(R u109 Z2315 109),Z3684⟩,⟨⟨(R u45 Z634 45),Z7229,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u63 Z1588 63),(R u113 Z2603 113),(R (R Z4832 u26 26) u90 90)⟩,⟨⟨Z1006,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1006,Z1006⟩,Z1866,Z2874,(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨Z179,(R (R Z6170 u16 16) u80 80),Z179,Z179⟩,⟨(R u23 Z1211 23),Z7608,(R u23 Z1211 23),(R u23 Z1211 23)⟩,Z2196,Z3463⟩,⟨⟨(R u65 Z440 65),(R Z6828 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1456,(R u109 (R u78 Z2359 78) 109),Z3762⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R (R Z1649 u16 16) u64 64),(R Z2675 u124 124),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z1029,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1029,Z1029⟩,(R u45 (R u38 Z1892 38) 45),(R u113 Z2921 113),(R (R Z5462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5615 u26 26) u62 62) u90 90) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1094 u81 81) u87 87),Z7432,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z2044,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z6280 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1253,Z7674,Z1253,Z1253⟩,(R u107 Z2241 107),Z3578⟩,⟨⟨(R u43 Z522 43),Z7074,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1501,(R u113 Z2511 113),Z3859⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z7330 u16 16) u80 80),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1771,(R Z2782 u126 126),Z5198⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5678 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1131 70),(R Z7482 u64 64),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u38 Z2065 38),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z335,(R Z6688 u64 64),Z335,Z335⟩,⟨Z1388,Z7760,Z1388,Z1388⟩,(R u107 Z2275 107),Z3641⟩,⟨⟨(R Z590 u16 16),(R Z7169 u64 64),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u78 Z1559 78),(R u113 Z2551 113),(R (R Z4771 u26 26) u90 90)⟩,⟨⟨Z993,(R (R Z7349 u16 16) u80 80),Z993,Z993⟩,(R Z1833 u97 97),Z2844,(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5841 u62 62) u126 126),Z159,Z159⟩,⟨(R u23 Z1162 23),Z7568,(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R Z2099 u102 102),Z3399⟩,⟨⟨(R u70 Z382 70),Z6781,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1419,(R Z7839 u64 64),Z1419,Z1419⟩,(R u109 Z2321 109),Z3712⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u63 (R u23 Z1592 23) 63),(R u113 Z2616 113),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z1016,(R (R Z7381 u16 16) u80 80),Z1016,Z1016⟩,Z1875,Z2878,Z5376⟩⟩,⟨⟨⟨Z185,(R (R Z6236 u16 16) u80 80),Z185,Z185⟩,⟨Z1220,Z7623,Z1220,Z1220⟩,Z2206,Z3488⟩,⟨⟨Z463,(R Z6847 u64 64),Z463,Z463⟩,(R (R Z1463 u90 90) u124 124),(R u109 (R u107 Z2421 107) 109),Z3773⟩,⟨⟨Z764,(R (R Z7310 u16 16) u80 80),Z764,Z764⟩,Z1653,(R Z2680 u124 124),(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z1033,Z7405,Z1033,Z1033⟩,(R u109 Z1931 109),(R u113 Z2934 113),(R (R Z5587 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5621 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z7449,Z1099,Z1099⟩,Z2049,(R u109 Z3150 109)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R (R Z1279 u17 17) u26 26),Z7679,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u60 (R u43 Z2245 43) 60),Z3601⟩,⟨⟨(R u107 Z547 107),Z7083,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1513,Z2522,Z3863⟩,⟨⟨Z970,(R (R Z7334 u16 16) u80 80),Z970,Z970⟩,(R (R Z1779 u97 97) u102 102),(R (R Z2786 u102 102) u126 126),(R (R Z5220 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5703 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,Z7502,Z1136,Z1136⟩,Z2069,Z3326⟩,⟨⟨(R Z349 u87 87),(R (R Z6765 u16 16) u80 80),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1392,Z7777,Z1392,Z1392⟩,(R u45 Z2301 45),Z3654⟩,⟨⟨Z605,(R (R Z7176 u16 16) u80 80),Z605,Z605⟩,(R u23 Z1577 23),(R u113 Z2555 113),(R (R Z4797 u62 62) u126 126)⟩,⟨⟨Z998,(R (R (R Z7361 u16 16) u64 64) u80 80),Z998,Z998⟩,Z1849,Z2852,(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨Z165,(R (R Z5966 u16 16) u80 80),Z165,Z165⟩,⟨(R u23 Z1168 23),Z7574,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u45 (R u43 Z2115 43) 45),Z3418⟩,⟨⟨(R u70 Z391 70),(R Z6792 u64 64),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u60 Z1423 60),(R Z7850 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2325 109),Z3733⟩,⟨⟨(R u109 Z660 109),(R (R Z7298 u16 16) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1610,(R u60 Z2636 60),Z4870⟩,⟨⟨Z1020,(R (R Z7385 u16 16) u80 80),Z1020,Z1020⟩,Z1880,Z2882,(R (R Z5406 u62 62) u126 126)⟩⟩,⟨⟨⟨Z189,(R (R Z6244 u16 16) u80 80),Z189,Z189⟩,⟨Z1241,Z7644,Z1241,Z1241⟩,(R (R (R u43 Z2225 43) u47 47) u59 59),Z3495⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z6874,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1467,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨⟨(R Z774 u80 80),(R (R Z7316 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1660,(R u113 Z2714 113),(R (R Z4981 u26 26) u90 90)⟩,⟨⟨Z1038,Z7411,Z1038,Z1038⟩,(R u38 Z1960 38),(R u60 Z2960 60),(R (R (R (R Z5596 u26 26) u62 62) u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5603 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,Z7419,Z1051,Z1051⟩,(R Z2017 u47 47),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z6254 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1246,(R Z7651 u64 64),Z1246,Z1246⟩,(R u107 Z2230 107),Z3517⟩,⟨⟨(R u78 Z498 78),(R (R Z7054 u16 16) u80 80),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1477,(R Z2485 u80 80),Z3830⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z7322 u16 16) u80 80),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,(R Z1672 u80 80),Z2734,(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5639 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z7462,Z1108,Z1108⟩,Z2057,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z309,(R Z6346 u64 64),Z309,Z309⟩,⟨Z1360,(R Z7686 u64 64),Z1360,Z1360⟩,(R u60 (R u43 Z2250 43) 60),Z3616⟩,⟨⟨(R u107 Z558 107),Z7113,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1519,(R u49 Z2528 49),Z3880⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7340 u16 16) u80 80),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u43 Z1789 43),(R (R Z2835 u87 87) u127 127),(R (R Z5240 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5748 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1149 23),(R Z7530 u64 64),(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2084,Z3351⟩,⟨⟨Z363,(R (R Z6773 u16 16) u80 80),Z363,Z363⟩,⟨Z1404,Z7819,Z1404,Z1404⟩,(R u45 Z2311 45),Z3680⟩,⟨⟨(R Z616 u80 80),(R (R Z7184 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1584,(R u49 Z2576 49),(R (R Z4828 u26 26) u90 90)⟩,⟨⟨Z1003,(R (R Z7366 u16 16) u80 80),Z1003,Z1003⟩,Z1862,(R Z2866 u64 64),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R Z6026 u64 64),Z175,Z175⟩,⟨(R u23 Z1208 23),Z7597,(R u23 Z1208 23),(R u23 Z1208 23)⟩,Z2170,Z3437⟩,⟨⟨(R u1 Z414 1),Z6813,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1444,(R u45 (R u38 Z2331 38) 45),Z3759⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z7303 u16 16) u80 80),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,Z1625,Z2664,(R (R Z4892 u62 62) u126 126)⟩,⟨⟨Z1026,(R (R (R Z7391 u16 16) u64 64) u80 80),Z1026,Z1026⟩,Z1888,Z2889,(R (R Z5439 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5610 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z7425,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2026,(R u60 Z3067 60)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z6264 u16 16) u80 80),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1250 u87 87),Z7663,(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u107 Z2238 107),Z3561⟩,⟨⟨Z512,(R (R (R Z7067 u16 16) u64 64) u80 80),Z512,Z512⟩,Z1496,(R u113 Z2506 113),Z3849⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7326 u16 16) u80 80),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1731,Z2764,(R (R Z5045 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5657,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1122,Z7476,Z1122,Z1122⟩,(R u38 Z2062 38),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z330,(R Z6649 u64 64),Z330,Z330⟩,⟨(R Z1383 u59 59),Z7754,(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u107 Z2270 107),Z3633⟩,⟨⟨(R Z586 u16 16),Z7158,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1547,(R u49 Z2532 49),Z3884⟩,⟨⟨Z990,(R (R Z7345 u16 16) u80 80),Z990,Z990⟩,(R u107 Z1819 107),Z2840,Z5247⟩⟩,⟨⟨⟨Z139,(R (R Z5800 u62 62) u126 126),Z139,Z139⟩,⟨(R u23 Z1159 23),Z7557,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2094,Z3392⟩,⟨⟨(R Z378 u16 16),(R (R Z6777 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1411,Z7834,Z1411,Z1411⟩,(R u109 Z2316 109),Z3688⟩,⟨⟨(R u45 Z637 45),Z7234,(R u45 Z637 45),(R u45 Z637 45)⟩,(R u23 Z1589 23),(R u113 Z2604 113),(R (R Z4833 u26 26) u90 90)⟩,⟨⟨Z1007,(R (R Z7377 u16 16) u80 80),Z1007,Z1007⟩,Z1869,Z2875,(R (R (R (R Z5350 u26 26) u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z6172 u16 16) u80 80),Z181,Z181⟩,⟨Z1214,Z7612,Z1214,Z1214⟩,Z2202,Z3464⟩,⟨⟨(R u65 Z446 65),Z6841,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1460 u90 90),(R u109 (R u78 Z2362 78) 109),Z3763⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z7307 u16 16) u80 80),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R (R Z1650 u16 16) u64 64),(R Z2676 u124 124),Z4930⟩,⟨⟨Z1030,(R (R (R Z7396 u16 16) u64 64) u80 80),Z1030,Z1030⟩,(R u45 (R u38 Z1898 38) 45),(R u113 Z2924 113),(R (R Z5479 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5618 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z7444,Z1095,Z1095⟩,Z2046,Z3105⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z6286 u16 16) u80 80),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1254,Z7675,Z1254,Z1254⟩,Z2242,Z3581⟩,⟨⟨(R u43 Z531 43),Z7076,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1503,(R u113 Z2512 113),Z3860⟩,⟨⟨(R u23 Z941 23),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1772,(R Z2783 u102 102),Z5202⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5691 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,Z7484,Z1132,Z1132⟩,Z2066,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z341,(R (R Z6732 u16 16) u80 80),Z341,Z341⟩,⟨Z1389,(R Z7762 u64 64),Z1389,Z1389⟩,(R u107 Z2277 107),Z3642⟩,⟨⟨(R Z591 u16 16),(R (R Z7173 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1567 u90 90) u126 126),(R u113 Z2552 113),Z4774⟩,⟨⟨Z995,(R (R Z7355 u16 16) u80 80),Z995,Z995⟩,Z1837,Z2846,(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,Z5843,Z160,Z160⟩,⟨(R u23 Z1164 23),Z7569,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R Z2101 u102 102),Z3410⟩,⟨⟨(R u70 Z383 70),Z6783,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u60 Z1420 60),Z7843,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2322 109),Z3716⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z7295 u16 16) u80 80),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1599,(R u113 Z2617 113),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨Z1017,(R (R (R Z7382 u16 16) u64 64) u80 80),Z1017,Z1017⟩,Z1876,Z2879,(R (R Z5380 u62 62) u126 126)⟩⟩,⟨⟨⟨Z186,(R (R Z6238 u16 16) u80 80),Z186,Z186⟩,⟨Z1221,Z7624,Z1221,Z1221⟩,(R u43 Z2212 43),Z3489⟩,⟨⟨Z474,Z6849,Z474,Z474⟩,(R Z1464 u124 124),Z2435,Z3774⟩,⟨⟨Z767,(R (R Z7311 u16 16) u80 80),Z767,Z767⟩,Z1655,(R u49 Z2688 49),(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z1034,Z7406,Z1034,Z1034⟩,(R (R Z1939 u97 97) u102 102),(R u113 Z2937 113),(R (R Z5588 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5623 u26 26) u62 62) u90 90) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,Z7450,Z1100,Z1100⟩,(R u38 Z2051 38),(R u109 Z3151 109)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1292,(R Z7681 u64 64),Z1292,Z1292⟩,(R u43 Z2246 43),Z3604⟩,⟨⟨(R u107 Z548 107),Z7086,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1514,(R u49 Z2523 49),Z3864⟩,⟨⟨Z972,(R (R Z7336 u16 16) u80 80),Z972,Z972⟩,(R (R Z1780 u97 97) u102 102),Z2787,(R (R Z5235 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5723 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1137 70),Z7507,(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2080,Z3328⟩,⟨⟨(R Z350 u87 87),(R (R Z6766 u16 16) u80 80),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1393,Z7799,Z1393,Z1393⟩,(R u45 Z2306 45),Z3656⟩,⟨⟨(R Z612 u80 80),(R (R Z7177 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u63 Z1579 63),(R u113 Z2556 113),Z4806⟩,⟨⟨Z999,(R (R Z7362 u16 16) u80 80),Z999,Z999⟩,Z1850,Z2853,(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨Z166,Z5972,Z166,Z166⟩,⟨Z1201,Z7576,Z1201,Z1201⟩,(R u109 (R u107 Z2129 107) 109),Z3420⟩,⟨⟨(R u70 Z392 70),Z6794,(R u70 Z392 70),(R u70 Z392 70)⟩,(R u60 Z1431 60),(R u109 Z2326 109),Z3735⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z7299 u16 16) u80 80),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,(R (R Z1620 u87 87) u127 127),(R u60 Z2645 60),(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z1021,(R (R Z7386 u16 16) u80 80),Z1021,Z1021⟩,Z1882,Z2883,(R (R Z5413 u62 62) u126 126)⟩⟩,⟨⟨⟨Z190,(R (R Z6246 u16 16) u80 80),Z190,Z190⟩,⟨Z1242,Z7646,Z1242,Z1242⟩,(R u107 Z2226 107),Z3496⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z6875,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1468,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800⟩,⟨⟨(R Z775 u80 80),(R (R Z7318 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1662,(R u113 Z2718 113),(R (R Z4985 u26 26) u90 90)⟩,⟨⟨Z1039,Z7413,Z1039,Z1039⟩,(R u38 (R Z1965 u6 6) 38),(R (R Z2971 u26 26) u62 62),(R (R Z5598 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17692 ok17692)
